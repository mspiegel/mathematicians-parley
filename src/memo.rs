//! Tables of what has been worked out, by what it was asked, of three
//! kinds by who may write them.
//!
//! - A `Frozen` table is filled once and then only read, and is shared by
//!   every thread that is given it. It takes no lock, as nothing writes it.
//! - A `Memo` belongs to one worker and is never handed to another thread:
//!   it fills as the worker asks, behind a `RefCell`, and takes no lock.
//! - A `Seeded` table is a worker's `Memo` over a `Frozen` seed: what the
//!   seed holds is read from there, and what the worker works out besides
//!   is kept in its own memo.
//!
//! A value that every thread must hold one copy of, and that any thread
//! may make, is interned instead (`formula::interner`).

use std::borrow::Borrow;
use std::cell::RefCell;
use std::collections::hash_map::RandomState;
use std::hash::Hash;
use std::mem;
use std::ops::Deref;
use std::sync::Arc;

use indexmap::IndexMap;
use rustc_hash::FxBuildHasher;

use crate::matching::FxIndexMap;
use crate::outcome::Checked;

/// A table filled once and then only read, which every thread given it
/// shares (the module's doc says how it differs from the others). It
/// reads as the map it was made from, and nothing can write it.
pub struct Frozen<K, V, S = RandomState>(Arc<IndexMap<K, V, S>>);

impl<K, V, S> Clone for Frozen<K, V, S> {
    fn clone(&self) -> Self {
        Frozen(Arc::clone(&self.0))
    }
}

impl<K, V, S: Default> Default for Frozen<K, V, S> {
    fn default() -> Self {
        Frozen(Arc::new(IndexMap::default()))
    }
}

impl<K, V, S> From<IndexMap<K, V, S>> for Frozen<K, V, S> {
    fn from(filled: IndexMap<K, V, S>) -> Self {
        Frozen(Arc::new(filled))
    }
}

impl<K, V, S> Deref for Frozen<K, V, S> {
    type Target = IndexMap<K, V, S>;
    fn deref(&self) -> &IndexMap<K, V, S> {
        &self.0
    }
}

/// What has been worked out, by the key it was asked for, each worked out
/// once (the module's doc says whose it is).
pub struct Memo<K, V>(RefCell<FxIndexMap<K, V>>);

impl<K, V> Default for Memo<K, V> {
    fn default() -> Memo<K, V> {
        Memo(RefCell::new(FxIndexMap::default()))
    }
}

impl<K: Hash + Eq, V: Clone> Memo<K, V> {
    /// What `key` asks, worked out by `make` the first time it is asked.
    ///
    /// No borrow is held while `make` runs, so working one value out may
    /// ask this memo for another.
    pub fn get_or_make<Q>(&self, key: &Q, make: impl FnOnce() -> V) -> V
    where
        K: Borrow<Q>,
        Q: ToOwned<Owned = K> + Hash + Eq + ?Sized,
    {
        if let Some(found) = self.0.borrow().get(key) {
            return found.clone();
        }
        let made = make();
        self.0.borrow_mut().insert(key.to_owned(), made.clone());
        made
    }

    /// `get_or_make` for a `make` that may find a defect, which is passed
    /// up, with nothing kept.
    pub fn get_or_check<Q>(
        &self,
        key: &Q,
        make: impl FnOnce() -> Checked<V>,
    ) -> Checked<V>
    where
        K: Borrow<Q>,
        Q: ToOwned<Owned = K> + Hash + Eq + ?Sized,
    {
        if let Some(found) = self.0.borrow().get(key) {
            return Ok(found.clone());
        }
        let made = make()?;
        self.0.borrow_mut().insert(key.to_owned(), made.clone());
        Ok(made)
    }
}

impl<K: Hash + Eq, V> Memo<K, V> {
    /// What `pick` finds in what is kept for `key`, where anything is.
    pub fn find<Q, T>(&self, key: &Q, pick: impl FnOnce(&V) -> Option<T>) -> Option<T>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.0.borrow().get(key).and_then(pick)
    }

    /// What is kept for `key` changed by `change`, made by `make` first
    /// where nothing is: for a value that holds several answers, as a
    /// sentence holds a reading for each set of sorts it was read under.
    pub fn change<Q>(
        &self,
        key: &Q,
        make: impl FnOnce() -> V,
        change: impl FnOnce(&mut V),
    ) where
        K: Borrow<Q>,
        Q: ToOwned<Owned = K> + Hash + Eq + ?Sized,
    {
        let mut kept = self.0.borrow_mut();
        if let Some(found) = kept.get_mut(key) {
            change(found);
            return;
        }
        let mut made = make();
        change(&mut made);
        kept.insert(key.to_owned(), made);
    }

    /// Everything kept, taken out, leaving the memo empty.
    pub fn take(&self) -> FxIndexMap<K, V> {
        mem::take(&mut *self.0.borrow_mut())
    }

    /// Everything kept, dropped.
    pub fn clear(&self) {
        self.0.borrow_mut().clear();
    }
}

/// A worker's `Memo` over a `Frozen` seed that every worker shares (the
/// module's doc says how it differs from the others).
///
/// What is asked is looked for in the seed first and in the worker's own
/// memo after, and what the worker works out is kept in its own memo. The
/// seed is never written, and a key the seed holds may have an entry of
/// the worker's own as well, which holds what the seed's lacked.
pub struct Seeded<K, V> {
    seed: RefCell<Frozen<K, V, FxBuildHasher>>,
    own: Memo<K, V>,
}

impl<K, V> Default for Seeded<K, V> {
    fn default() -> Seeded<K, V> {
        Seeded {
            seed: RefCell::new(Frozen::default()),
            own: Memo::default(),
        }
    }
}

impl<K: Hash + Eq, V> Seeded<K, V> {
    /// What `pick` finds for `key`: in the seed's entry, then in this
    /// worker's own.
    pub fn find<Q, T>(&self, key: &Q, pick: impl Fn(&V) -> Option<T>) -> Option<T>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let seeded = self.seed.borrow().get(key).and_then(&pick);
        seeded.or_else(|| self.own.find(key, &pick))
    }

    /// This worker's own entry for `key` changed by `change`, made by
    /// `make` first where it has none (`Memo::change`).
    pub fn change<Q>(
        &self,
        key: &Q,
        make: impl FnOnce() -> V,
        change: impl FnOnce(&mut V),
    ) where
        K: Borrow<Q>,
        Q: ToOwned<Owned = K> + Hash + Eq + ?Sized,
    {
        self.own.change(key, make, change);
    }

    /// Start from `seed`, in place of the seed held before.
    pub fn seed_with(&self, seed: Frozen<K, V, FxBuildHasher>) {
        *self.seed.borrow_mut() = seed;
    }

    /// The seed and what this worker worked out itself, together and
    /// frozen to seed others with, leaving its own memo empty. Where its
    /// own has an entry for a key the seed holds, the two are joined by
    /// `join`, which is given the seed's entry and its own.
    pub fn freeze(&self, join: impl Fn(&mut V, V)) -> Frozen<K, V, FxBuildHasher>
    where
        K: Clone,
        V: Clone,
    {
        let own = self.own.take();
        let seed = self.seed.borrow().clone();
        if own.is_empty() {
            return seed;
        }
        let mut whole = IndexMap::clone(&seed);
        for (key, value) in own {
            match whole.get_mut(&key) {
                Some(seeded) => join(seeded, value),
                None => {
                    whole.insert(key, value);
                }
            }
        }
        Frozen::from(whole)
    }
}
