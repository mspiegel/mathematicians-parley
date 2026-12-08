//! A worker's cache of what it has worked out, by what it was asked.
//!
//! A `Memo` belongs to one worker and is never handed to another thread:
//! it fills as the worker asks, behind a `RefCell`, and takes no lock. A
//! value shared by every thread is interned instead
//! (`formula::interner`).

use std::borrow::Borrow;
use std::cell::RefCell;
use std::hash::Hash;

use crate::matching::FxIndexMap;
use crate::outcome::Checked;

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
