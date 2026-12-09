//! One copy of each value for the whole process: the texts of symbols, the
//! leaves of trees, and sorts in full.
//!
//! An interned value is made once, whichever thread asks first, and every
//! thread is given that one copy after. So two equal values interned on two
//! threads are one object, and a tree made on one thread and read on
//! another holds what the reader would have made itself.
//!
//! The copies are kept in a table every thread shares, behind a lock. Each
//! thread also keeps the ones it has met in a table of its own, which it
//! asks first: a value is asked for far more often than one is made, and a
//! lookup that finds it there takes no lock and touches nothing another
//! thread writes.

use std::borrow::Borrow;
use std::cell::RefCell;
use std::hash::Hash;
use std::sync::{LazyLock, PoisonError, RwLock};
use std::thread::LocalKey;

use rustc_hash::FxHashMap;

/// One thread's table of the values it has met (`Interner`), declared with
/// `thread_local!` beside the interner it fronts.
pub type Near<K, V> = RefCell<FxHashMap<K, V>>;

/// The one copy of each value of a kind, by its key (the module's doc says
/// how it is kept).
pub struct Interner<K: 'static, V: 'static> {
    shared: LazyLock<RwLock<FxHashMap<K, V>>>,
    near: &'static LocalKey<Near<K, V>>,
}

impl<K: Eq + Hash + Clone, V: Clone> Interner<K, V> {
    /// An interner fronted on each thread by `near`.
    pub const fn new(near: &'static LocalKey<Near<K, V>>) -> Interner<K, V> {
        Interner {
            shared: LazyLock::new(RwLock::default),
            near,
        }
    }

    /// The copy of the value `key` names, made by `make` the first time any
    /// thread asks.
    pub fn get<Q>(&'static self, key: &Q, make: impl FnOnce(&Q) -> (K, V)) -> V
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if let Some(found) = self.near.with_borrow(|near| near.get(key).cloned()) {
            return found;
        }
        let (key, value) = self.shared(key, make);
        self.near
            .with_borrow_mut(|near| near.insert(key, value.clone()));
        value
    }

    /// The copy every thread shares of what `key` names, and its key.
    ///
    /// A lock poisoned by a thread that panicked holding it still guards a
    /// whole table, since an insert is the only change made under it, so
    /// the table is read on.
    fn shared<Q>(&self, key: &Q, make: impl FnOnce(&Q) -> (K, V)) -> (K, V)
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let read = self.shared.read().unwrap_or_else(PoisonError::into_inner);
        if let Some((k, v)) = read.get_key_value(key) {
            return (k.clone(), v.clone());
        }
        drop(read);
        let mut write = self.shared.write().unwrap_or_else(PoisonError::into_inner);
        // Another thread may have made it since the read lock was let go.
        if let Some((k, v)) = write.get_key_value(key) {
            return (k.clone(), v.clone());
        }
        let (k, v) = make(key);
        write.insert(k.clone(), v.clone());
        (k, v)
    }
}
