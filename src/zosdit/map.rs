//! A module containing [`ZosditMap`].

//todo remove the inner Nodit since I't/don use it
//todo make nodit use the more robust comparators in general and refactor them to remove all the
//temporary variables before the comp calls
//remove overlapping_mut and replace with overlapping_start_comp and overlapping_end_comp
use alloc::boxed::Box;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::marker::PhantomData;

use btree_monstrousity::BTreeMap;
use btree_monstrousity::btree_map::SearchBoundCustom;
use smallvec::SmallVec;

#[cfg(doc)]
use crate::NoditMap;
use crate::utils::{
	cut_interval, exclusive_comp_generator, inclusive_comp_generator,
	invalid_interval_panic,
};
use crate::{IntervalType, PointType};

type ValueStore<V> = SmallVec<V, 2>;

/// A Zero Overlap Sequential Discrete Interval Tree Map Data-Structure based off [`BTreeMap`] and
/// [`SmallVec`]
///
/// See the `zosdit` module documentation for a more detailed explanation of how this
/// data-structure works.
///
/// `I` is the generic type parameter for the [`Ord`] type the `K`
/// type is a interval over.
///
/// `K` is the generic type parameter for the interval type stored as the
/// keys in the map.
///
/// `V` is the generic type parameter for the values associated with the
/// keys in the map.
///
/// Phrasing it another way: `I` is the point type, `K` is the interval type, and `V` is the value type.
///
/// # Examples
/// ```
/// use nodit::ZosditMap;
/// use nodit::interval::ie;
///
/// // Make a map of intervals to booleans
/// let mut map = ZosditMap::from_slice_strict_back([
/// 	(ie(4, 8), false),
/// 	(ie(8, 18), true),
/// 	(ie(20, 100), false),
/// ])
/// .unwrap();
///
/// // Iterate over the entries in the map
/// for (interval, value) in map.iter() {
/// 	println!("{interval:?}, {value:?}");
/// }
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ZosditMap<I, K, V> {
	//we can't use the btreemaps's len
	//since we can have multiples values per key
	len: usize,
	inner: BTreeMap<K, ValueStore<V>>,
	phantom: PhantomData<I>,
}

/// The error returned when inserting a interval that non-zero-overlaps another interval when it
/// should not have. Contains the value that was not inserted.
#[derive(PartialEq, Debug)]
pub struct NonZeroOverlapError<V> {
	/// The value which was not inserted, because of the overlap error.
	pub value: V,
}

impl<I, K, V> ZosditMap<I, K, V>
where
	I: PointType,
	K: IntervalType<I>,
{
	/// Makes a new, empty [`ZosditMap`].
	///
	/// # Examples
	/// ```
	/// use nodit::{Interval, ZosditMap};
	///
	/// let map: ZosditMap<i8, Interval<i8>, bool> = ZosditMap::new();
	/// ```
	pub fn new() -> Self {
		ZosditMap::default()
	}

	/// See [`NoditMap::len()`] for more details.
	pub fn len(&self) -> usize {
		self.len
	}
	/// See [`NoditMap::is_empty()`] for more details.
	pub fn is_empty(&self) -> bool {
		self.len == 0
	}

	/// Returns the first entry in the map.
	///
	/// # Examples
	/// ```
	/// use nodit::interval::ii;
	/// use nodit::ZosditMap;
	///
	/// let map = ZosditMap::from_slice_strict_back([
	/// 	(ii(0, 4), -2),
	/// 	(ii(4, 4), -4),
	/// 	(ii(4, 4), -8),
	/// ])
	/// .unwrap();
	///
	/// assert_eq!(
	/// 	map.first_key_value(),
	/// 	Some((&ii(0, 4), &-2))
	/// );
	pub fn first_key_value(&self) -> Option<(&K, &V)> {
		let (key, value_store) = self.inner.first_key_value()?;

		let first_value = value_store.first()?;

		Some((key, first_value))
	}

	/// Returns the last entry in the map.
	///
	/// # Examples
	/// ```
	/// use nodit::interval::ii;
	/// use nodit::ZosditMap;
	///
	/// let map = ZosditMap::from_slice_strict_back([
	/// 	(ii(0, 4), -2),
	/// 	(ii(4, 4), -4),
	/// 	(ii(4, 4), -8),
	/// ])
	/// .unwrap();
	///
	/// assert_eq!(
	/// 	map.last_key_value(),
	/// 	Some((&ii(4, 4), &-8))
	/// );
	pub fn last_key_value(&self) -> Option<(&K, &V)> {
		let (key, value_store) = self.inner.last_key_value()?;

		let last_value = value_store.last()?;

		Some((key, last_value))
	}

	/// Removes and returns the first entry in the map, if any.
	///
	/// The key of this entry is the minimum interval in the map. If multiple
	/// values are stored at that interval, the first value is removed and
	/// returned.
	///
	/// # Examples
	/// ```
	/// use nodit::ZosditMap;
	/// use nodit::interval::ii;
	///
	/// let mut map = ZosditMap::from_slice_strict_back([
	/// 	(ii(0, 0), -2),
	/// 	(ii(0, 0), -4),
	/// 	(ii(0, 4), -8),
	/// ])
	/// .unwrap();
	///
	/// assert_eq!(map.pop_first(), Some((ii(0, 0), -2)));
	/// assert_eq!(map.pop_first(), Some((ii(0, 0), -4)));
	/// assert_eq!(map.pop_first(), Some((ii(0, 4), -8)));
	/// assert_eq!(map.pop_first(), None);
	/// ```
	pub fn pop_first(&mut self) -> Option<(K, V)> {
		let mut entry = self.inner.first_entry()?;

		assert_ne!(entry.get().len(), 0);

		let (key, value) = if entry.get().len() == 1 {
			let (key, mut value_store) = entry.remove_entry();
			(key, value_store.remove(0))
		} else {
			let key = entry.key().clone();
			let value = entry.get_mut().remove(0);
			(key, value)
		};

		self.len -= 1;

		Some((key, value))
	}

	/// Removes and returns the last entry in the map, if any.
	///
	/// The key of this entry is the maximum interval in the map. If multiple
	/// values are stored at that interval, the last value is removed and
	/// returned.
	///
	/// # Examples
	/// ```
	/// use nodit::ZosditMap;
	/// use nodit::interval::ii;
	///
	/// let mut map = ZosditMap::from_slice_strict_back([
	/// 	(ii(0, 4), -2),
	/// 	(ii(4, 4), -4),
	/// 	(ii(4, 4), -8),
	/// ])
	/// .unwrap();
	///
	/// assert_eq!(map.pop_last(), Some((ii(4, 4), -8)));
	/// assert_eq!(map.pop_last(), Some((ii(4, 4), -4)));
	/// assert_eq!(map.pop_last(), Some((ii(0, 4), -2)));
	/// assert_eq!(map.pop_last(), None);
	/// ```
	pub fn pop_last(&mut self) -> Option<(K, V)> {
		let mut entry = self.inner.last_entry()?;

		assert_ne!(entry.get().len(), 0);

		let (key, value) = if entry.get().len() == 1 {
			let (key, mut value_store) = entry.remove_entry();
			(key, value_store.pop().unwrap())
		} else {
			let key = entry.key().clone();
			let value = entry.get_mut().pop().unwrap();
			(key, value)
		};

		self.len -= 1;

		Some((key, value))
	}

	/// Gets the last value stored in the `SmallVec` for the interval(s)
	/// that contain that point.
	///
	/// # Examples
	/// ```
	/// use nodit::ZosditMap;
	/// use nodit::interval::ii;
	///
	/// let map = ZosditMap::from_slice_strict_back([
	/// 	(ii(0, 4), -2),
	/// 	(ii(4, 4), -4),
	/// 	(ii(4, 4), -8),
	/// 	(ii(4, 8), -10),
	/// ])
	/// .unwrap();
	///
	/// assert_eq!(map.get_last_value_at_point(&0), Some(&-2));
	/// assert_eq!(map.get_last_value_at_point(&4), Some(&-10));
	/// assert_eq!(map.get_last_value_at_point(&10), None);
	/// ```
	pub fn get_last_value_at_point(&self, point: &I) -> Option<&V> {
		let mut cursor = self.inner.lower_bound(
			exclusive_comp_generator(point, Ordering::Greater),
			SearchBoundCustom::Included,
		);

		// the interval found starts at or after the point, if it doesn't contain
		// the point then only the previous one can
		if !cursor.key().is_some_and(|x| x.contains_point(point)) {
			cursor.move_prev();
		}

		cursor
			.key_value()
			.filter(|(x, _)| x.contains_point(point))
			.and_then(|(_, x)| x.last())
	}

	/// Removes the last value stored in the `SmallVec` for the interval(s)
	/// that contain that point.
	///
	/// # Examples
	/// ```
	/// use nodit::ZosditMap;
	/// use nodit::interval::ii;
	///
	/// let mut map = ZosditMap::from_slice_strict_back([
	/// 	(ii(0, 4), -2),
	/// 	(ii(4, 4), -4),
	/// 	(ii(4, 4), -8),
	/// 	(ii(4, 8), -10),
	/// ])
	/// .unwrap();
	///
	/// assert_eq!(map.get_last_value_at_point(&4), Some(&-10));
	/// assert_eq!(map.remove_last_value_at_point(&4), Some(-10));
	///
	/// assert_eq!(map.get_last_value_at_point(&4), Some(&-8));
	/// assert_eq!(map.remove_last_value_at_point(&4), Some(-8));
	///
	/// assert_eq!(map.get_last_value_at_point(&4), Some(&-4));
	/// assert_eq!(map.remove_last_value_at_point(&4), Some(-4));
	///
	/// assert_eq!(map.get_last_value_at_point(&4), Some(&-2));
	/// assert_eq!(map.remove_last_value_at_point(&4), Some(-2));
	///
	/// assert_eq!(map.get_last_value_at_point(&4), None);
	/// assert_eq!(map.remove_last_value_at_point(&4), None);
	/// ```
	pub fn remove_last_value_at_point(&mut self, point: &I) -> Option<V> {
		let mut cursor = self.inner.lower_bound_mut(
			exclusive_comp_generator(point, Ordering::Greater),
			SearchBoundCustom::Included,
		);

		// the interval found starts at or after the point, if it doesn't contain
		// the point then only the previous one can
		if !cursor.key().is_some_and(|x| x.contains_point(point)) {
			cursor.move_prev();
		}

		if let Some((key, value)) = cursor.key_value_mut()
			&& key.contains_point(point)
		{
			let last = value.pop().unwrap();

			if value.is_empty() {
				cursor.remove_current();
			}

			self.len -= 1;

			return Some(last);
		}

		None
	}

	/// Appends the value to the `SmallVec` corresponding to the interval.
	///
	/// If the given interval non-zero-overlaps one or more intervals already in the
	/// map, then an [`NonZeroOverlapError`] is returned and the map is not
	/// updated.
	///
	/// If the given interval is singular and there is an identical singular interval entry already
	/// in the map then the value is appended to the back on the internal `SmallVec`.
	///
	/// # Panics
	///
	/// Panics if the given interval is an invalid interval. See [`Invalid
	/// Intervals`](https://docs.rs/nodit/latest/nodit/index.html#invalid-intervals)
	/// for more details.
	///
	/// # Examples
	/// ```
	/// use nodit::ZosditMap;
	/// use nodit::interval::ii;
	///
	/// let mut map = ZosditMap::new();
	///
	/// assert_eq!(map.insert_strict_back(ii(0, 10), -2), Ok(()));
	/// assert_eq!(map.insert_strict_back(ii(10, 10), -4), Ok(()));
	/// assert_eq!(map.insert_strict_back(ii(10, 10), -6), Ok(()));
	///
	/// assert_eq!(
	/// 	map.into_iter().collect::<Vec<_>>(),
	/// 	[(ii(0, 10), -2), (ii(10, 10), -4), (ii(10, 10), -6)]
	/// );
	/// ```
	pub fn insert_strict_back(
		&mut self,
		interval: K,
		value: V,
	) -> Result<(), NonZeroOverlapError<V>> {
		invalid_interval_panic(&interval);

		if !self.is_zero_overlap(&interval) {
			Err(NonZeroOverlapError { value })
		} else {
			self.inner
				.entry(interval, |inner_interval, new_interval| {
					let start_result = exclusive_comp_generator(
						new_interval.start(),
						Ordering::Greater,
					)(inner_interval);
					let end_result = exclusive_comp_generator(
						new_interval.end(),
						Ordering::Less,
					)(inner_interval);

					match (start_result, end_result) {
						(Ordering::Greater, Ordering::Less) => Ordering::Equal,
						(Ordering::Less, Ordering::Less) => Ordering::Less,
						(Ordering::Greater, Ordering::Greater) => {
							Ordering::Greater
						}

						//not possible with non-zero-overlap
						(Ordering::Less, Ordering::Greater) => unreachable!(),
						(Ordering::Equal, Ordering::Less) => unreachable!(),
						(Ordering::Greater, Ordering::Equal) => unreachable!(),
						(Ordering::Equal, Ordering::Greater) => unreachable!(),
						(Ordering::Equal, Ordering::Equal) => unreachable!(),
						(Ordering::Less, Ordering::Equal) => unreachable!(),
					}
				})
				.or_default()
				.push(value);

			self.len += 1;

			Ok(())
		}
	}

	/// Returns `true` if the given interval zero-overlaps the intervals in
	/// the map, and `false` if not.
	///
	/// # Panics
	///
	/// Panics if the given interval is an invalid interval. See [`Invalid
	/// Intervals`](https://docs.rs/nodit/latest/nodit/index.html#invalid-intervals)
	/// for more details.
	///
	/// # Examples
	/// ```
	/// use nodit::ZosditMap;
	/// use nodit::interval::ii;
	///
	/// let mut map = ZosditMap::new();
	///
	/// assert_eq!(map.insert_strict_back(ii(0, 10), -2), Ok(()));
	/// assert_eq!(map.insert_strict_back(ii(10, 10), -4), Ok(()));
	/// assert_eq!(map.insert_strict_back(ii(10, 10), -6), Ok(()));
	///
	/// assert_eq!(map.is_zero_overlap(&ii(0, 0)), true);
	/// assert_eq!(map.is_zero_overlap(&ii(10, 10)), true);
	/// assert_eq!(map.is_zero_overlap(&ii(10, 12)), true);
	/// assert_eq!(map.is_zero_overlap(&ii(10, 12)), true);
	///
	/// assert_eq!(map.is_zero_overlap(&ii(0, 2)), false);
	/// assert_eq!(map.is_zero_overlap(&ii(4, 4)), false);
	/// assert_eq!(map.is_zero_overlap(&ii(4, 12)), false);
	/// ```
	pub fn is_zero_overlap<Q>(&self, interval: &Q) -> bool
	where
		Q: IntervalType<I>,
	{
		invalid_interval_panic(interval);

		//i had to draw all the different combinations of intervals on a piece of paper to find
		//this elegant solution, there are a surprising amount of different scenarios when you
		//start considering zero-sized intervals and things

		self.inner
			.range(
				exclusive_comp_generator(interval.start(), Ordering::Greater),
				SearchBoundCustom::Included,
				exclusive_comp_generator(interval.end(), Ordering::Less),
				SearchBoundCustom::Included,
			)
			.next()
			.is_none()
	}

	/// The same as [`NoditMap::cut()`] except it flattens the `SmallVec`s of values into the
	/// returned iterator.
	///
	/// See [`NoditMap::cut()`] for more details.
	///
	/// # Panics
	///
	/// Panics if the given interval is an invalid interval. See [`Invalid
	/// Intervals`](https://docs.rs/nodit/latest/nodit/index.html#invalid-intervals)
	/// for more details.
	///
	/// # Examples
	/// ```
	/// use nodit::ZosditMap;
	/// use nodit::interval::{ee, ii};
	///
	/// let mut base = ZosditMap::from_slice_strict_back([
	/// 	(ii(0, 4), -2),
	/// 	(ii(4, 4), -4),
	/// 	(ii(4, 4), -6),
	/// 	(ii(4, 8), -8),
	/// ])
	/// .unwrap();
	///
	/// assert_eq!(base.len(), 4);
	///
	/// let after_cut = ZosditMap::from_slice_strict_back([
	/// 	(ii(0, 2), -2),
	/// 	(ii(6, 8), -8),
	/// ])
	/// .unwrap();
	///
	/// assert_eq!(
	/// 	base.cut(ee(2, 6)).collect::<Vec<_>>(),
	/// 	[
	/// 		(ii(3, 4), -2),
	/// 		(ii(4, 4), -4),
	/// 		(ii(4, 4), -6),
	/// 		(ii(4, 5), -8)
	/// 	]
	/// );
	/// assert_eq!(base.len(), 2);
	/// assert_eq!(base, after_cut);
	/// ```
	pub fn cut<Q>(
		&mut self,
		interval: Q,
	) -> impl Iterator<Item = (K, V)> + use<I, K, V, Q>
	where
		Q: IntervalType<I>,
		V: Clone,
	{
		invalid_interval_panic(&interval);

		let mut result = Vec::new();

		let mut cursor = self.inner.upper_bound_mut(
			exclusive_comp_generator(interval.start(), Ordering::Less),
			SearchBoundCustom::Included,
		);

		// the interval found may end before the given one starts
		if !cursor.key().is_some_and(|x| x.overlaps(&interval)) {
			cursor.move_next();
		}

		while let Some(key) = cursor.key() {
			if !key.overlaps(&interval) {
				break;
			}

			let (key, value_store) = cursor.remove_current().unwrap();

			let cut_result = cut_interval(&key, &interval);

			// a singular leftover piece can be the same as the singular
			// interval next to it, then its values must join that entry
			// so that no key is in the map twice
			if let Some(before_cut) = cut_result.before_cut {
				self.len += value_store.len();

				cursor.move_prev();
				match cursor.key_value_mut() {
					Some((previous, previous_store))
						if previous.start() == before_cut.start()
							&& previous.end() == before_cut.end() =>
					{
						previous_store.extend(value_store.iter().cloned());
						cursor.move_next();
					}
					_ => {
						cursor.move_next();
						cursor.insert_before(
							K::from(before_cut),
							value_store.clone(),
						);
					}
				}
			}
			if let Some(after_cut) = cut_result.after_cut {
				self.len += value_store.len();

				match cursor.key_value_mut() {
					Some((next, next_store))
						if next.start() == after_cut.start()
							&& next.end() == after_cut.end() =>
					{
						next_store.splice(0..0, value_store.iter().cloned());
					}
					_ => {
						cursor.insert_before(
							K::from(after_cut),
							value_store.clone(),
						);
					}
				}
			}

			self.len -= value_store.len();
			result.extend(value_store.into_iter().map(|value| {
				(K::from(cut_result.inside_cut.clone().unwrap()), value)
			}));
		}

		result.into_iter()
	}

	/// The same as [`NoditMap::overlapping()`] except it flattens the `SmallVec`s of values into
	/// the returned iterator.
	///
	/// See [`NoditMap::overlapping()`] for more details.
	///
	/// # Panics
	///
	/// Panics if the given interval is an invalid interval. See [`Invalid
	/// Intervals`](https://docs.rs/nodit/latest/nodit/index.html#invalid-intervals)
	/// for more details.
	///
	/// # Examples
	/// ```
	/// use nodit::ZosditMap;
	/// use nodit::interval::{ee, ii};
	///
	/// let mut base = ZosditMap::from_slice_strict_back([
	/// 	(ii(0, 4), -2),
	/// 	(ii(4, 4), -4),
	/// 	(ii(4, 4), -6),
	/// 	(ii(4, 8), -8),
	/// 	(ii(8, 12), -10),
	/// ])
	/// .unwrap();
	///
	/// assert_eq!(
	/// 	base.overlapping(ii(4, 4)).collect::<Vec<_>>(),
	/// 	[
	/// 		(&ii(0, 4), &-2),
	/// 		(&ii(4, 4), &-4),
	/// 		(&ii(4, 4), &-6),
	/// 		(&ii(4, 8), &-8),
	/// 	]
	/// );
	/// ```
	pub fn overlapping<Q>(&self, interval: Q) -> impl Iterator<Item = (&K, &V)>
	where
		Q: IntervalType<I>,
	{
		invalid_interval_panic(&interval);

		let overlapping = self.inner.range(
			inclusive_comp_generator(interval.start(), Ordering::Less),
			SearchBoundCustom::Included,
			inclusive_comp_generator(interval.end(), Ordering::Greater),
			SearchBoundCustom::Included,
		);

		overlapping.flat_map(|(interval, value_store)| {
			value_store.iter().map(move |value| (interval, value))
		})
	}

	/// Returns an iterator over every entry in the map in ascending
	/// order.
	///
	/// # Examples
	/// ```
	/// use nodit::ZosditMap;
	/// use nodit::interval::ie;
	///
	/// let map = ZosditMap::from_slice_strict_back([
	/// 	(ie(1, 4), -2),
	/// 	(ie(4, 8), -4),
	/// 	(ie(8, 100), -6),
	/// ])
	/// .unwrap();
	///
	/// let mut iter = map.iter();
	///
	/// assert_eq!(iter.next(), Some((&ie(1, 4), &-2)));
	/// assert_eq!(iter.next(), Some((&ie(4, 8), &-4)));
	/// assert_eq!(iter.next(), Some((&ie(8, 100), &-6)));
	/// assert_eq!(iter.next(), None);
	/// ```
	pub fn iter(&self) -> impl DoubleEndedIterator<Item = (&K, &V)> {
		self.inner.iter().flat_map(|(interval, value_store)| {
			value_store.iter().map(move |value| (interval, value))
		})
	}

	/// Allocates a `ZosditMap` and moves the given entries from the given
	/// slice into the map using [`ZosditMap::insert_strict_back()`].
	///
	/// May return an `Err` while inserting. See
	/// [`NoditMap::insert_strict()`] for details.
	///
	/// # Panics
	///
	/// Panics if the given interval is an invalid interval. See [`Invalid
	/// Intervals`](https://docs.rs/nodit/latest/nodit/index.html#invalid-intervals)
	/// for more details.
	///
	/// # Examples
	/// ```
	/// use nodit::ZosditMap;
	/// use nodit::interval::ie;
	///
	/// let map = ZosditMap::from_slice_strict_back([
	/// 	(ie(1, 4), -2),
	/// 	(ie(4, 8), -4),
	/// 	(ie(8, 100), -6),
	/// ])
	/// .unwrap();
	/// ```
	pub fn from_slice_strict_back<const N: usize>(
		slice: [(K, V); N],
	) -> Result<ZosditMap<I, K, V>, NonZeroOverlapError<V>> {
		ZosditMap::from_iter_strict_back(slice.into_iter())
	}

	/// Collects a `ZosditMap` from an iterator of (interval,
	/// value) tuples using [`ZosditMap::insert_strict_back()`].
	///
	/// May return an `Err` while inserting. See
	/// [`ZosditMap::insert_strict_back()`] for details.
	///
	/// # Panics
	///
	/// Panics if the given interval is an invalid interval. See [`Invalid
	/// Intervals`](https://docs.rs/nodit/latest/nodit/index.html#invalid-intervals)
	/// for more details.
	///
	/// # Examples
	/// ```
	/// use nodit::ZosditMap;
	/// use nodit::interval::ie;
	///
	/// let slice = [(ie(1, 4), -2), (ie(4, 8), -4), (ie(8, 100), -6)];
	///
	/// let map: ZosditMap<_, _, _> = ZosditMap::from_iter_strict_back(
	/// 	slice
	/// 		.into_iter()
	/// 		.filter(|(interval, _)| interval.start() > &2),
	/// )
	/// .unwrap();
	/// ```
	pub fn from_iter_strict_back(
		iter: impl Iterator<Item = (K, V)>,
	) -> Result<ZosditMap<I, K, V>, NonZeroOverlapError<V>> {
		let mut map = ZosditMap::new();
		for (interval, value) in iter {
			map.insert_strict_back(interval, value)?;
		}
		Ok(map)
	}
}

impl<I, K, V> Default for ZosditMap<I, K, V> {
	fn default() -> Self {
		ZosditMap {
			len: 0,
			inner: BTreeMap::new(),
			phantom: PhantomData,
		}
	}
}

impl<I, K, V> IntoIterator for ZosditMap<I, K, V>
where
	I: PointType + 'static,
	K: IntervalType<I> + 'static,
	V: 'static,
{
	type Item = (K, V);
	type IntoIter = Box<dyn Iterator<Item = (K, V)>>;

	fn into_iter(self) -> Self::IntoIter {
		Box::new(self.inner.into_iter().flat_map(|(interval, value_store)| {
			value_store
				.into_iter()
				.map(move |value| (interval.clone(), value))
		}))
	}
}

#[cfg(feature = "serde")]
mod serde {
	use core::marker::PhantomData;

	use serde::de::{SeqAccess, Visitor};
	use serde::ser::SerializeSeq;
	use serde::{Deserialize, Deserializer, Serialize, Serializer};

	use crate::{IntervalType, PointType, ZosditMap};

	impl<I, K, V> Serialize for ZosditMap<I, K, V>
	where
		I: PointType,
		K: IntervalType<I> + Serialize,
		V: Serialize,
	{
		fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
		where
			S: Serializer,
		{
			let mut seq = serializer.serialize_seq(Some(self.len()))?;
			for (interval, value) in self.iter() {
				seq.serialize_element(&(interval, value))?;
			}
			seq.end()
		}
	}

	impl<'de, I, K, V> Deserialize<'de> for ZosditMap<I, K, V>
	where
		I: PointType,
		K: IntervalType<I> + Deserialize<'de>,
		V: Deserialize<'de>,
	{
		fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
		where
			D: Deserializer<'de>,
		{
			deserializer.deserialize_seq(ZosditMapVisitor {
				i: PhantomData,
				k: PhantomData,
				v: PhantomData,
			})
		}
	}

	struct ZosditMapVisitor<I, K, V> {
		i: PhantomData<I>,
		k: PhantomData<K>,
		v: PhantomData<V>,
	}

	impl<'de, I, K, V> Visitor<'de> for ZosditMapVisitor<I, K, V>
	where
		I: PointType,
		K: IntervalType<I> + Deserialize<'de>,
		V: Deserialize<'de>,
	{
		type Value = ZosditMap<I, K, V>;

		fn expecting(
			&self,
			formatter: &mut alloc::fmt::Formatter,
		) -> alloc::fmt::Result {
			formatter.write_str("a ZosditMap")
		}

		fn visit_seq<A>(self, mut access: A) -> Result<Self::Value, A::Error>
		where
			A: SeqAccess<'de>,
		{
			let mut map = ZosditMap::new();
			while let Some((interval, value)) = access.next_element()? {
				map.insert_strict_back(interval, value).or(Err(
					serde::de::Error::custom("intervals non-zero-overlap"),
				))?;
			}
			Ok(map)
		}
	}
}

#[cfg(test)]
mod tests {
	extern crate std;

	use alloc::vec;
	use std::dbg;

	use pretty_assertions::assert_eq;

	use super::*;
	use crate::interval::ii;

	#[test]
	fn is_nonzero_overlap_tests() {
		let test_cases = [
			((4, 10), vec![], true),
			((4, 10), vec![(3, 5)], false),
			((4, 10), vec![(3, 11)], false),
			((4, 10), vec![(3, 4)], true),
			((4, 10), vec![(4, 5)], false),
			((4, 10), vec![(10, 11)], true),
			((4, 10), vec![(9, 10)], false),
			((4, 10), vec![(3, 11)], false),
			((4, 10), vec![(4, 10)], false),
			((4, 10), vec![(5, 9)], false),
			((4, 10), vec![(3, 5), (9, 11)], false),
			((4, 10), vec![(4, 5), (9, 10)], false),
			((4, 10), vec![(3, 4), (10, 11)], true),
			//zero sized search
			((4, 4), vec![(3, 3)], true),
			((4, 4), vec![(4, 4)], true),
			((4, 4), vec![(5, 5)], true),
			((4, 4), vec![(3, 4)], true),
			((4, 4), vec![(4, 5)], true),
			((4, 4), vec![(3, 5)], false),
		];

		for ((start, end), map_intervals, expected) in test_cases {
			let mut map = ZosditMap::new();
			for (mi_start, mi_end) in map_intervals.clone() {
				map.insert_strict_back(ii(mi_start, mi_end), ()).unwrap();
			}

			let search_interval = ii(start, end);

			let result = map.is_zero_overlap(&search_interval);

			if result != expected {
				dbg!(&search_interval, map_intervals);
				panic!("result not equal to expected")
			}
		}
	}

	#[test]
	fn insert_strict_back_tests() {
		let mut map = ZosditMap::new();
		assert_eq!(map.len(), 0);

		map.insert_strict_back(ii(0_u8, 0), -8_i8).unwrap();
		assert_eq!(map.len(), 1);

		map.insert_strict_back(ii(0_u8, u8::MAX), -4_i8).unwrap();
		assert_eq!(map.len(), 2);

		let _ = map.insert_strict_back(ii(9_u8, 10), -4_i8);
		assert_eq!(map.len(), 2);
	}

	#[test]
	fn get_last_value_at_point_tests() {
		let mut map = ZosditMap::new();

		map.insert_strict_back(ii(0_u8, 4), -1_i8).unwrap();
		map.insert_strict_back(ii(4_u8, 8), -2_i8).unwrap();
		map.insert_strict_back(ii(8_u8, u8::MAX), -3_i8).unwrap();

		assert_eq!(map.get_last_value_at_point(&0_u8), Some(&-1));
		assert_eq!(map.get_last_value_at_point(&2_u8), Some(&-1));
		assert_eq!(map.get_last_value_at_point(&4_u8), Some(&-2));
		assert_eq!(map.get_last_value_at_point(&6_u8), Some(&-2));
		assert_eq!(map.get_last_value_at_point(&8_u8), Some(&-3));
		assert_eq!(map.get_last_value_at_point(&10_u8), Some(&-3));
		assert_eq!(map.get_last_value_at_point(&u8::MAX), Some(&-3));
	}

	#[test]
	fn last_value_at_point_before_next_interval_tests() {
		let mut map = ZosditMap::new();

		map.insert_strict_back(ii(2_u8, 4), -1_i8).unwrap();
		map.insert_strict_back(ii(4_u8, 4), -2_i8).unwrap();
		map.insert_strict_back(ii(6_u8, 8), -3_i8).unwrap();

		assert_eq!(map.get_last_value_at_point(&1), None);
		assert_eq!(map.get_last_value_at_point(&4), Some(&-2));
		assert_eq!(map.get_last_value_at_point(&5), None);
		assert_eq!(map.get_last_value_at_point(&8), Some(&-3));

		assert_eq!(map.remove_last_value_at_point(&4), Some(-2));
		assert_eq!(map.len(), 2);
		assert_eq!(map.remove_last_value_at_point(&4), Some(-1));
		assert_eq!(map.len(), 1);
		assert_eq!(map.remove_last_value_at_point(&4), None);
		assert_eq!(map.len(), 1);
	}

	#[test]
	fn remove_last_value_at_point_len_tests() {
		let mut map = ZosditMap::new();

		map.insert_strict_back(ii(4_u8, 4), -1_i8).unwrap();
		map.insert_strict_back(ii(4_u8, 4), -2_i8).unwrap();

		assert_eq!(map.remove_last_value_at_point(&4), Some(-2));
		assert_eq!(map.len(), 1);
		assert_eq!(map.remove_last_value_at_point(&4), Some(-1));
		assert!(map.is_empty());
	}

	#[test]
	fn cut_after_earlier_interval_tests() {
		let mut map = ZosditMap::new();

		map.insert_strict_back(ii(2_u8, 3), -1_i8).unwrap();
		map.insert_strict_back(ii(7_u8, 9), -2_i8).unwrap();

		let cut = map.cut(ii(5, 8));
		assert_eq!(cut.collect::<Vec<_>>(), vec![(ii(7, 8), -2)]);
		assert_eq!(
			map.iter().collect::<Vec<_>>(),
			vec![(&ii(2, 3), &-1), (&ii(9, 9), &-2)]
		);
	}

	#[test]
	fn cut_leaves_singular_before_same_singular_tests() {
		let mut map = ZosditMap::new();

		map.insert_strict_back(ii(3_u8, 3), -1_i8).unwrap();
		map.insert_strict_back(ii(3_u8, 5), -2_i8).unwrap();

		let cut = map.cut(ii(4, 7));
		assert_eq!(cut.collect::<Vec<_>>(), vec![(ii(4, 5), -2)]);
		assert_eq!(map.len(), 2);

		map.insert_strict_back(ii(3, 3), -3).unwrap();

		assert_eq!(map.len(), 3);
		assert_eq!(
			map.iter().collect::<Vec<_>>(),
			vec![(&ii(3, 3), &-1), (&ii(3, 3), &-2), (&ii(3, 3), &-3)]
		);
		assert_eq!(map.get_last_value_at_point(&3), Some(&-3));
	}

	#[test]
	fn cut_leaves_singular_after_same_singular_tests() {
		let mut map = ZosditMap::new();

		map.insert_strict_back(ii(3_u8, 5), -1_i8).unwrap();
		map.insert_strict_back(ii(5_u8, 5), -2_i8).unwrap();

		let cut = map.cut(ii(1, 4));
		assert_eq!(cut.collect::<Vec<_>>(), vec![(ii(3, 4), -1)]);
		assert_eq!(map.len(), 2);

		map.insert_strict_back(ii(5, 5), -3).unwrap();

		assert_eq!(map.len(), 3);
		assert_eq!(
			map.iter().collect::<Vec<_>>(),
			vec![(&ii(5, 5), &-1), (&ii(5, 5), &-2), (&ii(5, 5), &-3)]
		);
		assert_eq!(map.get_last_value_at_point(&5), Some(&-3));
	}

	#[test]
	fn cut_tests() {
		let mut map = ZosditMap::new();

		map.insert_strict_back(ii(0_u8, 0), -8_i8).unwrap();
		map.insert_strict_back(ii(0_u8, u8::MAX), -4_i8).unwrap();

		assert_eq!(map.len(), 2);

		assert_eq!(
			map.iter().collect::<Vec<_>>(),
			vec![(&ii(0, 0), &-8), (&ii(0, u8::MAX), &-4)]
		);

		let cut = map.cut(ii(0, u8::MAX));

		assert_eq!(map.len(), 0);

		assert_eq!(
			map.iter().collect::<Vec<_>>(),
			vec![],
			"invalid map after cut"
		);
		assert_eq!(
			cut.collect::<Vec<_>>(),
			vec![(ii(0, 0), -8), (ii(0, u8::MAX), -4)],
			"invalid cut"
		);
	}

	#[test]
	fn pop_first_tests() {
		let mut map = ZosditMap::new();
		assert_eq!(map.pop_first(), None);

		map.insert_strict_back(ii(2_u8, 2), -1_i8).unwrap();
		map.insert_strict_back(ii(2_u8, 2), -2_i8).unwrap();
		map.insert_strict_back(ii(2_u8, 4), -3_i8).unwrap();
		map.insert_strict_back(ii(4_u8, 4), -4_i8).unwrap();
		assert_eq!(map.len(), 4);

		assert_eq!(map.pop_first(), Some((ii(2, 2), -1)));
		assert_eq!(map.len(), 3);
		assert_eq!(map.first_key_value(), Some((&ii(2, 2), &-2)));

		assert_eq!(map.pop_first(), Some((ii(2, 2), -2)));
		assert_eq!(map.len(), 2);
		assert_eq!(map.first_key_value(), Some((&ii(2, 4), &-3)));

		assert_eq!(map.pop_first(), Some((ii(2, 4), -3)));
		assert_eq!(map.len(), 1);
		assert_eq!(map.first_key_value(), Some((&ii(4, 4), &-4)));

		assert_eq!(map.pop_first(), Some((ii(4, 4), -4)));
		assert_eq!(map.len(), 0);
		assert!(map.is_empty());
		assert_eq!(map.pop_first(), None);
	}

	#[test]
	fn pop_last_tests() {
		let mut map = ZosditMap::new();
		assert_eq!(map.pop_last(), None);

		map.insert_strict_back(ii(0_u8, 4), -1_i8).unwrap();
		map.insert_strict_back(ii(4_u8, 4), -2_i8).unwrap();
		map.insert_strict_back(ii(4_u8, 4), -3_i8).unwrap();
		assert_eq!(map.len(), 3);

		assert_eq!(map.pop_last(), Some((ii(4, 4), -3)));
		assert_eq!(map.len(), 2);
		assert_eq!(map.last_key_value(), Some((&ii(4, 4), &-2)));

		assert_eq!(map.pop_last(), Some((ii(4, 4), -2)));
		assert_eq!(map.len(), 1);
		assert_eq!(map.last_key_value(), Some((&ii(0, 4), &-1)));

		assert_eq!(map.pop_last(), Some((ii(0, 4), -1)));
		assert_eq!(map.len(), 0);
		assert!(map.is_empty());
		assert_eq!(map.pop_last(), None);
	}
}
