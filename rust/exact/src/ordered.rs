//! A balanced search tree over runs of bytes: how the view finds what it keeps by its key, in time
//! logarithmic in what it keeps, and takes it out again.
//!
//! Every node's two sides differ in height by one at most. A key is a run of bytes, and one
//! comparison of bytes is the whole order of the tree: whoever files a thing writes its key so
//! that the order of the bytes is the order it wants. The view files the record of obligations
//! by log and key, the desk's acts by their identity, and what falls due on a clock by when it
//! falls due, each in a tree of this one kind.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::num::Cmp;

/// A balanced search tree from keys to values.
pub(crate) enum Map<V> {
    Empty,
    Node {
        key: Vec<u8>,
        value: V,
        height: usize,
        lower: Box<Map<V>>,
        higher: Box<Map<V>>,
    },
}

/// The order of two runs of bytes: by their first byte that differs, and a run before every
/// longer run it begins.
pub(crate) fn bytes_compare(left: &[u8], right: &[u8]) -> Cmp {
    let mut i: usize = 0;
    loop {
        if i == left.len() {
            if i == right.len() {
                return Cmp::Equal;
            }
            return Cmp::Less;
        }
        if i == right.len() {
            return Cmp::Greater;
        }
        if left[i] < right[i] {
            return Cmp::Less;
        }
        if left[i] > right[i] {
            return Cmp::Greater;
        }
        i += 1;
    }
}

pub(crate) fn height_of<V>(map: &Map<V>) -> usize {
    match map {
        Map::Empty => 0,
        Map::Node {
            key: _,
            value: _,
            height,
            lower: _,
            higher: _,
        } => *height,
    }
}

/// A node over two sides, at the height they make.
fn joined<V>(key: Vec<u8>, value: V, lower: Map<V>, higher: Map<V>) -> Map<V> {
    let low = height_of(&lower);
    let high = height_of(&higher);
    let below = if low < high { high } else { low };
    Map::Node {
        key,
        value,
        height: below + 1,
        lower: Box::new(lower),
        higher: Box::new(higher),
    }
}

/// A node whose lower side's higher child is the taller, made level by turning that child up
/// into the node's place.
fn turned_twice_from_lower<V>(
    key: Vec<u8>,
    value: V,
    up: Vec<u8>,
    up_value: V,
    outer: Map<V>,
    inner: Map<V>,
    higher: Map<V>,
) -> Map<V> {
    match inner {
        Map::Empty => joined(up, up_value, outer, joined(key, value, Map::Empty, higher)),
        Map::Node {
            key: middle,
            value: middle_value,
            height: _,
            lower: inner_lower,
            higher: inner_higher,
        } => joined(
            middle,
            middle_value,
            joined(up, up_value, outer, *inner_lower),
            joined(key, value, *inner_higher, higher),
        ),
    }
}

/// A node whose lower side is two taller than its higher side, made level by turning the
/// lower side's root, or that root's higher child, up into the node's place.
fn rotated_from_lower<V>(key: Vec<u8>, value: V, lower: Map<V>, higher: Map<V>) -> Map<V> {
    match lower {
        Map::Empty => joined(key, value, Map::Empty, higher),
        Map::Node {
            key: up,
            value: up_value,
            height: _,
            lower: outer,
            higher: inner,
        } => {
            let outer_height = height_of(&outer);
            let inner_height = height_of(&inner);
            if outer_height < inner_height {
                turned_twice_from_lower(key, value, up, up_value, *outer, *inner, higher)
            } else {
                joined(up, up_value, *outer, joined(key, value, *inner, higher))
            }
        }
    }
}

/// A node whose higher side's lower child is the taller, made level by turning that child up
/// into the node's place.
fn turned_twice_from_higher<V>(
    key: Vec<u8>,
    value: V,
    up: Vec<u8>,
    up_value: V,
    lower: Map<V>,
    inner: Map<V>,
    outer: Map<V>,
) -> Map<V> {
    match inner {
        Map::Empty => joined(up, up_value, joined(key, value, lower, Map::Empty), outer),
        Map::Node {
            key: middle,
            value: middle_value,
            height: _,
            lower: inner_lower,
            higher: inner_higher,
        } => joined(
            middle,
            middle_value,
            joined(key, value, lower, *inner_lower),
            joined(up, up_value, *inner_higher, outer),
        ),
    }
}

/// A node whose higher side is two taller than its lower side, made level by turning the
/// higher side's root, or that root's lower child, up into the node's place.
fn rotated_from_higher<V>(key: Vec<u8>, value: V, lower: Map<V>, higher: Map<V>) -> Map<V> {
    match higher {
        Map::Empty => joined(key, value, lower, Map::Empty),
        Map::Node {
            key: up,
            value: up_value,
            height: _,
            lower: inner,
            higher: outer,
        } => {
            let outer_height = height_of(&outer);
            let inner_height = height_of(&inner);
            if outer_height < inner_height {
                turned_twice_from_higher(key, value, up, up_value, lower, *inner, *outer)
            } else {
                joined(up, up_value, joined(key, value, lower, *inner), *outer)
            }
        }
    }
}

/// A node over two sides that differ in height by two at most, made level. A side differs from
/// the other by two at most after one key is put in or taken out of it.
fn balanced<V>(key: Vec<u8>, value: V, lower: Map<V>, higher: Map<V>) -> Map<V> {
    let low = height_of(&lower);
    let high = height_of(&higher);
    if low > high + 1 {
        rotated_from_lower(key, value, lower, higher)
    } else if high > low + 1 {
        rotated_from_higher(key, value, lower, higher)
    } else {
        joined(key, value, lower, higher)
    }
}

/// The tree with this value under this key, in place of any there was.
pub(crate) fn put<V>(map: Map<V>, key: Vec<u8>, value: V) -> Map<V> {
    match map {
        Map::Empty => joined(key, value, Map::Empty, Map::Empty),
        Map::Node {
            key: here,
            value: held,
            height,
            lower,
            higher,
        } => {
            let order = bytes_compare(&key, &here);
            match order {
                Cmp::Less => balanced(here, held, put(*lower, key, value), *higher),
                Cmp::Greater => balanced(here, held, *lower, put(*higher, key, value)),
                Cmp::Equal => Map::Node {
                    key: here,
                    value,
                    height,
                    lower,
                    higher,
                },
            }
        }
    }
}

/// The value under a key, where there is one.
pub(crate) fn get<'a, V>(map: &'a Map<V>, key: &[u8]) -> Option<&'a V> {
    match map {
        Map::Empty => None,
        Map::Node {
            key: here,
            value,
            height: _,
            lower,
            higher,
        } => {
            let order = bytes_compare(key, here);
            match order {
                Cmp::Less => get(lower, key),
                Cmp::Greater => get(higher, key),
                Cmp::Equal => Some(value),
            }
        }
    }
}

/// The value under the least key, where the tree holds any.
pub(crate) fn first<V>(map: &Map<V>) -> Option<&V> {
    match map {
        Map::Empty => None,
        Map::Node {
            key: _,
            value,
            height: _,
            lower,
            higher: _,
        } => match first(lower) {
            Some(found) => Some(found),
            None => Some(value),
        },
    }
}

/// A tree with one key taken out, and the value that was under it, where there was one.
pub(crate) struct Taken<V> {
    pub(crate) rest: Map<V>,
    pub(crate) value: Option<V>,
}

/// A node's least key taken out, with its value, and the rest of the node.
struct Least<V> {
    rest: Map<V>,
    key: Vec<u8>,
    value: V,
}

fn least_of<V>(key: Vec<u8>, value: V, lower: Map<V>, higher: Map<V>) -> Least<V> {
    match lower {
        Map::Empty => Least {
            rest: higher,
            key,
            value,
        },
        Map::Node {
            key: below,
            value: below_value,
            height: _,
            lower: inner,
            higher: outer,
        } => {
            let Least {
                rest,
                key: least_key,
                value: least_value,
            } = least_of(below, below_value, *inner, *outer);
            Least {
                rest: balanced(key, value, rest, higher),
                key: least_key,
                value: least_value,
            }
        }
    }
}

/// A node's two sides, once its own key is taken out, as one tree: the least key of the higher
/// side takes the node's place.
fn without_root<V>(lower: Map<V>, higher: Map<V>) -> Map<V> {
    match higher {
        Map::Empty => lower,
        Map::Node {
            key,
            value,
            height: _,
            lower: inner,
            higher: outer,
        } => {
            let Least {
                rest,
                key: least_key,
                value: least_value,
            } = least_of(key, value, *inner, *outer);
            balanced(least_key, least_value, lower, rest)
        }
    }
}

/// The tree with a key taken out.
pub(crate) fn take<V>(map: Map<V>, key: &[u8]) -> Taken<V> {
    match map {
        Map::Empty => Taken {
            rest: Map::Empty,
            value: None,
        },
        Map::Node {
            key: here,
            value,
            height: _,
            lower,
            higher,
        } => {
            let order = bytes_compare(key, &here);
            match order {
                Cmp::Less => {
                    let Taken { rest, value: found } = take(*lower, key);
                    Taken {
                        rest: balanced(here, value, rest, *higher),
                        value: found,
                    }
                }
                Cmp::Greater => {
                    let Taken { rest, value: found } = take(*higher, key);
                    Taken {
                        rest: balanced(here, value, *lower, rest),
                        value: found,
                    }
                }
                Cmp::Equal => Taken {
                    rest: without_root(*lower, *higher),
                    value: Some(value),
                },
            }
        }
    }
}

/// The tree with its least key taken out, and the value that was under it.
pub(crate) fn take_first<V>(map: Map<V>) -> Taken<V> {
    match map {
        Map::Empty => Taken {
            rest: Map::Empty,
            value: None,
        },
        Map::Node {
            key,
            value,
            height: _,
            lower,
            higher,
        } => {
            let Least {
                rest,
                key: _,
                value: least_value,
            } = least_of(key, value, *lower, *higher);
            Taken {
                rest,
                value: Some(least_value),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    //! Claims about the tree: it stays balanced as keys go in and come out in the order that
    //! would stack a tree that never turns into a chain, and every key is found where it was
    //! filed until it is taken out.

    use super::{first, get, height_of, put, take, take_first, Map};

    /// The greatest height a tree of this many keys can have where no node's sides differ in
    /// height by more than one. The fewest keys a tree of height h holds is N(h), with N(0) = 0,
    /// N(1) = 1 and N(h) = N(h - 1) + N(h - 2) + 1.
    fn tallest(keys: usize) -> usize {
        let mut height = 0;
        let mut fewest = 0;
        let mut fewest_lower = 0;
        loop {
            let next = fewest + fewest_lower + 1;
            if next > keys {
                return height;
            }
            fewest_lower = fewest;
            fewest = next;
            height += 1;
        }
    }

    fn key(n: usize) -> Vec<u8> {
        format!("{n:04}").into_bytes()
    }

    /// Every node's sides differ in height by one at most, and each node's height is one more
    /// than its taller side's.
    fn is_balanced<V>(map: &Map<V>) -> bool {
        match map {
            Map::Empty => true,
            Map::Node {
                height,
                lower,
                higher,
                ..
            } => {
                let low = height_of(lower);
                let high = height_of(higher);
                let level = low.abs_diff(high) <= 1;
                level && *height == low.max(high) + 1 && is_balanced(lower) && is_balanced(higher)
            }
        }
    }

    fn filled(count: usize) -> Map<usize> {
        let mut map = Map::Empty;
        for n in 0..count {
            map = put(map, key(n), n);
            assert!(height_of(&map) <= tallest(n + 1));
        }
        map
    }

    #[test]
    fn keys_put_in_ascending_order_stay_balanced_and_are_found() {
        assert!(tallest(3) == 2 && tallest(4) == 3 && tallest(1000) == 14);
        let map = filled(1000);
        assert!(is_balanced(&map));
        for n in [0, 1, 499, 998, 999] {
            assert!(get(&map, &key(n)) == Some(&n));
        }
        assert!(get(&map, &key(1000)).is_none());
        // A value put under a key held is in place of the one there.
        let map = put(map, key(7), 7000);
        assert!(get(&map, &key(7)) == Some(&7000));
        assert!(height_of(&map) <= tallest(1000));
    }

    /// Keys taken out from the front, the back and the middle leave a balanced tree in which
    /// every other key is found and none taken out is.
    #[test]
    fn keys_taken_out_leave_a_balanced_tree() {
        let mut map = filled(1000);
        let mut taken: Vec<usize> = Vec::new();
        for n in (0..1000).step_by(3).chain([999, 998, 500]) {
            let out = take(map, &key(n));
            if taken.contains(&n) {
                assert!(out.value.is_none());
            } else {
                assert!(out.value == Some(n));
                taken.push(n);
            }
            map = out.rest;
            assert!(is_balanced(&map));
        }
        for n in 0..1000 {
            assert!(get(&map, &key(n)).is_some() == !taken.contains(&n));
        }
        assert!(height_of(&map) <= tallest(1000 - taken.len()));
    }

    /// The first key is the least, and taking the first again and again gives every value in
    /// the order of their keys.
    #[test]
    fn the_first_key_is_the_least() {
        let mut map: Map<usize> = Map::Empty;
        for n in [5, 3, 9, 1, 7, 2, 8] {
            map = put(map, key(n), n);
        }
        assert!(first(&map) == Some(&1));
        let mut order: Vec<usize> = Vec::new();
        loop {
            let out = take_first(map);
            map = out.rest;
            match out.value {
                Some(n) => order.push(n),
                None => break,
            }
            assert!(is_balanced(&map));
        }
        assert!(order == vec![1, 2, 3, 5, 7, 8, 9]);
        assert!(first(&map).is_none());
    }
}
