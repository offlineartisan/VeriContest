use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn count(s: Seq<i32>, v: i32) -> int
        decreases s.len(),
    {
        if s.len() == 0 {
            0
        } else {
            (if s.last() == v { 1int } else { 0int }) + Self::count(s.drop_last(), v)
        }
    }

    proof fn lemma_count_bounds(s: Seq<i32>, v: i32)
        ensures
            0 <= Self::count(s, v) <= s.len(),
        decreases s.len(),
    {
        if s.len() > 0 {
            Self::lemma_count_bounds(s.drop_last(), v);
        }
    }

    proof fn lemma_count_out_of_range(s: Seq<i32>, v: i32)
        requires
            forall |i: int| 0 <= i < s.len() ==> s[i] != v,
        ensures
            Self::count(s, v) == 0,
        decreases s.len(),
    {
        if s.len() > 0 {
            Self::lemma_count_out_of_range(s.drop_last(), v);
        }
    }

    pub fn can_be_equal(target: Vec<i32>, arr: Vec<i32>) -> (res: bool)
        requires
            target.len() == arr.len(),
            1 <= target.len() <= 1000,
            forall |i: int| 0 <= i < target.len() ==> 1 <= #[trigger] target[i] <= 1000,
            forall |i: int| 0 <= i < arr.len() ==> 1 <= #[trigger] arr[i] <= 1000,
        ensures
            res == (forall |v: i32| Self::count(target@, v) == Self::count(arr@, v)),
    {
        let n = target.len();
        let mut counts: Vec<i32> = Vec::new();
        let mut k: usize = 0;
        while k < 1001
            invariant
                0 <= k <= 1001,
                counts.len() == k,
                forall |x: int| 0 <= x < k ==> counts[x] == 0,
            decreases 1001 - k,
        {
            counts.push(0i32);
            k = k + 1;
        }
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == target.len(),
                target.len() == arr.len(),
                1 <= n <= 1000,
                counts.len() == 1001,
                counts[0] == 0,
                forall |idx: int| 0 <= idx < target.len() ==> 1 <= #[trigger] target[idx] <= 1000,
                forall |idx: int| 0 <= idx < arr.len() ==> 1 <= #[trigger] arr[idx] <= 1000,
                forall |v: int| 1 <= v <= 1000 ==>
                    counts[v] as int == Self::count(target@.subrange(0, i as int), v as i32)
                        - Self::count(arr@.subrange(0, i as int), v as i32),
                forall |v: int| 1 <= v <= 1000 ==> -(i as int) <= #[trigger] counts[v] <= i as int,
            decreases n - i,
        {
            let tv = target[i];
            let av = arr[i];
            counts.set(tv as usize, counts[tv as usize] + 1);
            counts.set(av as usize, counts[av as usize] - 1);
            proof {
                assert(target@.subrange(0, (i + 1) as int).drop_last() =~= target@.subrange(0, i as int));
                assert(arr@.subrange(0, (i + 1) as int).drop_last() =~= arr@.subrange(0, i as int));
                assert forall |v: int| 1 <= v <= 1000 implies
                    counts[v] as int == Self::count(target@.subrange(0, (i + 1) as int), v as i32)
                        - Self::count(arr@.subrange(0, (i + 1) as int), v as i32)
                    && -((i + 1) as int) <= counts[v] <= (i + 1) as int
                by {
                    Self::lemma_count_bounds(target@.subrange(0, (i + 1) as int), v as i32);
                    Self::lemma_count_bounds(arr@.subrange(0, (i + 1) as int), v as i32);
                };
            }
            i = i + 1;
        }
        proof {
            assert(target@.subrange(0, n as int) =~= target@);
            assert(arr@.subrange(0, n as int) =~= arr@);
        }
        let mut k2: usize = 0;
        while k2 < 1001
            invariant
                0 <= k2 <= 1001,
                counts.len() == 1001,
                counts[0] == 0,
                forall |v: int| 1 <= v <= 1000 ==>
                    counts[v] as int == Self::count(target@, v as i32) - Self::count(arr@, v as i32),
                forall |v: int| 0 <= v < k2 ==> counts[v] == 0,
            decreases 1001 - k2,
        {
            if counts[k2] != 0 {
                proof {
                    assert(1 <= k2 <= 1000);
                    assert(Self::count(target@, k2 as i32) != Self::count(arr@, k2 as i32));
                }
                return false;
            }
            k2 = k2 + 1;
        }
        proof {
            assert forall |v: i32| Self::count(target@, v) == Self::count(arr@, v) by {
                if 1 <= v <= 1000 {
                    assert(counts[v as int] == 0);
                } else {
                    Self::lemma_count_out_of_range(target@, v);
                    Self::lemma_count_out_of_range(arr@, v);
                }
            };
        }
        true
    }
}

}
