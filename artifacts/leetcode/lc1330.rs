use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn abs_diff(a: int, b: int) -> int {
    if a >= b { a - b } else { b - a }
}

pub open spec fn spec_max(a: int, b: int) -> int {
    if a >= b { a } else { b }
}

pub open spec fn spec_min(a: int, b: int) -> int {
    if a <= b { a } else { b }
}

pub open spec fn array_value_upto(s: Seq<i32>, n: int) -> int
    decreases n
{
    if n <= 0 { 0 }
    else { array_value_upto(s, n - 1) + abs_diff(s[n - 1] as int, s[n] as int) }
}

pub open spec fn array_value(s: Seq<i32>) -> int {
    array_value_upto(s, s.len() as int - 1)
}

pub open spec fn reversal_gain(s: Seq<i32>, l: int, r: int) -> int {
    let n = s.len() as int;
    let left_change = if l > 0 {
        abs_diff(s[l - 1] as int, s[r] as int) - abs_diff(s[l - 1] as int, s[l] as int)
    } else { 0int };
    let right_change = if r < n - 1 {
        abs_diff(s[l] as int, s[r + 1] as int) - abs_diff(s[r] as int, s[r + 1] as int)
    } else { 0int };
    left_change + right_change
}

impl Solution {
    proof fn lemma_interior_gain_bound(a1: int, b1: int, a2: int, b2: int, min_of_max: int, max_of_min: int)
        requires
            min_of_max <= spec_max(a1, b1),
            min_of_max <= spec_max(a2, b2),
            max_of_min >= spec_min(a1, b1),
            max_of_min >= spec_min(a2, b2),
        ensures
            (abs_diff(a1, a2) - abs_diff(a1, b1)) + (abs_diff(b1, b2) - abs_diff(a2, b2))
                <= spec_max(0, 2 * (max_of_min - min_of_max)),
    {
    }

    proof fn lemma_interior_gain_exact(a1: int, b1: int, a2: int, b2: int)
        requires
            spec_max(a1, b1) < spec_min(a2, b2),
        ensures
            (abs_diff(a1, a2) - abs_diff(a1, b1)) + (abs_diff(b1, b2) - abs_diff(a2, b2))
                == 2 * (spec_min(a2, b2) - spec_max(a1, b1)),
            (abs_diff(a2, a1) - abs_diff(a2, b2)) + (abs_diff(b2, b1) - abs_diff(a1, b1))
                == 2 * (spec_min(a2, b2) - spec_max(a1, b1)),
    {
    }

    pub fn max_value_after_reverse(nums: Vec<i32>) -> (result: i32)
        requires
            2 <= nums@.len() <= 30000,
            forall |i: int| 0 <= i < nums@.len() ==> -100000 <= #[trigger] nums@[i] <= 100000,
            forall |l: int, r: int| 0 <= l && l <= r && r < nums@.len() ==>
                array_value(nums@) + #[trigger] reversal_gain(nums@, l, r) <= i32::MAX as int,
        ensures
            forall |l: int, r: int| 0 <= l && l <= r && r < nums@.len() ==>
                result as int >= array_value(nums@) + #[trigger] reversal_gain(nums@, l, r),
            exists |l: int, r: int| 0 <= l && l <= r && r < nums@.len() &&
                result as int == array_value(nums@) + reversal_gain(nums@, l, r),
    {
        let n = nums.len();
        let mut total: i64 = 0;
        let mut gain: i64 = 0;
        let mut min_of_max: i64 = 200001;
        let mut max_of_min: i64 = -200001;
        let mut i: usize = 0;
        let ghost mut best_l: int = 0;
        let ghost mut best_r: int = 0;
        let ghost mut idx_min_max: int = 0;
        let ghost mut idx_max_min: int = 0;
        while i < n - 1
            invariant
                0 <= i <= n - 1,
                n == nums@.len(),
                2 <= n <= 30000,
                forall |k: int| 0 <= k < n ==> -100000 <= #[trigger] nums@[k] <= 100000,
                0 <= total <= 200000 * (i as int),
                total as int == array_value_upto(nums@, i as int),
                0 <= gain <= 400000,
                0 <= best_l <= best_r < n,
                gain as int == reversal_gain(nums@, best_l, best_r),
                forall |r: int| 0 <= r < i ==> gain as int >= #[trigger] reversal_gain(nums@, 0, r),
                forall |l: int| 1 <= l <= i ==> gain as int >= #[trigger] reversal_gain(nums@, l, n - 1),
                i == 0 ==> min_of_max == 200001 && max_of_min == -200001,
                i > 0 ==> -100000 <= min_of_max <= 100000 && -100000 <= max_of_min <= 100000,
                i > 0 ==> 0 <= idx_min_max < i && min_of_max as int == spec_max(nums@[idx_min_max] as int, nums@[idx_min_max + 1] as int),
                i > 0 ==> 0 <= idx_max_min < i && max_of_min as int == spec_min(nums@[idx_max_min] as int, nums@[idx_max_min + 1] as int),
                forall |k: int| 0 <= k < i ==> min_of_max as int <= spec_max(#[trigger] nums@[k] as int, nums@[k + 1] as int),
                forall |k: int| 0 <= k < i ==> max_of_min as int >= spec_min(#[trigger] nums@[k] as int, nums@[k + 1] as int),
            decreases (n - 1) - i,
        {
            let a = nums[i] as i64;
            let b = nums[i + 1] as i64;
            let diff: i64 = if a >= b { a - b } else { b - a };
            total = total + diff;
            let first = nums[0] as i64;
            let last = nums[n - 1] as i64;
            let g1: i64 = (if first >= b { first - b } else { b - first }) - diff;
            let g2: i64 = (if last >= a { last - a } else { a - last }) - diff;
            if g1 > gain {
                gain = g1;
                proof {
                    best_l = 0;
                    best_r = i as int;
                }
            }
            if g2 > gain {
                gain = g2;
                proof {
                    best_l = (i + 1) as int;
                    best_r = (n - 1) as int;
                }
            }
            let pair_max: i64 = if a >= b { a } else { b };
            let pair_min: i64 = if a <= b { a } else { b };
            if pair_max < min_of_max {
                min_of_max = pair_max;
                proof {
                    idx_min_max = i as int;
                }
            }
            if pair_min > max_of_min {
                max_of_min = pair_min;
                proof {
                    idx_max_min = i as int;
                }
            }
            i = i + 1;
        }
        let interior: i64 = if max_of_min > min_of_max {
            2 * (max_of_min - min_of_max)
        } else {
            0
        };
        if interior > gain {
            gain = interior;
            proof {
                assert(max_of_min > min_of_max);
                Self::lemma_interior_gain_exact(
                    nums@[idx_min_max] as int,
                    nums@[idx_min_max + 1] as int,
                    nums@[idx_max_min] as int,
                    nums@[idx_max_min + 1] as int,
                );
                if idx_min_max < idx_max_min {
                    best_l = idx_min_max + 1;
                    best_r = idx_max_min;
                } else {
                    assert(idx_max_min < idx_min_max);
                    best_l = idx_max_min + 1;
                    best_r = idx_min_max;
                }
                assert(gain as int == reversal_gain(nums@, best_l, best_r));
            }
        }
        proof {
            assert(total as int == array_value(nums@));
            assert(0 <= best_l <= best_r < n);
            assert(gain as int == reversal_gain(nums@, best_l, best_r));
            assert(total as int + gain as int <= i32::MAX as int);
            assert forall |l: int, r: int| 0 <= l && l <= r && r < nums@.len() implies
                total as int + gain as int >= array_value(nums@) + #[trigger] reversal_gain(nums@, l, r) by {
                if l == 0 && r == n - 1 {
                    assert(reversal_gain(nums@, l, r) == 0);
                } else if l == 0 {
                    assert(gain as int >= reversal_gain(nums@, 0, r));
                } else if r == n - 1 {
                    assert(gain as int >= reversal_gain(nums@, l, n - 1));
                } else {
                    assert(min_of_max as int <= spec_max(nums@[l - 1] as int, nums@[l] as int));
                    assert(min_of_max as int <= spec_max(nums@[r] as int, nums@[r + 1] as int));
                    assert(max_of_min as int >= spec_min(nums@[l - 1] as int, nums@[l] as int));
                    assert(max_of_min as int >= spec_min(nums@[r] as int, nums@[r + 1] as int));
                    Self::lemma_interior_gain_bound(
                        nums@[l - 1] as int,
                        nums@[l] as int,
                        nums@[r] as int,
                        nums@[r + 1] as int,
                        min_of_max as int,
                        max_of_min as int,
                    );
                }
            }
        }
        (total + gain) as i32
    }
}

}
