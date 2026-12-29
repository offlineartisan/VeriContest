use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn to_int_seq(s: Seq<i32>) -> Seq<int> {
        Seq::new(s.len(), |i: int| s[i] as int)
    }

    pub open spec fn min_index_prefix(s: Seq<int>, end: int) -> int
        decreases end,
    {
        if end <= 1 {
            0
        } else {
            let j = Self::min_index_prefix(s, end - 1);
            if s[end - 1] < s[j] {
                end - 1
            } else {
                j
            }
        }
    }

    pub open spec fn apply_once(s: Seq<int>, multiplier: int) -> Seq<int> {
        if s.len() == 0 {
            s
        } else {
            let idx = Self::min_index_prefix(s, s.len() as int);
            s.update(idx, s[idx] * multiplier)
        }
    }

    pub open spec fn after_k(s: Seq<int>, k: int, multiplier: int) -> Seq<int>
        decreases k,
    {
        if k <= 0 {
            s
        } else {
            Self::apply_once(Self::after_k(s, k - 1, multiplier), multiplier)
        }
    }

    spec fn pow5(e: int) -> int
        decreases e,
    {
        if e <= 0 { 1 } else { 5 * Self::pow5(e - 1) }
    }

    proof fn lemma_pow5_mono(a: int, b: int)
        requires
            0 <= a <= b,
        ensures
            1 <= Self::pow5(a) <= Self::pow5(b),
        decreases b,
    {
        if a < b {
            Self::lemma_pow5_mono(a, b - 1);
        } else if a > 0 {
            Self::lemma_pow5_mono(a - 1, b - 1);
        }
    }

    proof fn lemma_pow5_bounds(e: int)
        requires
            0 <= e <= 10,
        ensures
            1 <= Self::pow5(e) <= 9_765_625,
            e < 10 ==> Self::pow5(e) <= 1_953_125,
            e < 10 ==> Self::pow5(e + 1) == 5 * Self::pow5(e),
    {
        reveal_with_fuel(Solution::pow5, 11);
        assert(Self::pow5(9) == 1_953_125);
        assert(Self::pow5(10) == 9_765_625);
        Self::lemma_pow5_mono(e, 10);
        if e < 10 {
            Self::lemma_pow5_mono(e, 9);
        }
    }

    pub fn get_final_state(nums: Vec<i32>, k: i32, multiplier: i32) -> (result: Vec<i32>)
        requires
            1 <= nums.len() <= 100,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100,
            1 <= k <= 10,
            1 <= multiplier <= 5,
        ensures
            result.len() == nums.len(),
            forall |i: int| 0 <= i < result.len() ==> {
                &&& 1 <= #[trigger] result[i]
                &&& result[i] as int == Self::after_k(Self::to_int_seq(nums@), k as int, multiplier as int)[i]
            },
    {
        let ghost orig = nums@;
        let mut nums = nums;
        let n = nums.len();
        let mut step: i32 = 0;
        while step < k
            invariant
                0 <= step <= k,
                1 <= k <= 10,
                1 <= multiplier <= 5,
                n == nums.len(),
                n == orig.len(),
                1 <= n <= 100,
                Self::to_int_seq(nums@) =~= Self::after_k(Self::to_int_seq(orig), step as int, multiplier as int),
                forall |i: int| 0 <= i < n ==> 1 <= #[trigger] nums[i] <= 100 * Self::pow5(step as int),
            decreases k - step,
        {
            let mut min_idx: usize = 0;
            let mut j: usize = 1;
            while j < n
                invariant
                    1 <= j <= n,
                    n == nums.len(),
                    0 <= min_idx < j,
                    min_idx as int == Self::min_index_prefix(Self::to_int_seq(nums@), j as int),
                decreases n - j,
            {
                if nums[j] < nums[min_idx] {
                    min_idx = j;
                }
                j = j + 1;
            }
            proof {
                Self::lemma_pow5_bounds(step as int);
                assert(1 <= (nums[min_idx as int] as int) * (multiplier as int) <= 100 * Self::pow5((step + 1) as int)) by (nonlinear_arith)
                    requires
                        1 <= nums[min_idx as int] <= 100 * Self::pow5(step as int),
                        1 <= multiplier <= 5,
                        Self::pow5((step + 1) as int) == 5 * Self::pow5(step as int);
            }
            let ghost prev_seq = Self::to_int_seq(nums@);
            let old_val: i32 = nums[min_idx];
            let new_val: i32 = old_val * multiplier;
            nums.set(min_idx, new_val);
            proof {
                assert(Self::to_int_seq(nums@) =~= prev_seq.update(min_idx as int, new_val as int));
                assert(Self::to_int_seq(nums@) =~= Self::after_k(Self::to_int_seq(orig), (step + 1) as int, multiplier as int));
                Self::lemma_pow5_bounds(step as int);
            }
            step = step + 1;
        }
        nums
    }
}

}
