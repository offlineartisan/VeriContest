use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn sum_range(nums: Seq<i32>, lo: int, hi: int) -> int
        decreases hi - lo
    {
        if lo >= hi { 0 }
        else { nums[lo] as int + Self::sum_range(nums, lo + 1, hi) }
    }

    proof fn lemma_sum_range_append(nums: Seq<i32>, lo: int, hi: int)
        requires
            0 <= lo <= hi < nums.len(),
        ensures
            Self::sum_range(nums, lo, hi + 1) == Self::sum_range(nums, lo, hi) + nums[hi] as int,
        decreases hi - lo,
    {
        if lo < hi {
            Self::lemma_sum_range_append(nums, lo + 1, hi);
        } else {
            assert(Self::sum_range(nums, hi + 1, hi + 1) == 0);
        }
    }

    proof fn lemma_sum_range_split(nums: Seq<i32>, lo: int, mid: int, hi: int)
        requires
            0 <= lo <= mid <= hi <= nums.len(),
        ensures
            Self::sum_range(nums, lo, hi)
                == Self::sum_range(nums, lo, mid) + Self::sum_range(nums, mid, hi),
        decreases mid - lo,
    {
        if lo < mid {
            Self::lemma_sum_range_split(nums, lo + 1, mid, hi);
        }
    }

    pub fn pivot_index(nums: Vec<i32>) -> (result: i32)
        requires
            1 <= nums.len() <= 10_000,
            forall |i: int| 0 <= i < nums.len() ==> -1000 <= #[trigger] nums[i] <= 1000,
        ensures
            result == -1 || 0 <= result < nums.len(),
            result >= 0 ==> Self::sum_range(nums@, 0, result as int) == Self::sum_range(nums@, result as int + 1, nums.len() as int),
            result >= 0 ==> forall |j: int| 0 <= j < result as int ==>
                Self::sum_range(nums@, 0, j) != Self::sum_range(nums@, j + 1, nums.len() as int),
            result == -1 ==> forall |j: int| 0 <= j < nums.len() as int ==>
                Self::sum_range(nums@, 0, j) != Self::sum_range(nums@, j + 1, nums.len() as int),
    {
        let n = nums.len();
        let mut total: i32 = 0;
        let mut i: usize = 0;

        while i < n
            invariant
                0 <= i <= n,
                n == nums.len(),
                1 <= n <= 10_000,
                forall |k: int| 0 <= k < n ==> -1000 <= #[trigger] nums[k] <= 1000,
                -1000 * (i as int) <= total as int <= 1000 * (i as int),
                total as int == Self::sum_range(nums@, 0, i as int),
            decreases n - i,
        {
            proof {
                Self::lemma_sum_range_append(nums@, 0, i as int);
            }
            total = total + nums[i];
            i = i + 1;
        }

        let mut left_sum: i32 = 0;
        i = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == nums.len(),
                1 <= n <= 10_000,
                forall |k: int| 0 <= k < n ==> -1000 <= #[trigger] nums[k] <= 1000,
                -1000 * (n as int) <= total as int <= 1000 * (n as int),
                total as int == Self::sum_range(nums@, 0, n as int),
                -1000 * (i as int) <= left_sum as int <= 1000 * (i as int),
                left_sum as int == Self::sum_range(nums@, 0, i as int),
                forall |j: int| 0 <= j < i as int ==>
                    Self::sum_range(nums@, 0, j) != Self::sum_range(nums@, j + 1, n as int),
            decreases n - i,
        {
            proof {
                Self::lemma_sum_range_split(nums@, 0, i as int, n as int);
            }
            if left_sum == total - left_sum - nums[i] {
                return i as i32;
            }
            proof {
                Self::lemma_sum_range_append(nums@, 0, i as int);
            }
            left_sum = left_sum + nums[i];
            i = i + 1;
        }
        -1
    }
}

}
