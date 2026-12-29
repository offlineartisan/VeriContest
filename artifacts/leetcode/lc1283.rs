use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn ceil_div(x: int, d: int) -> int {
        (x + d - 1) / d
    }

    pub open spec fn sum_prefix(nums: Seq<i32>, d: int, n: int) -> int
        decreases n
    {
        if n <= 0 {
            0
        } else {
            Self::sum_prefix(nums, d, n - 1) + Self::ceil_div(nums[n - 1] as int, d)
        }
    }

    pub open spec fn sum_by_divisor(nums: Seq<i32>, d: int) -> int {
        Self::sum_prefix(nums, d, nums.len() as int)
    }

    proof fn lemma_sum_at_max(nums: Seq<i32>, n: int)
        requires
            0 <= n <= nums.len(),
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1_000_000,
        ensures
            Self::sum_prefix(nums, 1_000_000, n) == n,
        decreases n,
    {
        if n > 0 {
            Self::lemma_sum_at_max(nums, n - 1);
            assert(1 <= nums[n - 1] <= 1_000_000);
            assert(Self::ceil_div(nums[n - 1] as int, 1_000_000) == 1);
        }
    }

    proof fn lemma_ceil_div_antitone(x: int, d1: int, d2: int)
        requires
            x >= 1,
            1 <= d1 <= d2,
        ensures
            Self::ceil_div(x, d1) >= Self::ceil_div(x, d2),
    {
        let q1 = (x + d1 - 1) / d1;
        let q2 = (x + d2 - 1) / d2;
        assert(q1 * d1 >= x) by (nonlinear_arith)
            requires x >= 1, d1 >= 1, q1 == (x + d1 - 1) / d1;
        assert(q1 * d2 >= q1 * d1) by (nonlinear_arith)
            requires q1 >= 0, 1 <= d1 <= d2;
        assert(q2 * d2 <= x + d2 - 1) by (nonlinear_arith)
            requires x >= 1, d2 >= 1, q2 == (x + d2 - 1) / d2;
        assert(q2 <= q1) by (nonlinear_arith)
            requires q2 * d2 <= x + d2 - 1, x <= q1 * d2, d2 >= 1;
    }

    proof fn lemma_sum_antitone(nums: Seq<i32>, d1: int, d2: int, n: int)
        requires
            0 <= n <= nums.len(),
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1_000_000,
            1 <= d1 <= d2,
        ensures
            Self::sum_prefix(nums, d1, n) >= Self::sum_prefix(nums, d2, n),
        decreases n,
    {
        if n > 0 {
            Self::lemma_sum_antitone(nums, d1, d2, n - 1);
            assert(1 <= nums[n - 1] <= 1_000_000);
            Self::lemma_ceil_div_antitone(nums[n - 1] as int, d1, d2);
        }
    }

    fn sum_with_divisor(nums: &Vec<i32>, divisor: i32) -> (sum: i64)
        requires
            1 <= nums.len() <= 50_000,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1_000_000,
            1 <= divisor <= 1_000_000,
        ensures
            sum as int == Self::sum_by_divisor(nums@, divisor as int),
            0 <= sum <= 50_000 * 1_000_000,
    {
        let mut sum: i64 = 0;
        let mut i: usize = 0;
        while i < nums.len()
            invariant
                0 <= i <= nums.len(),
                1 <= nums.len() <= 50_000,
                forall |k: int| 0 <= k < nums.len() ==> 1 <= #[trigger] nums[k] <= 1_000_000,
                1 <= divisor <= 1_000_000,
                sum as int == Self::sum_prefix(nums@, divisor as int, i as int),
                0 <= sum as int <= (i as int) * 1_000_000,
            decreases nums.len() - i,
        {
            let n = nums[i];
            let term: i64 = (n as i64 + divisor as i64 - 1) / divisor as i64;
            proof {
                assert(0 <= term as int <= 1_000_000) by (nonlinear_arith)
                    requires 1 <= n <= 1_000_000, 1 <= divisor <= 1_000_000,
                        term as int == (n as int + divisor as int - 1) / divisor as int;
            }
            sum += term;
            i += 1;
        }
        sum
    }

    pub fn smallest_divisor(nums: Vec<i32>, threshold: i32) -> (res: i32)
        requires
            1 <= nums.len() <= 50_000,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1_000_000,
            nums.len() <= threshold <= 1_000_000,
        ensures
            1 <= res <= 1_000_000,
            Self::sum_by_divisor(nums@, res as int) <= threshold as int,
            forall |d: int| 1 <= d < res ==> #[trigger] Self::sum_by_divisor(nums@, d) > threshold as int,
    {
        let mut left: i32 = 1;
        let mut right: i32 = 1_000_000;

        proof {
            Self::lemma_sum_at_max(nums@, nums@.len() as int);
        }

        while left < right
            invariant
                1 <= left <= right <= 1_000_000,
                1 <= nums.len() <= 50_000,
                forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1_000_000,
                nums.len() <= threshold <= 1_000_000,
                Self::sum_by_divisor(nums@, right as int) <= threshold as int,
                forall |d: int| 1 <= d < left ==> #[trigger] Self::sum_by_divisor(nums@, d) > threshold as int,
            decreases right - left,
        {
            let mid = left + (right - left) / 2;
            let sum = Self::sum_with_divisor(&nums, mid);
            if sum <= threshold as i64 {
                right = mid;
            } else {
                proof {
                    assert forall |d: int| 1 <= d < mid + 1 implies #[trigger] Self::sum_by_divisor(nums@, d) > threshold as int by {
                        Self::lemma_sum_antitone(nums@, d, mid as int, nums@.len() as int);
                    };
                }
                left = mid + 1;
            }
        }

        left
    }
}

}
