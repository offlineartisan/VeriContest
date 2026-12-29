use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn contains_in_range(nums: Seq<i32>, start: int, end: int, value: int) -> bool {
        exists |k: int| start <= k < end && #[trigger] nums[k] as int == value
    }

    pub open spec fn distinct_count(nums: Seq<i32>, start: int, end: int, value: int) -> int
        decreases value,
    {
        if value <= 0 {
            0
        } else {
            Self::distinct_count(nums, start, end, value - 1)
                + if Self::contains_in_range(nums, start, end, value) { 1int } else { 0int }
        }
    }

    pub open spec fn subarray_score(nums: Seq<i32>, start: int, end: int) -> int {
        let d = Self::distinct_count(nums, start, end, 100);
        d * d
    }

    pub open spec fn sum_end_until(nums: Seq<i32>, start: int, end: int) -> int
        decreases end - start,
    {
        if end <= start {
            0
        } else {
            Self::sum_end_until(nums, start, end - 1) + Self::subarray_score(nums, start, end)
        }
    }

    pub open spec fn sum_starts_prefix(nums: Seq<i32>, upto: int) -> int
        decreases upto,
    {
        if upto <= 0 {
            0
        } else {
            Self::sum_starts_prefix(nums, upto - 1) + Self::sum_end_until(nums, upto - 1, nums.len() as int)
        }
    }

    fn contains_range(nums: &Vec<i32>, start: usize, end: usize, value: i32) -> (found: bool)
        requires
            start <= end <= nums.len(),
        ensures
            found == Self::contains_in_range(nums@, start as int, end as int, value as int),
    {
        let mut k: usize = start;
        let mut found = false;
        while k < end
            invariant
                start <= k <= end <= nums.len(),
                found == Self::contains_in_range(nums@, start as int, k as int, value as int),
            decreases end - k,
        {
            if nums[k] == value {
                found = true;
            }
            k = k + 1;
        }
        found
    }

    fn distinct_count_range(nums: &Vec<i32>, start: usize, end: usize) -> (count: i32)
        requires
            start < end <= nums.len(),
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100,
        ensures
            count as int == Self::distinct_count(nums@, start as int, end as int, 100),
            0 <= count <= 100,
    {
        let mut value: i32 = 1;
        let mut count: i32 = 0;
        while value <= 100
            invariant
                start < end <= nums.len(),
                1 <= value <= 101,
                0 <= count <= value - 1,
                count as int == Self::distinct_count(nums@, start as int, end as int, value as int - 1),
            decreases 101 - value,
        {
            if Self::contains_range(nums, start, end, value) {
                count = count + 1;
            }
            value = value + 1;
        }
        count
    }

    pub fn sum_counts(nums: Vec<i32>) -> (result: i32)
        requires
            1 <= nums.len() <= 100,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100,
        ensures
            result as int == Self::sum_starts_prefix(nums@, nums.len() as int),
    {
        let n: usize = nums.len();
        let mut i: usize = 0;
        let mut total: i32 = 0;
        while i < n
            invariant
                n == nums.len(),
                1 <= n <= 100,
                forall |k: int| 0 <= k < n ==> 1 <= #[trigger] nums[k] <= 100,
                0 <= i <= n,
                total as int == Self::sum_starts_prefix(nums@, i as int),
                0 <= total as int <= (i as int) * (n as int) * 10_000,
            decreases n - i,
        {
            let mut end: usize = i + 1;
            let mut row_sum: i32 = 0;
            while end <= n
                invariant
                    n == nums.len(),
                    1 <= n <= 100,
                    forall |k: int| 0 <= k < n ==> 1 <= #[trigger] nums[k] <= 100,
                    0 <= i < n,
                    i + 1 <= end <= n + 1,
                    row_sum as int == Self::sum_end_until(nums@, i as int, end as int - 1),
                    0 <= row_sum as int <= ((end - i - 1) as int) * 10_000,
                decreases n + 1 - end,
            {
                let d = Self::distinct_count_range(&nums, i, end);
                proof {
                    assert(0 <= d * d <= 10_000) by (nonlinear_arith)
                        requires 0 <= d <= 100;
                    assert(((end - i - 1) as int) * 10_000 + 10_000 == ((end - i) as int) * 10_000) by (nonlinear_arith);
                }
                row_sum = row_sum + d * d;
                end = end + 1;
            }
            proof {
                assert(((n - i) as int) * 10_000 <= (n as int) * 10_000) by (nonlinear_arith)
                    requires 0 <= i < n, 1 <= n <= 100;
                assert((i as int) * (n as int) * 10_000 + (n as int) * 10_000 == ((i + 1) as int) * (n as int) * 10_000
                    && ((i + 1) as int) * (n as int) * 10_000 <= 100_000_000) by (nonlinear_arith)
                    requires 0 <= i < n, 1 <= n <= 100;
            }
            total = total + row_sum;
            i = i + 1;
        }
        total
    }
}

}
