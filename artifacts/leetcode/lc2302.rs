use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

proof fn lemma_subarray_sum_push_right(nums: Seq<i32>, start: int, end: int)
    requires
        0 <= start <= end < nums.len(),
    ensures
        Solution::subarray_sum(nums, start, end + 1) == Solution::subarray_sum(nums, start, end) + nums[end] as int,
    decreases end - start,
{
    if start == end {
        assert(Solution::subarray_sum(nums, start + 1, end + 1) == 0);
    } else {
        lemma_subarray_sum_push_right(nums, start + 1, end);
    }
}

proof fn lemma_subarray_sum_bounds(nums: Seq<i32>, start: int, end: int)
    requires
        0 <= start <= end <= nums.len(),
        forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100_000,
    ensures
        end - start <= Solution::subarray_sum(nums, start, end) <= (end - start) * 100_000,
    decreases end - start,
{
    if start == end {
    } else {
        lemma_subarray_sum_bounds(nums, start + 1, end);
    }
}

proof fn lemma_score_mono_end(nums: Seq<i32>, start: int, end: int)
    requires
        0 <= start <= end < nums.len(),
        forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100_000,
    ensures
        Solution::score(nums, start, end) <= Solution::score(nums, start, end + 1),
{
    lemma_subarray_sum_push_right(nums, start, end);
    lemma_subarray_sum_bounds(nums, start, end);
    let s = Solution::subarray_sum(nums, start, end);
    let v = nums[end] as int;
    let len = end - start;
    assert(s * len <= (s + v) * (len + 1)) by (nonlinear_arith)
        requires
            0 <= s,
            1 <= v,
            0 <= len,
    ;
}

proof fn lemma_first_valid_start_skip(nums: Seq<i32>, k: int, s1: int, s2: int, end: int)
    requires
        0 <= s1 <= s2 <= end <= nums.len(),
        1 <= k,
        forall|s: int| s1 <= s < s2 ==> #[trigger] Solution::score(nums, s, end) >= k,
    ensures
        Solution::first_valid_start(nums, k, s1, end) == Solution::first_valid_start(nums, k, s2, end),
    decreases s2 - s1,
{
    if s1 == s2 {
    } else {
        assert(Solution::score(nums, s1, end) >= k);
        lemma_first_valid_start_skip(nums, k, s1 + 1, s2, end);
    }
}

impl Solution {
    pub open spec fn subarray_sum(nums: Seq<i32>, start: int, end: int) -> int
        recommends
            0 <= start <= end <= nums.len(),
        decreases end - start,
    {
        if start >= end {
            0
        } else {
            nums[start] as int + Self::subarray_sum(nums, start + 1, end)
        }
    }

    pub open spec fn score(nums: Seq<i32>, start: int, end: int) -> int
        recommends
            0 <= start <= end <= nums.len(),
    {
        Self::subarray_sum(nums, start, end) * (end - start)
    }

    pub open spec fn first_valid_start(nums: Seq<i32>, k: int, start: int, end: int) -> int
        recommends
            0 <= start <= end <= nums.len(),
            1 <= k,
        decreases end - start,
    {
        if start >= end || Self::score(nums, start, end) < k {
            start
        } else {
            Self::first_valid_start(nums, k, start + 1, end)
        }
    }

    pub open spec fn end_count(nums: Seq<i32>, k: int, end: int) -> int
        recommends
            0 <= end <= nums.len(),
            1 <= k,
    {
        end - Self::first_valid_start(nums, k, 0, end)
    }

    pub open spec fn count_subarrays_prefix(nums: Seq<i32>, k: int, n: int) -> int
        recommends
            0 <= n <= nums.len(),
            1 <= k,
        decreases n,
    {
        if n <= 0 {
            0
        } else {
            Self::count_subarrays_prefix(nums, k, n - 1) + Self::end_count(nums, k, n)
        }
    }

    pub fn count_subarrays(nums: Vec<i32>, k: i64) -> (result: i64)
        requires
            1 <= nums.len() <= 100_000,
            1 <= k <= 1_000_000_000_000_000,
            forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100_000,
        ensures
            result >= 0,
            result as int == Self::count_subarrays_prefix(nums@, k as int, nums.len() as int),
    {
        let n = nums.len();
        let mut left = 0usize;
        let mut sum = 0i64;
        let mut answer = 0i64;
        let mut right = 0usize;

        while right < n
            invariant
                n == nums.len(),
                1 <= n <= 100_000,
                1 <= k <= 1_000_000_000_000_000,
                forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100_000,
                0 <= left <= right <= n,
                sum as int == Self::subarray_sum(nums@, left as int, right as int),
                0 <= sum as int <= (right as int - left as int) * 100_000,
                forall|s: int| 0 <= s < left as int ==> #[trigger] Self::score(nums@, s, right as int) >= k as int,
                0 <= answer as int <= (right as int) * 100_000,
                answer as int == Self::count_subarrays_prefix(nums@, k as int, right as int),
            decreases n - right,
        {
            proof {
                lemma_subarray_sum_push_right(nums@, left as int, right as int);
                assert forall|s: int| 0 <= s < left as int implies #[trigger] Self::score(nums@, s, (right + 1) as int) >= k as int by {
                    lemma_score_mono_end(nums@, s, right as int);
                }
                lemma_first_valid_start_skip(nums@, k as int, 0, left as int, (right + 1) as int);
            }
            sum += nums[right] as i64;
            proof {
                assert(0 <= (sum as int) * (right as int - left as int + 1) <= 100_000int * 100_000int * 100_000int) by (nonlinear_arith)
                    requires
                        0 <= sum as int <= 100_000int * 100_000int,
                        0 <= right as int - left as int + 1 <= 100_000int,
                ;
            }

            while left <= right && sum * (right - left + 1) as i64 >= k
                invariant
                    n == nums.len(),
                    1 <= n <= 100_000,
                    1 <= k <= 1_000_000_000_000_000,
                    forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100_000,
                    0 <= right < n,
                    0 <= left <= right + 1,
                    sum as int == Self::subarray_sum(nums@, left as int, (right + 1) as int),
                    0 <= sum as int <= (right as int + 1 - left as int) * 100_000,
                    left <= right ==> 0 <= (sum as int) * (right as int - left as int + 1) <= 100_000int * 100_000int * 100_000int,
                    forall|s: int| 0 <= s < left as int ==> #[trigger] Self::score(nums@, s, (right + 1) as int) >= k as int,
                    Self::first_valid_start(nums@, k as int, 0, (right + 1) as int)
                        == Self::first_valid_start(nums@, k as int, left as int, (right + 1) as int),
                decreases right + 1 - left,
            {
                proof {
                    lemma_subarray_sum_bounds(nums@, left as int + 1, (right + 1) as int);
                }
                sum -= nums[left] as i64;
                left += 1;
                proof {
                    if left <= right {
                        assert(0 <= (sum as int) * (right as int - left as int + 1) <= 100_000int * 100_000int * 100_000int) by (nonlinear_arith)
                            requires
                                0 <= sum as int <= 100_000int * 100_000int,
                                0 <= right as int - left as int + 1 <= 100_000int,
                        ;
                    }
                }
            }

            proof {
                if left <= right {
                    assert(Self::score(nums@, left as int, (right + 1) as int) < k as int);
                }
                assert(Self::first_valid_start(nums@, k as int, left as int, (right + 1) as int) == left as int);
            }

            answer += (right + 1 - left) as i64;
            right += 1;
        }

        answer
    }
}

}
