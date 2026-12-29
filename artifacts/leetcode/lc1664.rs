use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn sum_even(s: Seq<i32>, start: int, end: int) -> int
    decreases end - start,
{
    if start >= end {
        0
    } else if start % 2 == 0 {
        s[start] as int + sum_even(s, start + 1, end)
    } else {
        sum_even(s, start + 1, end)
    }
}

pub open spec fn sum_odd(s: Seq<i32>, start: int, end: int) -> int
    decreases end - start,
{
    if start >= end {
        0
    } else if start % 2 == 1 {
        s[start] as int + sum_odd(s, start + 1, end)
    } else {
        sum_odd(s, start + 1, end)
    }
}

pub open spec fn even_sum_after_removal(s: Seq<i32>, i: int) -> int {
    sum_even(s, 0, i) + sum_odd(s, i + 1, s.len() as int)
}

pub open spec fn odd_sum_after_removal(s: Seq<i32>, i: int) -> int {
    sum_odd(s, 0, i) + sum_even(s, i + 1, s.len() as int)
}

pub open spec fn is_fair_after_removal(s: Seq<i32>, i: int) -> bool {
    even_sum_after_removal(s, i) == odd_sum_after_removal(s, i)
}

pub open spec fn count_fair(s: Seq<i32>, start: int, end: int) -> int
    decreases end - start,
{
    if start >= end {
        0
    } else if is_fair_after_removal(s, start) {
        1 + count_fair(s, start + 1, end)
    } else {
        count_fair(s, start + 1, end)
    }
}

proof fn lemma_sum_even_snoc(s: Seq<i32>, start: int, end: int)
    requires
        0 <= start <= end < s.len(),
    ensures
        sum_even(s, start, end + 1) == sum_even(s, start, end) + (if end % 2 == 0 { s[end] as int } else { 0 }),
    decreases end - start,
{
    if start < end {
        lemma_sum_even_snoc(s, start + 1, end);
    } else {
        assert(sum_even(s, end + 1, end + 1) == 0);
        assert(sum_even(s, end, end) == 0);
    }
}

proof fn lemma_sum_odd_snoc(s: Seq<i32>, start: int, end: int)
    requires
        0 <= start <= end < s.len(),
    ensures
        sum_odd(s, start, end + 1) == sum_odd(s, start, end) + (if end % 2 == 1 { s[end] as int } else { 0 }),
    decreases end - start,
{
    if start < end {
        lemma_sum_odd_snoc(s, start + 1, end);
    } else {
        assert(sum_odd(s, end + 1, end + 1) == 0);
        assert(sum_odd(s, end, end) == 0);
    }
}

proof fn lemma_sums_bounds(s: Seq<i32>, start: int, end: int)
    requires
        0 <= start <= end <= s.len(),
        forall |i: int| 0 <= i < s.len() ==> 1 <= #[trigger] s[i] <= 10_000,
    ensures
        0 <= sum_even(s, start, end) <= (end - start) * 10_000,
        0 <= sum_odd(s, start, end) <= (end - start) * 10_000,
    decreases end - start,
{
    if start < end {
        lemma_sums_bounds(s, start + 1, end);
    }
}

impl Solution {
    pub fn ways_to_make_fair(nums: Vec<i32>) -> (res: i32)
        requires
            1 <= nums.len() <= 100_000,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 10_000,
        ensures
            res == count_fair(nums@, 0, nums@.len() as int),
    {
        let n = nums.len();
        let mut right_even: i64 = 0;
        let mut right_odd: i64 = 0;
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == nums.len(),
                1 <= n <= 100_000,
                forall |k: int| 0 <= k < n ==> 1 <= #[trigger] nums[k] <= 10_000,
                right_even as int == sum_even(nums@, 0, i as int),
                right_odd as int == sum_odd(nums@, 0, i as int),
                0 <= right_even as int <= (i as int) * 10_000,
                0 <= right_odd as int <= (i as int) * 10_000,
            decreases n - i,
        {
            proof {
                lemma_sum_even_snoc(nums@, 0, i as int);
                lemma_sum_odd_snoc(nums@, 0, i as int);
            }
            if i % 2 == 0 {
                right_even = right_even + nums[i] as i64;
            } else {
                right_odd = right_odd + nums[i] as i64;
            }
            i = i + 1;
        }
        let mut left_even: i64 = 0;
        let mut left_odd: i64 = 0;
        let mut result: i32 = 0;
        i = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == nums.len(),
                1 <= n <= 100_000,
                forall |k: int| 0 <= k < n ==> 1 <= #[trigger] nums[k] <= 10_000,
                left_even as int == sum_even(nums@, 0, i as int),
                left_odd as int == sum_odd(nums@, 0, i as int),
                right_even as int == sum_even(nums@, i as int, n as int),
                right_odd as int == sum_odd(nums@, i as int, n as int),
                0 <= left_even as int <= (i as int) * 10_000,
                0 <= left_odd as int <= (i as int) * 10_000,
                0 <= right_even as int <= ((n - i) as int) * 10_000,
                0 <= right_odd as int <= ((n - i) as int) * 10_000,
                0 <= result <= i as i32,
                result as int + count_fair(nums@, i as int, n as int) == count_fair(nums@, 0, n as int),
            decreases n - i,
        {
            proof {
                lemma_sums_bounds(nums@, (i + 1) as int, n as int);
                lemma_sum_even_snoc(nums@, 0, i as int);
                lemma_sum_odd_snoc(nums@, 0, i as int);
            }
            if i % 2 == 0 {
                right_even = right_even - nums[i] as i64;
            } else {
                right_odd = right_odd - nums[i] as i64;
            }
            if left_even + right_odd == left_odd + right_even {
                result = result + 1;
            }
            if i % 2 == 0 {
                left_even = left_even + nums[i] as i64;
            } else {
                left_odd = left_odd + nums[i] as i64;
            }
            i = i + 1;
        }
        result
    }
}

}
