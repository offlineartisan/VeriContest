use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn odd_sum_before(nums: Seq<i64>, end_pos: int) -> int
        recommends
            0 <= end_pos <= nums.len(),
        decreases end_pos,
    {
        if end_pos <= 0 {
            0
        } else {
            Self::odd_sum_before(nums, end_pos - 1) + if end_pos % 2 == 1 {
                nums[end_pos - 1] as int
            } else {
                0
            }
        }
    }

    pub open spec fn even_sum_before(nums: Seq<i64>, end_pos: int) -> int
        recommends
            0 <= end_pos <= nums.len(),
        decreases end_pos,
    {
        if end_pos <= 0 {
            0
        } else {
            Self::even_sum_before(nums, end_pos - 1) + if end_pos % 2 == 0 {
                nums[end_pos - 1] as int
            } else {
                0
            }
        }
    }

    pub open spec fn odd_sum_after(nums: Seq<i64>, start_idx: int) -> int
        recommends
            0 <= start_idx <= nums.len(),
        decreases nums.len() as int - start_idx,
    {
        if start_idx >= nums.len() as int {
            0
        } else {
            let new_pos = start_idx;
            (if new_pos % 2 == 1 { nums[start_idx] as int } else { 0 })
                + Self::odd_sum_after(nums, start_idx + 1)
        }
    }

    pub open spec fn even_sum_after(nums: Seq<i64>, start_idx: int) -> int
        recommends
            0 <= start_idx <= nums.len(),
        decreases nums.len() as int - start_idx,
    {
        if start_idx >= nums.len() as int {
            0
        } else {
            let new_pos = start_idx;
            (if new_pos % 2 == 0 { nums[start_idx] as int } else { 0 })
                + Self::even_sum_after(nums, start_idx + 1)
        }
    }

    pub open spec fn odd_day_sum_after_removal(nums: Seq<i64>, remove_pos: int) -> int
        recommends
            1 <= remove_pos <= nums.len(),
    {
        let remove_idx = remove_pos - 1;
        Self::odd_sum_before(nums, remove_idx) + Self::odd_sum_after(nums, remove_pos)
    }

    pub open spec fn even_day_sum_after_removal(nums: Seq<i64>, remove_pos: int) -> int
        recommends
            1 <= remove_pos <= nums.len(),
    {
        let remove_idx = remove_pos - 1;
        Self::even_sum_before(nums, remove_idx) + Self::even_sum_after(nums, remove_pos)
    }

    pub open spec fn is_good_candy(nums: Seq<i64>, i: int) -> bool
        recommends
            1 <= i <= nums.len(),
    {
        Self::odd_day_sum_after_removal(nums, i) == Self::even_day_sum_after_removal(nums, i)
    }

    pub open spec fn count_good_candies_upto(nums: Seq<i64>, i_end: int) -> nat
        recommends
            0 <= i_end <= nums.len(),
        decreases i_end,
    {
        if i_end <= 0 {
            0
        } else {
            Self::count_good_candies_upto(nums, i_end - 1) + if Self::is_good_candy(nums, i_end) {
                1nat
            } else {
                0nat
            }
        }
    }

    pub open spec fn count_good_candies(nums: Seq<i64>) -> nat {
        Self::count_good_candies_upto(nums, nums.len() as int)
    }

    pub open spec fn sum_even_indices(nums: Seq<i64>, end: int) -> int
        recommends
            0 <= end <= nums.len(),
        decreases end,
    {
        if end <= 0 {
            0
        } else {
            let last = end - 1;
            Self::sum_even_indices(nums, last) + if last % 2 == 0 { nums[last] as int } else { 0 }
        }
    }

    pub open spec fn sum_odd_indices(nums: Seq<i64>, end: int) -> int
        recommends
            0 <= end <= nums.len(),
        decreases end,
    {
        if end <= 0 {
            0
        } else {
            let last = end - 1;
            Self::sum_odd_indices(nums, last) + if last % 2 == 1 { nums[last] as int } else { 0 }
        }
    }

    proof fn lemma_before_equiv(nums: Seq<i64>, end: int)
        requires
            0 <= end <= nums.len(),
        ensures
            Self::odd_sum_before(nums, end) == Self::sum_even_indices(nums, end),
            Self::even_sum_before(nums, end) == Self::sum_odd_indices(nums, end),
        decreases end,
    {
        if end > 0 {
            Self::lemma_before_equiv(nums, end - 1);
        }
    }

    proof fn lemma_after_equiv(nums: Seq<i64>, start: int)
        requires
            0 <= start <= nums.len(),
        ensures
            Self::odd_sum_after(nums, start)
                == Self::sum_odd_indices(nums, nums.len() as int) - Self::sum_odd_indices(nums, start),
            Self::even_sum_after(nums, start)
                == Self::sum_even_indices(nums, nums.len() as int) - Self::sum_even_indices(nums, start),
        decreases nums.len() - start,
    {
        if start < nums.len() {
            Self::lemma_after_equiv(nums, start + 1);
        }
    }

    proof fn lemma_after_nonneg(nums: Seq<i64>, start: int)
        requires
            0 <= start <= nums.len(),
            forall |k: int| 0 <= k < nums.len() ==> 1 <= #[trigger] nums[k] <= 10_000,
        ensures
            0 <= Self::odd_sum_after(nums, start) <= (nums.len() - start) * 10_000,
            0 <= Self::even_sum_after(nums, start) <= (nums.len() - start) * 10_000,
        decreases nums.len() - start,
    {
        if start < nums.len() {
            Self::lemma_after_nonneg(nums, start + 1);
        }
    }

    pub fn count_equal_sums(a: Vec<i64>) -> (result: i32)
        requires
            1 <= a.len() <= 200_000,
            forall |k: int| 0 <= k < a.len() ==> 1 <= #[trigger] a[k] <= 10_000,
        ensures
            result as int == Self::count_good_candies(a@),
    {
        let n = a.len();
        let mut total_even_idx = 0i64;
        let mut total_odd_idx = 0i64;
        let mut t = 0;
        while t < n
            invariant
                0 <= t <= n,
                n == a.len(),
                1 <= n <= 200_000,
                forall |k: int| 0 <= k < a.len() ==> 1 <= #[trigger] a[k] <= 10_000,
                0 <= total_even_idx <= (t as int) * 10_000,
                0 <= total_odd_idx <= (t as int) * 10_000,
                total_even_idx as int == Self::sum_even_indices(a@, t as int),
                total_odd_idx as int == Self::sum_odd_indices(a@, t as int),
            decreases n - t,
        {
            if t % 2 == 0 {
                total_even_idx = total_even_idx + a[t];
            } else {
                total_odd_idx = total_odd_idx + a[t];
            }
            t = t + 1;
        }
        let mut po = 0i64;
        let mut pe = 0i64;
        let mut count = 0i32;
        let mut i = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == a.len(),
                1 <= n <= 200_000,
                forall |k: int| 0 <= k < a.len() ==> 1 <= #[trigger] a[k] <= 10_000,
                0 <= total_even_idx <= (n as int) * 10_000,
                0 <= total_odd_idx <= (n as int) * 10_000,
                total_even_idx as int == Self::sum_even_indices(a@, n as int),
                total_odd_idx as int == Self::sum_odd_indices(a@, n as int),
                0 <= po <= (i as int) * 10_000,
                0 <= pe <= (i as int) * 10_000,
                po as int == Self::sum_even_indices(a@, i as int),
                pe as int == Self::sum_odd_indices(a@, i as int),
                0 <= count <= i,
                count as nat == Self::count_good_candies_upto(a@, i as int),
            decreases n - i,
        {
            proof {
                Self::lemma_before_equiv(a@, i as int);
                Self::lemma_after_equiv(a@, i as int + 1);
                Self::lemma_after_nonneg(a@, i as int + 1);
            }
            let odd_tail = total_odd_idx - pe - if i % 2 == 1 { a[i] } else { 0 };
            let even_tail = total_even_idx - po - if i % 2 == 0 { a[i] } else { 0 };
            let odd_sum = po + odd_tail;
            let even_sum = pe + even_tail;
            if odd_sum == even_sum {
                count = count + 1;
            }
            if i % 2 == 0 {
                po = po + a[i];
            } else {
                pe = pe + a[i];
            }
            i = i + 1;
        }
        count
    }
}

}
