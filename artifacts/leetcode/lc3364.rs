use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

proof fn lemma_min_two_assoc(a: int, b: int, c: int)
    requires
        a == -1 || a > 0,
        b == -1 || b > 0,
        c == -1 || c > 0,
    ensures
        Solution::min_two(Solution::min_two(a, b), c) == Solution::min_two(a, Solution::min_two(b, c)),
{
}

proof fn lemma_min_for_len_prefix_valid(nums: Seq<i32>, len: int, count: int)
    requires
        1 <= len <= nums.len(),
        0 <= count <= nums.len() - len + 1,
    ensures
        Solution::min_for_len_prefix(nums, len, count) == -1 || Solution::min_for_len_prefix(nums, len, count) > 0,
    decreases count,
{
    if count > 0 {
        lemma_min_for_len_prefix_valid(nums, len, count - 1);
    }
}

impl Solution {
    pub open spec fn window_sum(nums: Seq<i32>, start: int, len: int) -> int
        recommends
            0 <= start,
            0 <= len,
            start + len <= nums.len(),
        decreases len
    {
        if len <= 0 {
            0
        } else {
            nums[start] as int + Self::window_sum(nums, start + 1, len - 1)
        }
    }

    pub open spec fn min_two(a: int, b: int) -> int {
        if a == -1 {
            b
        } else if b == -1 {
            a
        } else if a <= b {
            a
        } else {
            b
        }
    }

    pub open spec fn window_candidate(nums: Seq<i32>, start: int, len: int) -> int
        recommends
            0 <= start,
            0 <= len,
            start + len <= nums.len(),
    {
        let s = Self::window_sum(nums, start, len);
        if s > 0 { s } else { -1 }
    }

    pub open spec fn min_for_len_prefix(nums: Seq<i32>, len: int, count: int) -> int
        recommends
            1 <= len <= nums.len(),
            0 <= count <= nums.len() - len + 1,
        decreases count
    {
        if count <= 0 {
            -1
        } else {
            let prev = Self::min_for_len_prefix(nums, len, count - 1);
            let cand = Self::window_candidate(nums, count - 1, len);
            Self::min_two(prev, cand)
        }
    }

    pub open spec fn min_for_lengths_prefix(nums: Seq<i32>, l: int, upto: int) -> int
        recommends
            1 <= l <= nums.len(),
            l <= upto <= nums.len() + 1,
        decreases upto - l
    {
        if upto <= l {
            -1
        } else {
            let prev = Self::min_for_lengths_prefix(nums, l, upto - 1);
            let len = upto - 1;
            let all_starts = nums.len() - len + 1;
            let cur = Self::min_for_len_prefix(nums, len, all_starts);
            Self::min_two(prev, cur)
        }
    }

    pub fn minimum_sum_subarray(nums: Vec<i32>, l: i32, r: i32) -> (result: i32)
        requires
            1 <= nums.len() <= 100,
            1 <= l <= r <= nums.len(),
            forall |i: int| 0 <= i < nums.len() ==> -1000 <= #[trigger] nums[i] <= 1000,
        ensures
            result as int == Self::min_for_lengths_prefix(nums@, l as int, r as int + 1),
    {
        let n = nums.len();
        let mut best: i64 = -1;
        let mut len: usize = l as usize;
        while len <= r as usize
            invariant
                n == nums.len(),
                1 <= n <= 100,
                1 <= l <= r <= n,
                forall |i: int| 0 <= i < n ==> -1000 <= #[trigger] nums@[i] <= 1000,
                l as usize <= len <= r as usize + 1,
                best == -1 || (1 <= best <= 100_000),
                best as int == Self::min_for_lengths_prefix(nums@, l as int, len as int),
            decreases r as usize + 1 - len,
        {
            let ghost best_before_len: i64 = best;
            let mut start: usize = 0;
            while start + len <= n
                invariant
                    n == nums.len(),
                    1 <= n <= 100,
                    1 <= l <= r <= n,
                    forall |i: int| 0 <= i < n ==> -1000 <= #[trigger] nums@[i] <= 1000,
                    l as usize <= len <= r as usize,
                    0 <= start <= n - len + 1,
                    best_before_len == -1 || (1 <= best_before_len <= 100_000),
                    best_before_len as int == Self::min_for_lengths_prefix(nums@, l as int, len as int),
                    best == -1 || (1 <= best <= 100_000),
                    best as int == Self::min_two(best_before_len as int, Self::min_for_len_prefix(nums@, len as int, start as int)),
                decreases n - len + 1 - start,
            {
                let mut sum: i64 = 0;
                let mut t: usize = 0;
                while t < len
                    invariant
                        n == nums.len(),
                        1 <= n <= 100,
                        forall |i: int| 0 <= i < n ==> -1000 <= #[trigger] nums@[i] <= 1000,
                        1 <= len <= n,
                        start + len <= n,
                        0 <= t <= len,
                        -1000 * (t as int) <= sum as int <= 1000 * (t as int),
                        sum as int + Self::window_sum(nums@, (start + t) as int, (len - t) as int) == Self::window_sum(nums@, start as int, len as int),
                    decreases len - t,
                {
                    sum = sum + nums[start + t] as i64;
                    t += 1;
                }
                proof {
                    lemma_min_for_len_prefix_valid(nums@, len as int, start as int);
                    let cand = Self::window_candidate(nums@, start as int, len as int);
                    lemma_min_two_assoc(best_before_len as int, Self::min_for_len_prefix(nums@, len as int, start as int), cand);
                }
                if sum > 0 && (best == -1 || sum < best) {
                    best = sum;
                }
                start += 1;
            }
            len += 1;
        }
        best as i32
    }
}

}
