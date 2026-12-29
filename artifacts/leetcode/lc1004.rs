use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn count_zeros(s: Seq<i32>, l: int, r: int) -> int
        recommends
            0 <= l <= r <= s.len(),
        decreases r - l,
    {
        if l >= r {
            0
        } else {
            (if s[l] == 0 { 1int } else { 0int }) + Self::count_zeros(s, l + 1, r)
        }
    }

    proof fn lemma_count_zeros_append(s: Seq<i32>, l: int, r: int)
        requires
            0 <= l <= r < s.len(),
        ensures
            Self::count_zeros(s, l, r + 1) == Self::count_zeros(s, l, r) + (if s[r] == 0 { 1int } else { 0int }),
        decreases r - l,
    {
        if l < r {
            Self::lemma_count_zeros_append(s, l + 1, r);
        } else {
            assert(Self::count_zeros(s, r + 1, r + 1) == 0);
        }
    }

    proof fn lemma_count_zeros_bounds(s: Seq<i32>, l: int, r: int)
        requires
            0 <= l <= r <= s.len(),
        ensures
            0 <= Self::count_zeros(s, l, r) <= r - l,
        decreases r - l,
    {
        if l < r {
            Self::lemma_count_zeros_bounds(s, l + 1, r);
        }
    }

    proof fn lemma_count_zeros_mono_left(s: Seq<i32>, l1: int, l2: int, r: int)
        requires
            0 <= l1 <= l2 <= r <= s.len(),
        ensures
            Self::count_zeros(s, l2, r) <= Self::count_zeros(s, l1, r),
        decreases l2 - l1,
    {
        if l1 < l2 {
            Self::lemma_count_zeros_mono_left(s, l1 + 1, l2, r);
        }
    }

    pub fn longest_ones(nums: Vec<i32>, k: i32) -> (result: i32)
        requires
            1 <= nums.len() <= 100_000,
            forall|i: int| 0 <= i < nums.len() ==> nums[i] == 0 || nums[i] == 1,
            0 <= k <= nums.len(),
        ensures
            0 <= result <= nums.len(),
            result == 0 || exists|l: int, r: int|
                0 <= l && r == l + result as int && r <= nums.len() as int
                    && #[trigger] Self::count_zeros(nums@, l, r) <= k as int,
            forall|l: int, r: int|
                0 <= l && l <= r && r <= nums.len() as int
                    && #[trigger] Self::count_zeros(nums@, l, r) <= k as int ==> r - l
                    <= result as int,
    {
        let n = nums.len();
        let mut left: usize = 0;
        let mut zeros: i32 = 0;
        let mut result: i32 = 0;
        let mut right: usize = 0;

        while right < n
            invariant
                n == nums.len(),
                1 <= n <= 100_000,
                0 <= k <= n,
                0 <= left <= right <= n,
                0 <= zeros <= right - left,
                zeros <= k,
                zeros as int == Self::count_zeros(nums@, left as int, right as int),
                left == 0 || Self::count_zeros(nums@, left - 1, right as int) > k as int,
                0 <= result <= right,
                result == 0 || exists|l: int, r: int|
                    0 <= l && r == l + result as int && r <= right as int
                        && #[trigger] Self::count_zeros(nums@, l, r) <= k as int,
                forall|l: int, r: int|
                    0 <= l && l <= r && r <= right as int
                        && #[trigger] Self::count_zeros(nums@, l, r) <= k as int ==> r - l
                        <= result as int,
            decreases n - right,
        {
            proof {
                Self::lemma_count_zeros_append(nums@, left as int, right as int);
                if left > 0 {
                    Self::lemma_count_zeros_append(nums@, left - 1, right as int);
                }
            }
            if nums[right] == 0 {
                zeros = zeros + 1;
            }
            right = right + 1;

            while zeros > k
                invariant
                    n == nums.len(),
                    1 <= n <= 100_000,
                    0 <= k <= n,
                    0 <= left <= right <= n,
                    0 <= zeros <= right - left,
                    zeros as int == Self::count_zeros(nums@, left as int, right as int),
                    left == 0 || Self::count_zeros(nums@, left - 1, right as int) > k as int,
                decreases right - left,
            {
                proof {
                    Self::lemma_count_zeros_bounds(nums@, left as int, right as int);
                    assert(left < right);
                    Self::lemma_count_zeros_bounds(nums@, left + 1, right as int);
                }
                if nums[left] == 0 {
                    zeros = zeros - 1;
                }
                left = left + 1;
            }

            let window = (right - left) as i32;
            if window > result {
                result = window;
            }

            proof {
                if window == result && result > 0 {
                    assert(0 <= left as int && right as int == left as int + result as int && right as int <= right as int && Self::count_zeros(nums@, left as int, right as int) <= k as int);
                }
                assert forall|l: int, r: int|
                    0 <= l && l <= r && r <= right as int
                        && #[trigger] Self::count_zeros(nums@, l, r) <= k as int implies r - l
                        <= result as int by {
                    if r == right as int {
                        if l < left as int {
                            Self::lemma_count_zeros_mono_left(nums@, l, left - 1, right as int);
                            assert(false);
                        }
                    }
                }
            }
        }

        result
    }
}

}
