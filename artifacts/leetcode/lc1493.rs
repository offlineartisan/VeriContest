use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

proof fn lemma_count_zeros_nonneg(s: Seq<i32>, l: int, r: int)
    requires
        0 <= l <= r <= s.len(),
    ensures
        0 <= Solution::count_zeros(s, l, r) <= r - l,
    decreases r - l,
{
    if l < r {
        lemma_count_zeros_nonneg(s, l + 1, r);
    }
}

proof fn lemma_count_zeros_append(s: Seq<i32>, l: int, r: int)
    requires
        0 <= l <= r < s.len(),
    ensures
        Solution::count_zeros(s, l, r + 1)
            == Solution::count_zeros(s, l, r) + if s[r] == 0 { 1int } else { 0int },
    decreases r - l,
{
    if l < r {
        lemma_count_zeros_append(s, l + 1, r);
    } else {
        assert(Solution::count_zeros(s, r + 1, r + 1) == 0);
    }
}

proof fn lemma_count_zeros_mono_left(s: Seq<i32>, l1: int, l2: int, r: int)
    requires
        0 <= l1 <= l2 <= r <= s.len(),
    ensures
        Solution::count_zeros(s, l1, r) >= Solution::count_zeros(s, l2, r),
    decreases l2 - l1,
{
    if l1 < l2 {
        lemma_count_zeros_mono_left(s, l1 + 1, l2, r);
    }
}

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

    pub fn longest_subarray(nums: Vec<i32>) -> (result: i32)
        requires
            1 <= nums.len() <= 100_000,
            forall|i: int| 0 <= i < nums.len() ==> nums[i] == 0 || nums[i] == 1,
        ensures
            0 <= result,
            (result as int) < (nums.len() as int),
            result == 0 || exists|l: int, r: int|
                0 <= l && l < r && r <= nums.len() as int
                    && r == l + result as int + 1
                    && #[trigger] Self::count_zeros(nums@, l, r) <= 1,
            forall|l: int, r: int|
                0 <= l && l < r && r <= nums.len() as int
                    && #[trigger] Self::count_zeros(nums@, l, r) <= 1 ==> r - l - 1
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
                0 <= left <= right <= n,
                zeros as int == Self::count_zeros(nums@, left as int, right as int),
                0 <= zeros <= 1,
                left == 0 || Self::count_zeros(nums@, (left - 1) as int, right as int) >= 2,
                0 <= result,
                right == 0 ==> result == 0,
                right > 0 ==> (result as int) < (right as int),
                result == 0 || exists|l: int, r: int|
                    0 <= l && l < r && r <= right as int
                        && r == l + result as int + 1
                        && #[trigger] Self::count_zeros(nums@, l, r) <= 1,
                forall|l: int, r: int|
                    0 <= l && l < r && r <= right as int
                        && #[trigger] Self::count_zeros(nums@, l, r) <= 1 ==> r - l - 1
                        <= result as int,
            decreases n - right,
        {
            proof {
                lemma_count_zeros_append(nums@, left as int, right as int);
                if left > 0 {
                    lemma_count_zeros_append(nums@, (left - 1) as int, right as int);
                }
            }
            if nums[right] == 0 {
                zeros = zeros + 1;
            }
            right = right + 1;

            while zeros > 1
                invariant
                    n == nums.len(),
                    1 <= n <= 100_000,
                    0 <= left <= right <= n,
                    zeros as int == Self::count_zeros(nums@, left as int, right as int),
                    0 <= zeros <= 2,
                    left == 0 || Self::count_zeros(nums@, (left - 1) as int, right as int) >= 2,
                decreases right - left,
            {
                proof {
                    lemma_count_zeros_nonneg(nums@, left as int, right as int);
                    assert(left < right);
                }
                if nums[left] == 0 {
                    zeros = zeros - 1;
                }
                left = left + 1;
            }

            let window = if right > left {
                (right - left) as i32 - 1
            } else {
                0
            };
            if window > result {
                result = window;
                proof {
                    if result > 0 {
                        assert(0 <= left as int && (left as int) < (right as int)
                            && (right as int) == (left as int) + (result as int) + 1
                            && Self::count_zeros(nums@, left as int, right as int) <= 1);
                    }
                }
            }
            proof {
                assert forall|l: int, r: int|
                    0 <= l && l < r && r <= right as int
                        && #[trigger] Self::count_zeros(nums@, l, r) <= 1
                implies r - l - 1 <= result as int by {
                    if r == right as int {
                        if l < left as int {
                            lemma_count_zeros_mono_left(nums@, l, (left - 1) as int, right as int);
                            assert(false);
                        }
                        assert(l >= left as int);
                        assert(right > left);
                    }
                }
            }
        }

        result
    }
}

}
