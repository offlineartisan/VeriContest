use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn good_segment(nums: Seq<i64>, l: int, r: int) -> bool {
        &&& 0 <= l < r <= nums.len()
        &&& forall|t: int| l + 2 <= t < r ==> #[trigger] nums[t] == nums[t - 1] + nums[t - 2]
    }

    pub fn longest_fibonacci_segment(nums: Vec<i64>) -> (result: usize)
        requires
            1 <= nums.len() <= 100_000,
            forall|i: int| 0 <= i < nums.len() ==> 0 <= #[trigger] nums[i] <= 1_000_000_000,
        ensures
            1 <= result <= nums.len(),
            exists|l: int, r: int|
                #[trigger] Self::good_segment(nums@, l, r) && result as int == r - l,
            forall|l: int, r: int|
                #[trigger] Self::good_segment(nums@, l, r) ==> r - l <= result as int,
    {
        let n = nums.len();
        if n <= 2 {
            proof {
                assert(Self::good_segment(nums@, 0, n as int));
            }
            return n;
        }

        let mut best = 2usize;
        let mut cur = 2usize;
        let mut i = 2usize;
        let ghost mut best_l: int = 0;
        let ghost mut best_r: int = 2;
        while i < n
            invariant
                n == nums.len(),
                2 < n <= 100_000,
                forall|k: int| 0 <= k < nums.len() ==> 0 <= #[trigger] nums[k] <= 1_000_000_000,
                2 <= i <= n,
                2 <= cur <= i,
                2 <= best <= i,
                cur <= best,
                Self::good_segment(nums@, (i - cur) as int, i as int),
                i - cur > 0 ==> nums[(i - cur + 1) as int] != nums[(i - cur) as int] + nums[(i - cur - 1) as int],
                Self::good_segment(nums@, best_l, best_r),
                best as int == best_r - best_l,
                forall|l: int, r: int|
                    0 <= l < r <= i && #[trigger] Self::good_segment(nums@, l, r) ==> r - l <= best as int,
            decreases n - i,
        {
            if nums[i] == nums[i - 1] + nums[i - 2] {
                cur = cur + 1;
            } else {
                cur = 2;
            }
            if cur > best {
                best = cur;
                proof {
                    best_l = (i + 1 - cur) as int;
                    best_r = (i + 1) as int;
                }
            }
            proof {
                let next_i = (i + 1) as int;
                let start = next_i - cur as int;
                assert(Self::good_segment(nums@, start, next_i));
                assert forall|l: int, r: int|
                    0 <= l < r <= next_i && #[trigger] Self::good_segment(nums@, l, r)
                    implies r - l <= best as int by {
                    if r == next_i && l < start {
                        let t = start + 1;
                        assert(l + 2 <= t < r);
                        assert(nums[t] == nums[t - 1] + nums[t - 2]);
                    }
                }
            }
            i = i + 1;
        }
        best
    }
}

}
