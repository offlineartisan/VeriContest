use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn spec_sum(s: Seq<i32>, end: int) -> int
        decreases end,
    {
        if end <= 0 {
            0
        } else {
            Self::spec_sum(s, end - 1) + s[end - 1] as int
        }
    }

    pub fn running_sum(nums: Vec<i32>) -> (result: Vec<i32>)
        requires
            1 <= nums.len() <= 1000,
            forall |i: int| 0 <= i < nums.len() ==> -1_000_000 <= #[trigger] nums[i] <= 1_000_000,
        ensures
            result.len() == nums.len(),
            forall |i: int| 0 <= i < result.len() as int ==> result[i] == Self::spec_sum(nums@, i + 1),
    {
        let ghost orig = nums@;
        let mut result = nums;
        let n = result.len();
        let mut i: usize = 1;
        proof {
            assert(Self::spec_sum(orig, 0) == 0);
            assert(Self::spec_sum(orig, 1) == orig[0] as int);
        }
        while i < n
            invariant
                1 <= i <= n,
                n == orig.len(),
                result.len() == n,
                1 <= n <= 1000,
                forall |k: int| 0 <= k < n ==> -1_000_000 <= #[trigger] orig[k] <= 1_000_000,
                forall |k: int| 0 <= k < i as int ==> result[k] == Self::spec_sum(orig, k + 1),
                forall |k: int| i as int <= k < n as int ==> result[k] == #[trigger] orig[k],
                -1_000_000 * (i as int) <= result[i - 1] as int <= 1_000_000 * (i as int),
            decreases n - i,
        {
            proof {
                assert(-1_000_000 <= orig[i as int] <= 1_000_000);
                assert(result[i as int] == orig[i as int]);
                assert(Self::spec_sum(orig, i as int + 1) == Self::spec_sum(orig, i as int) + orig[i as int] as int);
            }
            result.set(i, result[i] + result[i - 1]);
            i = i + 1;
        }
        result
    }
}

}
