use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub fn is_array_special(nums: Vec<i32>) -> (result: bool)
        requires
            1 <= nums.len() <= 100,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100,
        ensures
            result == (forall |i: int| 0 <= i && i + 1 < nums.len() ==> (#[trigger] nums[i]) % 2 != nums[i + 1] % 2),
    {
        let n = nums.len();
        let mut i: usize = 1;
        while i < n
            invariant
                n == nums.len(),
                1 <= i <= n,
                forall |k: int| 0 <= k < nums.len() ==> 1 <= #[trigger] nums[k] <= 100,
                forall |j: int| 0 <= j && j + 1 < i ==> (#[trigger] nums[j]) % 2 != nums[j + 1] % 2,
            decreases n - i,
        {
            if nums[i - 1] % 2 == nums[i] % 2 {
                assert(0 <= (i - 1) as int && (i - 1) as int + 1 < nums.len());
                assert(nums[(i - 1) as int] % 2 == nums[(i - 1) as int + 1] % 2);
                return false;
            }
            assert(nums[(i - 1) as int] >= 1 && nums[i as int] >= 1);
            assert(nums[(i - 1) as int] % 2 != nums[i as int] % 2);
            i = i + 1;
        }
        true
    }
}

}
