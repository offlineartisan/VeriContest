use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub fn is_possible_to_split(nums: Vec<i32>) -> (res: bool)
        requires
            1 <= nums.len() <= 100,
            nums.len() % 2 == 0,
            forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100,
        ensures
            res == (forall|i: int, j: int, k: int|
                0 <= i < j < k < nums.len() ==>
                !(nums[i] == nums[j] && nums[j] == nums[k])),
    {
        for i in 0..nums.len()
            invariant
                1 <= nums.len() <= 100,
                forall|a: int, b: int, c: int|
                    0 <= a < i && a < b < c < nums.len() ==>
                    !(nums[a] == nums[b] && nums[b] == nums[c]),
        {
            for j in i + 1..nums.len()
                invariant
                    1 <= nums.len() <= 100,
                    0 <= i < nums.len(),
                    forall|a: int, b: int, c: int|
                        0 <= a < i && a < b < c < nums.len() ==>
                        !(nums[a] == nums[b] && nums[b] == nums[c]),
                    forall|b: int, c: int|
                        i < b < j && b < c < nums.len() ==>
                        !(nums[i as int] == nums[b] && nums[b] == nums[c]),
            {
                for k in j + 1..nums.len()
                    invariant
                        1 <= nums.len() <= 100,
                        0 <= i < j < nums.len(),
                        forall|a: int, b: int, c: int|
                            0 <= a < i && a < b < c < nums.len() ==>
                            !(nums[a] == nums[b] && nums[b] == nums[c]),
                        forall|b: int, c: int|
                            i < b < j && b < c < nums.len() ==>
                            !(nums[i as int] == nums[b] && nums[b] == nums[c]),
                        forall|c: int|
                            j < c < k ==>
                            !(nums[i as int] == nums[j as int] && nums[j as int] == nums[c]),
                {
                    if nums[i] == nums[j] && nums[j] == nums[k] {
                        proof {
                            assert(0 <= i < j < k < nums.len());
                        }
                        return false;
                    }
                }
            }
        }
        true
    }
}

}
