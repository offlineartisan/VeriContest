use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub fn find_duplicate(nums: Vec<i32>) -> (res: i32) 
        requires
            1 <= nums.len() - 1 <= 100_000, 
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= nums.len() - 1, 
            exists |i: int, j: int| 0 <= i < j < nums.len() && nums[i] == nums[j],
            forall |i1: int, j1: int, i2: int, j2: int|
                0 <= i1 < j1 < nums.len() &&
                0 <= i2 < j2 < nums.len() &&
                nums[i1] == nums[j1] &&
                nums[i2] == nums[j2] ==> nums[i1] == nums[i2],
        ensures 
            1 <= res <= nums.len() - 1,
            exists |i: int, j: int| 0 <= i < j < nums.len() && 
                nums[i] == nums[j] && nums[i] == res,
    {
        let mut numTrack: [bool;100001] = [false;100001];

        let mut i = 0;
        while i < nums.len()
            invariant
                0 <= i <= nums.len(),
                1 <= nums.len() - 1 <= 100_000,
                forall |k: int| 0 <= k < nums.len() ==> 1 <= #[trigger] nums[k] <= nums.len() - 1,
                exists |a: int, b: int| 0 <= a < b < nums.len() && nums[a] == nums[b],
                forall |v: int| 0 <= v < 100001 ==> (numTrack[v] <==> exists |j: int| 0 <= j < i && nums[j] == v),
                forall |j1: int, j2: int| 0 <= j1 < j2 < i ==> nums[j1] != nums[j2],
            decreases nums.len() - i,
        {
            if numTrack[nums[i] as usize] {
                proof {
                    let v = nums[i as int] as int;
                    assert(numTrack[v]);
                    let j = choose |j: int| 0 <= j < i && nums[j] == v;
                    assert(0 <= j < i < nums.len() && nums[j] == nums[i as int]);
                }
                return nums[i];
            }
            else {
                numTrack[nums[i] as usize] = true;
            }
            i += 1;
        }
        proof {
            let (a, b) = choose |a: int, b: int| 0 <= a < b < nums.len() && nums[a] == nums[b];
            assert(nums[a] != nums[b]);
            assert(false);
        }
        return 0 
    }
}

}
