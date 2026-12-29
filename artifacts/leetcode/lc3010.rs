use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;



pub open spec fn split_cost(nums: Seq<i32>, i: int, j: int) -> int {
    nums[0] as int + nums[i] as int + nums[j] as int
}


pub open spec fn spec_minimum_cost(nums: Seq<i32>) -> int {
    
    
    
    
    nums[0] as int + spec_two_smallest_sum(nums, nums.len() as int)
}



pub open spec fn spec_min1(nums: Seq<i32>, k: int) -> int
    decreases k,
{
    if k <= 1 {
        51  
    } else if (nums[k - 1] as int) < spec_min1(nums, k - 1) {
        nums[k - 1] as int
    } else {
        spec_min1(nums, k - 1)
    }
}

pub open spec fn spec_min2(nums: Seq<i32>, k: int) -> int
    decreases k,
{
    if k <= 1 {
        51
    } else if (nums[k - 1] as int) < spec_min1(nums, k - 1) {
        
        spec_min1(nums, k - 1)
    } else if (nums[k - 1] as int) < spec_min2(nums, k - 1) {
        nums[k - 1] as int
    } else {
        spec_min2(nums, k - 1)
    }
}

pub open spec fn spec_two_smallest_sum(nums: Seq<i32>, k: int) -> int {
    spec_min1(nums, k) + spec_min2(nums, k)
}

impl Solution {
    pub fn minimum_cost(nums: Vec<i32>) -> (result: i32)
        requires
            3 <= nums.len() <= 50,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 50,
        ensures
            
            result as int == spec_minimum_cost(nums@),
            
            exists |i: int, j: int|
                1 <= i < j < nums.len()
                && result as int == split_cost(nums@, i, j),
            
            forall |i: int, j: int|
                1 <= i < j < nums.len()
                ==> result as int <= split_cost(nums@, i, j),
    {
        let n = nums.len();
        let mut min1: i32 = 51;
        let mut min2: i32 = 51;
        let mut i: usize = 1;
        let ghost mut idx1: int = 1;
        let ghost mut idx2: int = 2;
        while i < n
            invariant
                1 <= i <= n,
                n == nums.len(),
                3 <= n <= 50,
                forall |k: int| 0 <= k < nums.len() ==> 1 <= #[trigger] nums[k] <= 50,
                min1 as int == spec_min1(nums@, i as int),
                min2 as int == spec_min2(nums@, i as int),
                1 <= min1 <= 51,
                1 <= min2 <= 51,
                min1 <= min2,
                i >= 2 ==> 1 <= idx1 < i as int && nums@[idx1] == min1
                    && forall |k: int| 1 <= k < i as int ==> min1 <= nums@[k],
                i >= 3 ==> 1 <= idx2 < i as int && idx2 != idx1 && nums@[idx2] == min2
                    && forall |k: int| 1 <= k < i as int && k != idx1 ==> min2 <= nums@[k],
            decreases n - i,
        {
            if nums[i] < min1 {
                proof {
                    idx2 = idx1;
                    idx1 = i as int;
                }
                min2 = min1;
                min1 = nums[i];
            } else if nums[i] < min2 {
                proof {
                    idx2 = i as int;
                }
                min2 = nums[i];
            }
            i = i + 1;
        }
        proof {
            if idx1 < idx2 {
                assert(1 <= idx1 < idx2 < nums.len() && (nums[0] + min1 + min2) as int == split_cost(nums@, idx1, idx2));
            } else {
                assert(1 <= idx2 < idx1 < nums.len() && (nums[0] + min1 + min2) as int == split_cost(nums@, idx2, idx1));
            }
            assert forall |a: int, b: int| 1 <= a < b < nums.len()
                implies (nums[0] + min1 + min2) as int <= split_cost(nums@, a, b)
            by {
                assert(min1 <= nums@[a] && min1 <= nums@[b]);
                if a != idx1 {
                    assert(min2 <= nums@[a]);
                } else {
                    assert(b != idx1);
                    assert(min2 <= nums@[b]);
                }
            };
        }
        nums[0] + min1 + min2
    }
}

}
