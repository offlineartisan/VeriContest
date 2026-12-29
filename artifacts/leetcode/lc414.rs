use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub fn third_max(nums: Vec<i32>) -> (res: i32) 
        requires
            1 <= nums.len() <= 10_000, 
            forall|i: int| 0 <= i < nums.len() ==> i32::MIN <= #[trigger] nums[i] <= i32::MAX,
        ensures 
            exists|i: int| 0 <= i < nums.len() && res == #[trigger] nums[i],
            (exists|a: int, b: int, c: int| 
                0 <= a < nums.len() && 0 <= b < nums.len() && 0 <= c < nums.len() &&
                #[trigger] nums[a] != #[trigger] nums[b] && #[trigger] nums[c] != nums[a] && nums[b] != nums[c]) ==>
            (
                exists|k: int| 0 <= k < nums.len() && res == #[trigger] nums[k] &&
                (exists|a: int, b: int| 0 <= a < nums.len() && 0 <= b < nums.len() &&
                    #[trigger] nums[a] > res && #[trigger] nums[b] > res && nums[a] != nums[b]) &&
                (forall|i: int| 0 <= i < nums.len() && #[trigger] nums[i] > res ==> 
                    (forall|j: int| 0 <= j < nums.len() && #[trigger] nums[j] > res && nums[i] != nums[j] ==>
                        (forall|k: int| 0 <= k < nums.len() && #[trigger] nums[k] > res ==>
                            nums[k] == nums[i] || nums[k] == nums[j])))
            ),
            (forall|a: int, b: int, c: int| 
                0 <= a < nums.len() && 0 <= b < nums.len() && 0 <= c < nums.len() ==>
                !(#[trigger] nums[a] != #[trigger] nums[b] && #[trigger] nums[c] != nums[a] && nums[b] != nums[c])) ==>
            (
                forall|i: int| 0 <= i < nums.len() ==> #[trigger] nums[i] <= res
            ),
    {
        let mut first: i32 = nums[0];
        let mut second: i32 = i32::MIN;
        let mut third: i32 = i32::MIN;
        let mut has_second = false;
        let mut has_third = false;
        let ghost mut first_idx: int = 0;
        let ghost mut second_idx: int = 0;
        let ghost mut third_idx: int = 0;
        
        let mut idx = 1;
        while idx < nums.len()
            invariant
                1 <= idx <= nums.len(),
                0 <= first_idx < idx && nums@[first_idx] == first,
                has_second ==> (0 <= second_idx < idx && nums@[second_idx] == second && second < first),
                has_third ==> (has_second && 0 <= third_idx < idx && nums@[third_idx] == third && third < second),
                forall|k: int| 0 <= k < idx ==> #[trigger] nums[k] <= first,
                !has_second ==> forall|k: int| 0 <= k < idx ==> #[trigger] nums[k] == first,
                has_second && !has_third ==> forall|k: int| 0 <= k < idx ==> (#[trigger] nums[k] == first || nums[k] == second),
                has_third ==> forall|k: int| 0 <= k < idx ==> (#[trigger] nums[k] <= third || nums[k] == first || nums[k] == second),
            decreases nums.len() - idx,
        {
            let num = nums[idx];
            let old_first = first;
            let old_second = second;
            let old_third = third;
            let old_has_second = has_second;
            let old_has_third = has_third;
            
            if num > first {
                third = second;
                has_third = has_second;
                second = first;
                has_second = true;
                first = num;
                proof {
                    third_idx = second_idx;
                    second_idx = first_idx;
                    first_idx = idx as int;
                }
            } else if num < first && (!has_second || num > second) {
                third = second;
                has_third = has_second;
                second = num;
                has_second = true;
                proof {
                    third_idx = second_idx;
                    second_idx = idx as int;
                }
            } else if has_second && num < second && (!has_third || num > third) {
                third = num;
                has_third = true;
                proof {
                    third_idx = idx as int;
                }
            } 
            
            idx += 1;
        }
        
        if has_third {
            proof {
                assert(0 <= first_idx < nums.len() && 0 <= second_idx < nums.len() && 0 <= third_idx < nums.len());
                assert(nums[first_idx] != nums[second_idx] && nums[third_idx] != nums[first_idx] && nums[second_idx] != nums[third_idx]);
                assert(nums[first_idx] > third && nums[second_idx] > third && nums[first_idx] != nums[second_idx]);
                assert(nums[third_idx] == third);
            }
            third
        } else {
            proof {
                assert(0 <= first_idx < nums.len() && nums[first_idx] == first);
            }
            first
        }
    }
}

}
