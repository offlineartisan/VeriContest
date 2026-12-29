use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    proof fn lemma_filter_subrange_step(s: Seq<i32>, i: int, pred: spec_fn(i32) -> bool)
        requires
            0 <= i < s.len(),
        ensures
            s.subrange(0, i + 1).filter(pred).len() ==
                s.subrange(0, i).filter(pred).len() + if pred(s[i]) { 1int } else { 0int },
    {
        let s1 = s.subrange(0, i + 1);
        let s0 = s.subrange(0, i);
        assert(s1.drop_last() =~= s0);
        assert(s1.last() == s[i]);
        reveal(Seq::filter);
    }

    pub fn min_operations(nums: Vec<i32>, k: i32) -> (res: i32) 
        requires 
            1 <= nums.len() <= 50, 
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1_000_000_000, 
            1 <= k <= 1_000_000_000, 
            exists |i: int| 0 <= i < nums.len() && nums[i] >= k, 
        ensures 
            (res as int) == nums@.filter(|x: i32| x < k).len(),
            0 <= res <= nums.len(), 
    {
        let mut count: i32 = 0;
        for i in 0..nums.len() 
            invariant
                0 <= count <= i,
                i <= nums.len() <= 50,
                (count as int) == nums@.subrange(0, i as int).filter(|x: i32| x < k).len(),
        {
            proof {
                Self::lemma_filter_subrange_step(nums@, i as int, |x: i32| x < k);
            }
            if nums[i] < k {
                count += 1;
            }
        }
        proof {
            assert(nums@.subrange(0, nums.len() as int) =~= nums@);
        }
        
        return count;
    }
}

}
