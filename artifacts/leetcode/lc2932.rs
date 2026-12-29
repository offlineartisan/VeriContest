use vstd::prelude::*;
use vstd::math::{max as spec_max, min as spec_min, abs as spec_abs};

fn main() {}

verus! {

pub struct Solution;

proof fn lemma_xor_props(x: i32, y: i32)
    ensures
        (x ^ y) == (y ^ x),
        (x ^ x) == 0i32,
{
    assert((x ^ y) == (y ^ x) && (x ^ x) == 0i32) by (bit_vector);
}

impl Solution {
    pub fn abs(x: i32) -> (res: i32)
        requires 
            x > i32::MIN, 
        ensures 
            (res as int) == spec_abs(x as int), 
    {
        if x < 0 { -x } else { x }
    }

    pub fn max(x: i32, y: i32) -> (res: i32)
        ensures (res as int) == spec_max(x as int, y as int)
    {
        if x >= y { x } else { y }
    }

    pub fn min(x: i32, y: i32) -> (res: i32)
        ensures (res as int) == spec_min(x as int, y as int)
    {
        if x <= y { x } else { y }
    }

    pub fn maximum_strong_pair_xor(nums: Vec<i32>) -> (res: i32)
        requires
            1 <= nums.len() <= 50, 
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100, 
        ensures 
            forall |i: int, j: int| 
                0 <= i < nums.len() && 0 <= j < nums.len() &&
                spec_abs((nums[i] - nums[j]) as int) <= spec_min(nums[i] as int, nums[j] as int)
                ==> (nums[i] ^ nums[j]) <= res,
            exists |i: int, j: int| 
                0 <= i < nums.len() && 0 <= j < nums.len() &&
                spec_abs((nums[i] - nums[j]) as int) <= spec_min(nums[i] as int, nums[j] as int) &&
                (nums[i] ^ nums[j]) == res,
    {
        let mut max_xor = 0;

        proof {
            lemma_xor_props(nums[0], nums[0]);
            assert(0 <= 0 < nums.len() && spec_abs((nums[0] - nums[0]) as int) <= spec_min(nums[0] as int, nums[0] as int) && (nums[0] ^ nums[0]) == max_xor);
        }
        
        for i in 0..nums.len() 
            invariant
                1 <= nums.len() <= 50,
                forall |k: int| 0 <= k < nums.len() ==> 1 <= #[trigger] nums[k] <= 100,
                forall |a: int, b: int|
                    0 <= a < i && a <= b < nums.len() &&
                    spec_abs((nums[a] - nums[b]) as int) <= spec_min(nums[a] as int, nums[b] as int)
                    ==> (nums[a] ^ nums[b]) <= max_xor,
                exists |a: int, b: int|
                    0 <= a < nums.len() && 0 <= b < nums.len() &&
                    spec_abs((nums[a] - nums[b]) as int) <= spec_min(nums[a] as int, nums[b] as int) &&
                    (nums[a] ^ nums[b]) == max_xor,
        {
            for j in i..nums.len() 
                invariant
                    1 <= nums.len() <= 50,
                    0 <= i < nums.len(),
                    forall |k: int| 0 <= k < nums.len() ==> 1 <= #[trigger] nums[k] <= 100,
                    forall |a: int, b: int|
                        0 <= a < i && a <= b < nums.len() &&
                        spec_abs((nums[a] - nums[b]) as int) <= spec_min(nums[a] as int, nums[b] as int)
                        ==> (nums[a] ^ nums[b]) <= max_xor,
                    forall |b: int|
                        i <= b < j &&
                        spec_abs((nums[i as int] - nums[b]) as int) <= spec_min(nums[i as int] as int, nums[b] as int)
                        ==> (nums[i as int] ^ nums[b]) <= max_xor,
                    exists |a: int, b: int|
                        0 <= a < nums.len() && 0 <= b < nums.len() &&
                        spec_abs((nums[a] - nums[b]) as int) <= spec_min(nums[a] as int, nums[b] as int) &&
                        (nums[a] ^ nums[b]) == max_xor,
            {
                if Self::abs(nums[i] - nums[j]) <= Self::min(nums[i], nums[j]) {
                    let current_xor = nums[i] ^ nums[j];
                    max_xor = Self::max(max_xor, current_xor);
                }
            }
        }
        
        proof {
            assert forall |a: int, b: int|
                0 <= a < nums.len() && 0 <= b < nums.len() &&
                spec_abs((nums[a] - nums[b]) as int) <= spec_min(nums[a] as int, nums[b] as int)
                implies (nums[a] ^ nums[b]) <= max_xor by {
                if a <= b {
                } else {
                    lemma_xor_props(nums[a], nums[b]);
                    assert(spec_abs((nums[b] - nums[a]) as int) == spec_abs((nums[a] - nums[b]) as int));
                    assert(spec_min(nums[b] as int, nums[a] as int) == spec_min(nums[a] as int, nums[b] as int));
                }
            }
        }
        max_xor
    }
}

}
