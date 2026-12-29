use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn prefix_xor(nums: Seq<i32>, len: int) -> i32
    decreases len,
{
    if len <= 0 {
        0i32
    } else {
        prefix_xor(nums, len - 1) ^ nums[len - 1]
    }
}

pub open spec fn mask_for(mb: i32) -> i32 {
    !(!0i32 << (mb as u32))
}

proof fn lemma_xor_in_mask(a: i32, b: i32, mb: i32)
    requires
        1 <= mb <= 20,
        0 <= a <= !(!0i32 << (mb as u32)),
        0 <= b <= !(!0i32 << (mb as u32)),
    ensures
        0 <= (a ^ b) <= !(!0i32 << (mb as u32)),
{
    assert(0 <= (a ^ b) <= !(!0i32 << (mb as u32))) by (bit_vector)
        requires
            1 <= mb <= 20,
            0 <= a <= !(!0i32 << (mb as u32)),
            0 <= b <= !(!0i32 << (mb as u32));
}

proof fn lemma_xor_cancel(a: i32, b: i32)
    ensures
        (a ^ b) ^ b == a,
{
    assert((a ^ b) ^ b == a) by (bit_vector);
}

proof fn lemma_xor_mask_props(a: i32, mb: i32)
    requires
        1 <= mb <= 20,
        0 <= a <= !(!0i32 << (mb as u32)),
    ensures
        0 <= (a ^ !(!0i32 << (mb as u32))) <= !(!0i32 << (mb as u32)),
        (a ^ (a ^ !(!0i32 << (mb as u32)))) == !(!0i32 << (mb as u32)),
        0 <= !(!0i32 << (mb as u32)),
{
    assert(
        0 <= (a ^ !(!0i32 << (mb as u32))) <= !(!0i32 << (mb as u32))
        && (a ^ (a ^ !(!0i32 << (mb as u32)))) == !(!0i32 << (mb as u32))
        && 0 <= !(!0i32 << (mb as u32))
    ) by (bit_vector)
        requires
            1 <= mb <= 20,
            0 <= a <= !(!0i32 << (mb as u32));
}

impl Solution {
    pub fn get_maximum_xor(nums: Vec<i32>, maximum_bit: i32) -> (result: Vec<i32>)
        requires
            1 <= nums.len() <= 100_000,
            1 <= maximum_bit <= 20,
            forall |i: int| 0 <= i < nums.len() ==> 0 <= #[trigger] nums[i] <= mask_for(maximum_bit),
            forall |i: int, j: int| 0 <= i < j < nums.len() ==> nums[i] <= nums[j],
        ensures
            result.len() == nums.len(),
            forall |i: int| 0 <= i < result.len() ==>
                0 <= #[trigger] result[i] <= mask_for(maximum_bit),
            forall |i: int| 0 <= i < result.len() ==>
                prefix_xor(nums@, (nums@.len() - i) as int) ^ #[trigger] result[i]
                    == mask_for(maximum_bit),
    {
        let mask = !(!0i32 << (maximum_bit as u32));
        let n = nums.len();
        let mut xor_all: i32 = 0;
        let mut i: usize = 0;
        proof {
            assert(0 <= mask_for(maximum_bit)) by (bit_vector)
                requires 1 <= maximum_bit <= 20;
        }
        while i < n
            invariant
                n == nums.len(),
                1 <= n <= 100_000,
                1 <= maximum_bit <= 20,
                mask == mask_for(maximum_bit),
                forall |k: int| 0 <= k < nums.len() ==> 0 <= #[trigger] nums[k] <= mask_for(maximum_bit),
                0 <= i <= n,
                xor_all == prefix_xor(nums@, i as int),
                0 <= xor_all <= mask_for(maximum_bit),
            decreases n - i,
        {
            proof {
                lemma_xor_in_mask(xor_all, nums[i as int], maximum_bit);
            }
            xor_all = xor_all ^ nums[i];
            i = i + 1;
        }
        let mut result: Vec<i32> = Vec::new();
        let mut j: usize = 0;
        while j < n
            invariant
                n == nums.len(),
                1 <= n <= 100_000,
                1 <= maximum_bit <= 20,
                mask == mask_for(maximum_bit),
                forall |k: int| 0 <= k < nums.len() ==> 0 <= #[trigger] nums[k] <= mask_for(maximum_bit),
                0 <= j <= n,
                result.len() == j,
                xor_all == prefix_xor(nums@, (n - j) as int),
                0 <= xor_all <= mask_for(maximum_bit),
                forall |k: int| 0 <= k < j ==> 0 <= #[trigger] result[k] <= mask_for(maximum_bit),
                forall |k: int| 0 <= k < j ==>
                    prefix_xor(nums@, (nums@.len() - k) as int) ^ #[trigger] result[k]
                        == mask_for(maximum_bit),
            decreases n - j,
        {
            proof {
                lemma_xor_mask_props(xor_all, maximum_bit);
            }
            result.push(xor_all ^ mask);
            proof {
                let idx = (n - 1 - j) as int;
                assert(prefix_xor(nums@, (n - j) as int) == prefix_xor(nums@, idx) ^ nums[idx]);
                lemma_xor_cancel(prefix_xor(nums@, idx), nums[idx]);
                lemma_xor_in_mask(xor_all, nums[idx], maximum_bit);
            }
            xor_all = xor_all ^ nums[n - 1 - j];
            j = j + 1;
        }
        result
    }
}

}
