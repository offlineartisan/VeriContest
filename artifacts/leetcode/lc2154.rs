use vstd::arithmetic::power::pow;
use vstd::prelude::*;

fn main() {}

verus! {
pub struct Solution;

impl Solution {
    pub open spec fn chain_value(original: i32, k: nat) -> int {
        original as int * pow(2, k)
    }

    pub open spec fn appears(nums: Seq<i32>, v: int) -> bool {
        exists |i: int| 0 <= i < nums.len() && #[trigger] nums[i] == v
    }

    pub fn find_final_value(nums: Vec<i32>, original: i32) -> (result: i32)
        requires
            1 <= nums.len() <= 1000,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1000,
            1 <= original <= 1000,
        ensures
            exists |k: nat|
                result as int == Self::chain_value(original, k)
                && (forall |t: nat| t < k ==> #[trigger] Self::appears(nums@, Self::chain_value(original, t)))
                && forall |i: int| 0 <= i < nums.len() ==> #[trigger] nums[i] != result,
    {
        let mut current = original;
        let mut found = true;
        let ghost mut k: nat = 0;
        proof {
            vstd::arithmetic::power::lemma_pow0(2);
        }
        while found
            invariant
                1 <= nums.len() <= 1000,
                forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1000,
                1 <= original <= 1000,
                1 <= current <= 2000,
                current as int == Self::chain_value(original, k),
                forall |t: nat| t < k ==> #[trigger] Self::appears(nums@, Self::chain_value(original, t)),
                !found ==> forall |i: int| 0 <= i < nums.len() ==> #[trigger] nums[i] != current,
            decreases (if found { 1int } else { 0int }), 2001 - current as int,
        {
            found = false;
            let mut i = 0;
            while i < nums.len()
                invariant
                    0 <= i <= nums.len(),
                    1 <= nums.len() <= 1000,
                    forall |j: int| 0 <= j < nums.len() ==> 1 <= #[trigger] nums[j] <= 1000,
                    1 <= current <= 2000,
                    found <==> exists |j: int| 0 <= j < i && #[trigger] nums[j] == current,
                decreases nums.len() - i,
            {
                if nums[i] == current {
                    found = true;
                }
                i += 1;
            }
            if found {
                proof {
                    let j = choose |j: int| 0 <= j < nums.len() && nums[j] == current;
                    assert(1 <= nums[j] <= 1000);
                    assert(current <= 1000);
                    assert(Self::appears(nums@, Self::chain_value(original, k)));
                }
                current *= 2;
                proof {
                    let old_k = k;
                    k = k + 1;
                    vstd::arithmetic::power::lemma_pow1(2);
                    vstd::arithmetic::power::lemma_pow_adds(2, old_k, 1);
                    assert(pow(2, k) == pow(2, old_k) * 2) by(nonlinear_arith)
                        requires pow(2, k) == pow(2, old_k) * pow(2, 1), pow(2, 1) == 2;
                    assert(current as int == Self::chain_value(original, k)) by(nonlinear_arith)
                        requires
                            current as int == 2 * (original as int * pow(2, old_k)),
                            pow(2, k) == pow(2, old_k) * 2;
                }
            }
        }
        proof {
            assert(current as int == Self::chain_value(original, k));
        }
        current
    }
}
}
