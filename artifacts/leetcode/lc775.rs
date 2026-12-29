use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn no_nonlocal_inversion(nums: Seq<i32>) -> bool {
        forall |i: int, j: int|
            0 <= i < j < nums.len() && i + 1 < j ==> nums[i] < nums[j]
    }

    pub fn is_ideal_permutation(nums: Vec<i32>) -> (res: bool)
        requires
            1 <= nums.len() <= 100_000,
            forall |i: int| 0 <= i < nums.len() ==> 0 <= #[trigger] nums[i] < nums.len(),
            forall |i: int, j: int| #![trigger nums[i], nums[j]]
                0 <= i < j < nums.len() ==> nums[i] != nums[j],
        ensures
            res <==> Self::no_nonlocal_inversion(nums@),
    {
        let n = nums.len();
        if n <= 2 {
            return true;
        }

        let mut cmax = nums[0];
        let mut j: usize = 2;
        while j < n
            invariant
                2 <= j <= n,
                n == nums.len(),
                exists |idx: int| 0 <= idx <= j - 2 && nums[idx] == cmax,
                forall |i: int| 0 <= i <= j - 2 ==> nums[i] <= cmax,
                forall |a: int, b: int|
                    0 <= a < b < j && a + 1 < b ==> nums[a] < nums[b],
                forall |i: int, k: int| #![trigger nums[i], nums[k]]
                    0 <= i < k < nums.len() ==> nums[i] != nums[k],
            decreases n - j,
        {
            if cmax > nums[j] {
                assert(!Self::no_nonlocal_inversion(nums@)) by {
                    let idx = choose |idx: int| 0 <= idx <= j - 2 && nums[idx] == cmax;
                    assert(0 <= idx < j as int && idx + 1 < j as int && !(nums[idx] < nums[j as int]));
                };
                return false;
            }
            proof {
                assert forall |a: int, b: int|
                    0 <= a < b < j + 1 && a + 1 < b implies nums[a] < nums[b] by {
                    if b == j as int {
                        assert(0 <= a <= j - 2);
                        assert(nums[a] <= cmax);
                        assert(nums[a] != nums[b]);
                    }
                };
            }
            let prev = nums[j - 1];
            if prev > cmax {
                cmax = prev;
            }
            proof {
                if prev > cmax {
                    assert(nums[j - 1] == cmax);
                } else if nums[j - 1] == cmax {
                    assert(0 <= j - 1 <= (j + 1) - 2 && nums[j - 1] == cmax);
                }
            }
            j += 1;
        }

        true
    }
}

}
