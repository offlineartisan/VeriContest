use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn seq_contains(nums: Seq<i32>, x: i32) -> bool {
        exists |i: int| 0 <= i < nums.len() && nums[i] == x
    }

    pub open spec fn strictly_increasing(nums: Seq<i32>) -> bool {
        forall |i: int, j: int| 0 <= i < j < nums.len() ==> nums[i] < nums[j]
    }

    pub open spec fn is_lower_bound(nums: Seq<i32>, lo: i32) -> bool {
        Self::seq_contains(nums, lo)
            && forall |i: int| 0 <= i < nums.len() ==> lo <= nums[i]
    }

    pub open spec fn is_upper_bound(nums: Seq<i32>, hi: i32) -> bool {
        Self::seq_contains(nums, hi)
            && forall |i: int| 0 <= i < nums.len() ==> nums[i] <= hi
    }

    pub fn find_missing_elements(nums: Vec<i32>) -> (result: Vec<i32>)
        requires
            2 <= nums.len() <= 100,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100,
            forall |i: int, j: int| 0 <= i < j < nums.len() ==> nums[i] != nums[j],
        ensures
            exists |lo: i32, hi: i32|
                Self::is_lower_bound(nums@, lo)
                && Self::is_upper_bound(nums@, hi)
                && (forall |i: int|
                    0 <= i < result.len() ==> lo < #[trigger] result@[i] < hi && !Self::seq_contains(nums@, result@[i]))
                && (forall |x: i32|
                    lo < x < hi && !Self::seq_contains(nums@, x) ==> #[trigger] Self::seq_contains(result@, x))
                && Self::strictly_increasing(result@),
    {
        let n = nums.len();
        let mut min_v = nums[0];
        let mut max_v = nums[0];
        let mut i: usize = 1;

        proof {
            assert(nums@[0] == min_v);
            assert(Self::seq_contains(nums@, min_v));
            assert(Self::seq_contains(nums@, max_v));
        }

        while i < n
            invariant
                n == nums.len(),
                2 <= n <= 100,
                1 <= i <= n,
                forall |idx: int| 0 <= idx < n ==> 1 <= #[trigger] nums[idx] <= 100,
                Self::seq_contains(nums@, min_v),
                Self::seq_contains(nums@, max_v),
                forall |idx: int| 0 <= idx < i ==> min_v <= nums[idx] && nums[idx] <= max_v,
                1 <= min_v <= max_v <= 100,
            decreases n - i,
        {
            if nums[i] < min_v {
                min_v = nums[i];
                proof {
                    assert(nums@[i as int] == min_v);
                }
            }
            if nums[i] > max_v {
                max_v = nums[i];
                proof {
                    assert(nums@[i as int] == max_v);
                }
            }
            i = i + 1;
        }

        proof {
            assert(nums[0] != nums[1]);
            assert(min_v < max_v);
        }

        let mut result: Vec<i32> = Vec::new();
        let mut k = min_v + 1;

        while k < max_v
            invariant
                n == nums.len(),
                2 <= n <= 100,
                1 <= min_v < max_v <= 100,
                min_v + 1 <= k <= max_v,
                Self::is_lower_bound(nums@, min_v),
                Self::is_upper_bound(nums@, max_v),
                forall |idx: int|
                    0 <= idx < result.len() ==> min_v < #[trigger] result@[idx] < k && !Self::seq_contains(nums@, result@[idx]),
                forall |x: i32|
                    min_v < x < k && !Self::seq_contains(nums@, x) ==> #[trigger] Self::seq_contains(result@, x),
                Self::strictly_increasing(result@),
            decreases max_v - k,
        {
            let mut found = false;
            let mut j: usize = 0;

            while j < n
                invariant
                    n == nums.len(),
                    0 <= j <= n,
                    found <==> exists |idx: int| 0 <= idx < j && nums[idx] == k,
                decreases n - j,
            {
                if nums[j] == k {
                    found = true;
                }
                j = j + 1;
            }

            let ghost old_res = result@;
            if !found {
                result.push(k);
            }

            proof {
                assert forall |x: i32| min_v < x < k + 1 && !Self::seq_contains(nums@, x)
                implies #[trigger] Self::seq_contains(result@, x) by {
                    if x == k {
                        assert(!found);
                        assert(result@[old_res.len() as int] == k);
                    } else {
                        assert(Self::seq_contains(old_res, x));
                        let idx = choose |idx: int| 0 <= idx < old_res.len() && old_res[idx] == x;
                        assert(result@[idx] == x);
                    }
                }
            }

            k = k + 1;
        }

        proof {
            assert(Self::is_lower_bound(nums@, min_v)
                && Self::is_upper_bound(nums@, max_v)
                && (forall |i: int|
                    0 <= i < result.len() ==> min_v < #[trigger] result@[i] < max_v && !Self::seq_contains(nums@, result@[i]))
                && (forall |x: i32|
                    min_v < x < max_v && !Self::seq_contains(nums@, x) ==> #[trigger] Self::seq_contains(result@, x))
                && Self::strictly_increasing(result@));
        }

        result
    }
}

}
