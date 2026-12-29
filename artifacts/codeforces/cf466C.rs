use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn prefix_sum(nums: Seq<i64>, end: int) -> int
        recommends
            0 <= end <= nums.len(),
        decreases end,
    {
        if end <= 0 {
            0
        } else {
            Self::prefix_sum(nums, end - 1) + nums[end - 1] as int
        }
    }

    pub open spec fn total_sum(nums: Seq<i64>) -> int {
        Self::prefix_sum(nums, nums.len() as int)
    }

    pub open spec fn valid_split_pair(nums: Seq<i64>, i: int, j: int) -> bool {
        &&& 0 <= i < j < nums.len() - 1
        &&& {
            let s1 = Self::prefix_sum(nums, i + 1);
            let s2 = Self::prefix_sum(nums, j + 1) - Self::prefix_sum(nums, i + 1);
            let s3 = Self::total_sum(nums) - Self::prefix_sum(nums, j + 1);
            s1 == s2 && s2 == s3
        }
    }

    pub open spec fn count_valid_first_cuts(nums: Seq<i64>, j: int, i_end: int) -> nat
        recommends
            -1 <= j < nums.len() - 1,
            0 <= i_end <= j,
        decreases i_end,
    {
        if i_end <= 0 {
            0
        } else {
            Self::count_valid_first_cuts(nums, j, i_end - 1) + if Self::valid_split_pair(nums, i_end - 1, j) {
                1nat
            } else {
                0nat
            }
        }
    }

    pub open spec fn count_valid_splits_upto(nums: Seq<i64>, j_end: int) -> nat
        recommends
            0 <= j_end <= nums.len() - 1,
        decreases j_end,
    {
        if j_end <= 0 {
            0
        } else {
            Self::count_valid_splits_upto(nums, j_end - 1)
                + Self::count_valid_first_cuts(nums, j_end - 1, j_end - 1)
        }
    }

    pub open spec fn count_valid_splits(nums: Seq<i64>) -> nat {
        if nums.len() < 3 {
            0
        } else {
            Self::count_valid_splits_upto(nums, nums.len() - 1)
        }
    }

    proof fn lemma_first_cuts_zero(nums: Seq<i64>, j: int, i_end: int)
        requires
            forall |i: int| 0 <= i < i_end ==> !#[trigger] Self::valid_split_pair(nums, i, j),
        ensures
            Self::count_valid_first_cuts(nums, j, i_end) == 0,
        decreases i_end,
    {
        if i_end > 0 {
            Self::lemma_first_cuts_zero(nums, j, i_end - 1);
        }
    }

    proof fn lemma_splits_zero_not_div3(nums: Seq<i64>, j_end: int)
        requires
            Self::total_sum(nums) % 3 != 0,
        ensures
            Self::count_valid_splits_upto(nums, j_end) == 0,
        decreases j_end,
    {
        if j_end > 0 {
            Self::lemma_splits_zero_not_div3(nums, j_end - 1);
            assert forall |i: int| 0 <= i < j_end - 1 implies !#[trigger] Self::valid_split_pair(nums, i, j_end - 1) by {
                if Self::valid_split_pair(nums, i, j_end - 1) {
                    let s1 = Self::prefix_sum(nums, i + 1);
                    assert(3 * s1 == Self::total_sum(nums));
                    assert((3 * s1) % 3 == 0);
                }
            }
            Self::lemma_first_cuts_zero(nums, j_end - 1, j_end - 1);
        }
    }

    pub fn count_equal_sum_splits(nums: Vec<i64>) -> (result: u64)
        requires
            1 <= nums.len() <= 500_000,
            forall |k: int| 0 <= k < nums.len() ==> -1_000_000_000 <= #[trigger] nums[k] <= 1_000_000_000,
        ensures
            result as int == Self::count_valid_splits(nums@),
    {
        let n = nums.len();
        if n < 3 {
            return 0;
        }

        let mut total: i128 = 0;
        let mut idx: usize = 0;
        while idx < n
            invariant
                0 <= idx <= n,
                n == nums.len(),
                3 <= n <= 500_000,
                forall |k: int| 0 <= k < nums.len() ==> -1_000_000_000 <= #[trigger] nums[k] <= 1_000_000_000,
                -(idx as int) * 1_000_000_000 <= total as int <= (idx as int) * 1_000_000_000,
                total as int == Self::prefix_sum(nums@, idx as int),
            decreases n - idx,
        {
            total = total + nums[idx] as i128;
            idx = idx + 1;
        }

        let target = total / 3;
        if target * 3 != total {
            proof {
                assert((total as int) % 3 != 0);
                Self::lemma_splits_zero_not_div3(nums@, n as int - 1);
            }
            return 0;
        }

        let mut prefix: i128 = 0;
        let mut seen_targets: u64 = 0;
        let mut answer: u64 = 0;
        idx = 0;
        while idx < n - 1
            invariant
                0 <= idx <= n - 1,
                n == nums.len(),
                3 <= n <= 500_000,
                forall |k: int| 0 <= k < nums.len() ==> -1_000_000_000 <= #[trigger] nums[k] <= 1_000_000_000,
                total as int == Self::total_sum(nums@),
                -(n as int) * 1_000_000_000 <= total as int <= (n as int) * 1_000_000_000,
                (target as int) * 3 == total as int,
                -(idx as int) * 1_000_000_000 <= prefix as int <= (idx as int) * 1_000_000_000,
                prefix as int == Self::prefix_sum(nums@, idx as int),
                0 <= seen_targets <= idx,
                0 <= answer as int <= (idx as int) * (idx as int),
                answer as nat == Self::count_valid_splits_upto(nums@, idx as int),
                forall |j: int|
                    idx <= j < n - 1 && #[trigger] Self::prefix_sum(nums@, j + 1) == 2 * (target as int)
                    ==> seen_targets as nat == Self::count_valid_first_cuts(nums@, j, idx as int),
            decreases n - 1 - idx,
        {
            prefix = prefix + nums[idx] as i128;
            proof {
                let ii = idx as int;
                assert(answer as int + seen_targets as int <= (ii + 1) * (ii + 1)
                    && (ii + 1) * (ii + 1) <= 500_000 * 500_000) by (nonlinear_arith)
                    requires
                        0 <= ii < 500_000,
                        0 <= seen_targets as int <= ii,
                        0 <= answer as int <= ii * ii;
            }
            if prefix == target + target {
                answer = answer + seen_targets;
            } else {
                proof {
                    assert forall |i: int| 0 <= i < idx implies !#[trigger] Self::valid_split_pair(nums@, i, idx as int) by {
                        if Self::valid_split_pair(nums@, i, idx as int) {
                            let s1 = Self::prefix_sum(nums@, i + 1);
                            assert(3 * s1 == total as int);
                            assert(s1 == target as int);
                            assert(Self::prefix_sum(nums@, idx as int + 1) == 2 * (target as int));
                        }
                    }
                    Self::lemma_first_cuts_zero(nums@, idx as int, idx as int);
                }
            }
            if prefix == target {
                seen_targets = seen_targets + 1;
            }
            proof {
                assert forall |j: int|
                    idx + 1 <= j < n - 1 && #[trigger] Self::prefix_sum(nums@, j + 1) == 2 * (target as int)
                    implies seen_targets as nat == Self::count_valid_first_cuts(nums@, j, idx as int + 1)
                by {
                    assert(Self::valid_split_pair(nums@, idx as int, j) <==> prefix as int == target as int);
                }
            }
            idx = idx + 1;
        }
        answer
    }
}

}
