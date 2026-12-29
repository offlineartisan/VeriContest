use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn subset_sum(nums: Seq<i32>, sel: Seq<bool>, hi: int) -> int
    decreases hi
{
    if hi <= 0 { 0 }
    else {
        (if sel[hi - 1] { nums[hi - 1] as int } else { 0 })
        + subset_sum(nums, sel, hi - 1)
    }
}

proof fn lemma_subset_sum_nonneg(nums: Seq<i32>, sel: Seq<bool>, hi: int)
    requires
        0 <= hi <= nums.len(),
        forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 10000,
    ensures
        subset_sum(nums, sel, hi) >= 0,
    decreases hi,
{
    if hi > 0 {
        lemma_subset_sum_nonneg(nums, sel, hi - 1);
    }
}

proof fn lemma_subset_sum_ext(nums: Seq<i32>, sel1: Seq<bool>, sel2: Seq<bool>, hi: int)
    requires
        0 <= hi <= nums.len(),
        forall |k: int| 0 <= k < hi ==> sel1[k] == sel2[k],
    ensures
        subset_sum(nums, sel1, hi) == subset_sum(nums, sel2, hi),
    decreases hi,
{
    if hi > 0 {
        lemma_subset_sum_ext(nums, sel1, sel2, hi - 1);
    }
}

impl Solution {
    pub fn max_sum_div_three(nums: Vec<i32>) -> (result: i32)
        requires
            1 <= nums.len() <= 40000,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 10000,
        ensures
            result >= 0,
            result as int % 3 == 0,
            exists |sel: Seq<bool>| sel.len() == nums.len() as int
                && subset_sum(nums@, sel, nums.len() as int) == result as int,
            forall |sel: Seq<bool>| sel.len() == nums.len() as int
                && subset_sum(nums@, sel, nums.len() as int) % 3 == 0
                ==> subset_sum(nums@, sel, nums.len() as int) <= result as int,
    {
        let n = nums.len();
        let mut dp0: i32 = 0;
        let mut dp1: i32 = 0;
        let mut dp2: i32 = 0;
        let mut i: usize = 0;
        let ghost mut sel0: Seq<bool> = Seq::empty();
        let ghost mut sel1: Seq<bool> = Seq::empty();
        let ghost mut sel2: Seq<bool> = Seq::empty();
        while i < n
            invariant
                n == nums.len(),
                1 <= n <= 40000,
                0 <= i <= n,
                forall |k: int| 0 <= k < n ==> 1 <= #[trigger] nums[k] <= 10000,
                0 <= dp0 as int <= (i as int) * 10000,
                0 <= dp1 as int <= (i as int) * 10000,
                0 <= dp2 as int <= (i as int) * 10000,
                dp0 as int % 3 == 0,
                dp1 > 0 ==> dp1 as int % 3 == 1,
                dp2 > 0 ==> dp2 as int % 3 == 2,
                sel0.len() == i as int,
                subset_sum(nums@, sel0, i as int) == dp0 as int,
                dp1 > 0 ==> sel1.len() == i as int && subset_sum(nums@, sel1, i as int) == dp1 as int,
                dp2 > 0 ==> sel2.len() == i as int && subset_sum(nums@, sel2, i as int) == dp2 as int,
                forall |sel: Seq<bool>| #[trigger] subset_sum(nums@, sel, i as int) % 3 == 0
                    ==> subset_sum(nums@, sel, i as int) <= dp0 as int,
                forall |sel: Seq<bool>| #[trigger] subset_sum(nums@, sel, i as int) % 3 == 1
                    ==> subset_sum(nums@, sel, i as int) <= dp1 as int && dp1 > 0,
                forall |sel: Seq<bool>| #[trigger] subset_sum(nums@, sel, i as int) % 3 == 2
                    ==> subset_sum(nums@, sel, i as int) <= dp2 as int && dp2 > 0,
            decreases n - i,
        {
            let a = nums[i];
            let old0 = dp0;
            let old1 = dp1;
            let old2 = dp2;
            let ghost old_sel0 = sel0;
            let ghost old_sel1 = sel1;
            let ghost old_sel2 = sel2;
            let r = a % 3;
            if r == 0 {
                dp0 = old0 + a;
                dp1 = if old1 > 0 { old1 + a } else { old1 };
                dp2 = if old2 > 0 { old2 + a } else { old2 };
                proof {
                    sel0 = old_sel0.push(true);
                    lemma_subset_sum_ext(nums@, old_sel0, sel0, i as int);
                    if old1 > 0 {
                        sel1 = old_sel1.push(true);
                        lemma_subset_sum_ext(nums@, old_sel1, sel1, i as int);
                    }
                    if old2 > 0 {
                        sel2 = old_sel2.push(true);
                        lemma_subset_sum_ext(nums@, old_sel2, sel2, i as int);
                    }
                }
            } else if r == 1 {
                let new_dp0 = if old2 > 0 && old2 + a > old0 { old2 + a } else { old0 };
                let new_dp1 = if old0 + a > old1 { old0 + a } else { old1 };
                let new_dp2 = if old1 > 0 && old1 + a > old2 { old1 + a } else { old2 };
                dp0 = new_dp0;
                dp1 = new_dp1;
                dp2 = new_dp2;
                proof {
                    if old2 > 0 && old2 + a > old0 {
                        sel0 = old_sel2.push(true);
                        lemma_subset_sum_ext(nums@, old_sel2, sel0, i as int);
                    } else {
                        sel0 = old_sel0.push(false);
                        lemma_subset_sum_ext(nums@, old_sel0, sel0, i as int);
                    }
                    if old0 + a > old1 {
                        sel1 = old_sel0.push(true);
                        lemma_subset_sum_ext(nums@, old_sel0, sel1, i as int);
                    } else {
                        sel1 = old_sel1.push(false);
                        lemma_subset_sum_ext(nums@, old_sel1, sel1, i as int);
                    }
                    if old1 > 0 && old1 + a > old2 {
                        sel2 = old_sel1.push(true);
                        lemma_subset_sum_ext(nums@, old_sel1, sel2, i as int);
                    } else if old2 > 0 {
                        sel2 = old_sel2.push(false);
                        lemma_subset_sum_ext(nums@, old_sel2, sel2, i as int);
                    }
                }
            } else {
                let new_dp0 = if old1 > 0 && old1 + a > old0 { old1 + a } else { old0 };
                let new_dp1 = if old2 > 0 && old2 + a > old1 { old2 + a } else { old1 };
                let new_dp2 = if old0 + a > old2 { old0 + a } else { old2 };
                dp0 = new_dp0;
                dp1 = new_dp1;
                dp2 = new_dp2;
                proof {
                    if old1 > 0 && old1 + a > old0 {
                        sel0 = old_sel1.push(true);
                        lemma_subset_sum_ext(nums@, old_sel1, sel0, i as int);
                    } else {
                        sel0 = old_sel0.push(false);
                        lemma_subset_sum_ext(nums@, old_sel0, sel0, i as int);
                    }
                    if old2 > 0 && old2 + a > old1 {
                        sel1 = old_sel2.push(true);
                        lemma_subset_sum_ext(nums@, old_sel2, sel1, i as int);
                    } else if old1 > 0 {
                        sel1 = old_sel1.push(false);
                        lemma_subset_sum_ext(nums@, old_sel1, sel1, i as int);
                    }
                    if old0 + a > old2 {
                        sel2 = old_sel0.push(true);
                        lemma_subset_sum_ext(nums@, old_sel0, sel2, i as int);
                    } else {
                        sel2 = old_sel2.push(false);
                        lemma_subset_sum_ext(nums@, old_sel2, sel2, i as int);
                    }
                }
            }
            proof {
                assert forall |sel: Seq<bool>| #[trigger] subset_sum(nums@, sel, (i + 1) as int) % 3 == 0
                    implies subset_sum(nums@, sel, (i + 1) as int) <= dp0 as int
                by {
                    let prev = subset_sum(nums@, sel, i as int);
                    lemma_subset_sum_nonneg(nums@, sel, i as int);
                    assert(prev % 3 == 0 || prev % 3 == 1 || prev % 3 == 2);
                }
                assert forall |sel: Seq<bool>| #[trigger] subset_sum(nums@, sel, (i + 1) as int) % 3 == 1
                    implies subset_sum(nums@, sel, (i + 1) as int) <= dp1 as int && dp1 > 0
                by {
                    let prev = subset_sum(nums@, sel, i as int);
                    lemma_subset_sum_nonneg(nums@, sel, i as int);
                    assert(prev % 3 == 0 || prev % 3 == 1 || prev % 3 == 2);
                }
                assert forall |sel: Seq<bool>| #[trigger] subset_sum(nums@, sel, (i + 1) as int) % 3 == 2
                    implies subset_sum(nums@, sel, (i + 1) as int) <= dp2 as int && dp2 > 0
                by {
                    let prev = subset_sum(nums@, sel, i as int);
                    lemma_subset_sum_nonneg(nums@, sel, i as int);
                    assert(prev % 3 == 0 || prev % 3 == 1 || prev % 3 == 2);
                }
            }
            i += 1;
        }
        proof {
            assert(sel0.len() == nums.len() as int && subset_sum(nums@, sel0, nums.len() as int) == dp0 as int);
        }
        dp0
    }
}

}
