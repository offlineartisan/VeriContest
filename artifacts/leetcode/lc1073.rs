use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn negabinary_val(s: Seq<i32>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0int
    } else {
        s.last() as int + (-2int) * negabinary_val(s.drop_last())
    }
}

impl Solution {
    proof fn lemma_prepend(d: i32, s: Seq<i32>, pows: Seq<int>)
        requires
            pows.len() > s.len(),
            pows[0] == 1,
            forall|j: int| 0 <= j < s.len() ==> #[trigger] pows[j + 1] == -2 * pows[j],
        ensures
            negabinary_val(seq![d] + s) == negabinary_val(s) + (d as int) * pows[s.len() as int],
        decreases s.len(),
    {
        if s.len() == 0 {
            assert((seq![d] + s) =~= seq![d]);
            assert(seq![d].drop_last() =~= Seq::empty());
            assert(negabinary_val(Seq::empty()) == 0);
        } else {
            let s1 = s.drop_last();
            assert((seq![d] + s).drop_last() =~= seq![d] + s1);
            assert((seq![d] + s).last() == s.last());
            assert(pows[s1.len() as int + 1] == -2 * pows[s1.len() as int]);
            Self::lemma_prepend(d, s1, pows);
            assert((-2int) * (negabinary_val(s1) + (d as int) * pows[s1.len() as int])
                == (-2int) * negabinary_val(s1) + (d as int) * ((-2int) * pows[s1.len() as int]))
                by(nonlinear_arith);
        }
    }

    proof fn lemma_leading_zero(s: Seq<i32>)
        requires
            s.len() >= 1,
            s[0] == 0,
        ensures
            negabinary_val(s) == negabinary_val(s.subrange(1, s.len() as int)),
        decreases s.len(),
    {
        if s.len() == 1 {
            assert(s.drop_last() =~= Seq::empty());
            assert(s.subrange(1, 1) =~= Seq::empty());
        } else {
            let s_drop = s.drop_last();
            assert(s_drop[0] == 0);
            assert(s.subrange(1, s.len() as int).drop_last() =~= s_drop.subrange(1, s_drop.len() as int));
            assert(s.subrange(1, s.len() as int).last() == s.last());
            Self::lemma_leading_zero(s_drop);
        }
    }

    pub fn add_negabinary(arr1: Vec<i32>, arr2: Vec<i32>) -> (result: Vec<i32>)
        requires
            1 <= arr1.len() <= 1000,
            1 <= arr2.len() <= 1000,
            forall|i: int| 0 <= i < arr1.len() ==> (#[trigger] arr1[i] == 0 || arr1[i] == 1),
            forall|i: int| 0 <= i < arr2.len() ==> (#[trigger] arr2[i] == 0 || arr2[i] == 1),
            arr1.len() == 1 || arr1[0] == 1,
            arr2.len() == 1 || arr2[0] == 1,
        ensures
            result.len() >= 1,
            forall|i: int|
                0 <= i < result.len() ==> (#[trigger] result[i] == 0 || result[i] == 1),
            result.len() == 1 || result[0] == 1,
            negabinary_val(result@) == negabinary_val(arr1@) + negabinary_val(arr2@),
    {
        let n1 = arr1.len();
        let n2 = arr2.len();
        let max_len = if n1 >= n2 { n1 } else { n2 };
        let max_iters = max_len + 3;
        let mut res: Vec<i32> = Vec::new();
        let mut carry: i32 = 0;
        let mut k: usize = 0;
        let ghost mut pows: Seq<int> = seq![1int];
        let ghost mut rev_res: Seq<i32> = Seq::empty();
        proof {
            assert(arr1@.subrange(0, n1 as int) =~= arr1@);
            assert(arr2@.subrange(0, n2 as int) =~= arr2@);
        }
        while k < max_iters && (k < n1 || k < n2 || carry != 0)
            invariant
                0 <= k <= max_iters,
                n1 == arr1.len(),
                n2 == arr2.len(),
                1 <= n1 <= 1000,
                1 <= n2 <= 1000,
                max_len == if n1 >= n2 { n1 } else { n2 },
                max_iters == max_len + 3,
                forall|i: int| 0 <= i < n1 ==> (#[trigger] arr1[i] == 0 || arr1[i] == 1),
                forall|i: int| 0 <= i < n2 ==> (#[trigger] arr2[i] == 0 || arr2[i] == 1),
                -1 <= carry <= 1,
                k == max_len + 1 ==> carry == 0 || carry == 1,
                k >= max_len + 2 ==> carry == 0,
                res.len() == k,
                forall|i: int| 0 <= i < k ==> (#[trigger] res[i] == 0 || res[i] == 1),
                rev_res.len() == k,
                forall|i: int| 0 <= i < k ==> #[trigger] rev_res[i] == res[k - 1 - i],
                pows.len() == k + 1,
                pows[0] == 1,
                forall|j: int| 0 <= j < k ==> #[trigger] pows[j + 1] == -2 * pows[j],
                ({
                    let rem1: int = if k < n1 { n1 - k } else { 0 };
                    let rem2: int = if k < n2 { n2 - k } else { 0 };
                    negabinary_val(arr1@) + negabinary_val(arr2@)
                        == negabinary_val(rev_res)
                            + pows[k as int] * (
                                carry as int
                                + negabinary_val(arr1@.subrange(0, rem1))
                                + negabinary_val(arr2@.subrange(0, rem2))
                            )
                }),
            decreases max_iters - k,
        {
            let a = if k < n1 { arr1[n1 - 1 - k] } else { 0 };
            let b = if k < n2 { arr2[n2 - 1 - k] } else { 0 };
            let sum = carry + a + b;
            let bit: i32;
            let new_carry: i32;
            if sum >= 2 {
                bit = sum - 2;
                new_carry = -1;
            } else if sum < 0 {
                bit = sum + 2;
                new_carry = 1;
            } else {
                bit = sum;
                new_carry = 0;
            }
            proof {
                let rem1: int = if k < n1 { n1 - k } else { 0 };
                let rem2: int = if k < n2 { n2 - k } else { 0 };
                let new_rem1: int = if k + 1 < n1 { n1 - (k + 1) } else { 0 };
                let new_rem2: int = if k + 1 < n2 { n2 - (k + 1) } else { 0 };
                if k < n1 {
                    let p1 = arr1@.subrange(0, rem1);
                    assert(p1.last() == a);
                    assert(p1.drop_last() =~= arr1@.subrange(0, new_rem1));
                }
                if k < n2 {
                    let p2 = arr2@.subrange(0, rem2);
                    assert(p2.last() == b);
                    assert(p2.drop_last() =~= arr2@.subrange(0, new_rem2));
                }
                Self::lemma_prepend(bit, rev_res, pows);
                let next_p = -2 * pows[k as int];
                assert(pows[k as int] * (
                    carry as int
                    + negabinary_val(arr1@.subrange(0, rem1))
                    + negabinary_val(arr2@.subrange(0, rem2))
                ) == (bit as int) * pows[k as int] + next_p * (
                    new_carry as int
                    + negabinary_val(arr1@.subrange(0, new_rem1))
                    + negabinary_val(arr2@.subrange(0, new_rem2))
                )) by(nonlinear_arith)
                    requires
                        bit as int + (-2) * (new_carry as int) == carry as int + a as int + b as int,
                        next_p == -2 * pows[k as int],
                        negabinary_val(arr1@.subrange(0, rem1)) == a as int + (-2) * negabinary_val(arr1@.subrange(0, new_rem1)),
                        negabinary_val(arr2@.subrange(0, rem2)) == b as int + (-2) * negabinary_val(arr2@.subrange(0, new_rem2));
                rev_res = seq![bit] + rev_res;
                pows = pows.push(next_p);
            }
            res.push(bit);
            carry = new_carry;
            k = k + 1;
        }
        let mut end = res.len();
        proof {
            assert(rev_res.subrange((res.len() - end) as int, res.len() as int) =~= rev_res);
        }
        while end > 1 && res[end - 1] == 0
            invariant
                1 <= end <= res.len(),
                res.len() == rev_res.len(),
                forall|i: int| 0 <= i < res.len() ==> (#[trigger] res[i] == 0 || res[i] == 1),
                forall|i: int| 0 <= i < res.len() ==> #[trigger] rev_res[i] == res[res.len() - 1 - i],
                negabinary_val(rev_res.subrange((res.len() - end) as int, res.len() as int))
                    == negabinary_val(arr1@) + negabinary_val(arr2@),
            decreases end,
        {
            proof {
                let cur = rev_res.subrange((res.len() - end) as int, res.len() as int);
                assert(cur[0] == 0);
                Self::lemma_leading_zero(cur);
                assert(cur.subrange(1, cur.len() as int) =~= rev_res.subrange((res.len() - (end - 1)) as int, res.len() as int));
            }
            end = end - 1;
        }
        let mut result: Vec<i32> = Vec::new();
        let mut i = end;
        let ghost target_seq = rev_res.subrange((res.len() - end) as int, res.len() as int);
        while i > 0
            invariant
                0 <= i <= end <= res.len(),
                end >= 1,
                res.len() == rev_res.len(),
                forall|j: int| 0 <= j < res.len() ==> (#[trigger] res[j] == 0 || res[j] == 1),
                forall|j: int| 0 <= j < res.len() ==> #[trigger] rev_res[j] == res[res.len() - 1 - j],
                end == 1 || res[end - 1] == 1,
                target_seq == rev_res.subrange((res.len() - end) as int, res.len() as int),
                result.len() == end - i,
                forall|j: int| 0 <= j < result.len() ==> #[trigger] result[j] == target_seq[j],
            decreases i,
        {
            i = i - 1;
            result.push(res[i]);
        }
        proof {
            assert(result@ =~= target_seq);
        }
        result
    }
}

}
