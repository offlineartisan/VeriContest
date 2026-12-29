use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn count_digit(seq: Seq<u8>, v: int, end: int) -> nat
    recommends
        0 <= end <= seq.len(),
    decreases end,
{
    if end <= 0 {
        0nat
    } else {
        count_digit(seq, v, end - 1)
            + (if seq[end - 1] as int == v { 1nat } else { 0nat })
    }
}

pub open spec fn sorted(seq: Seq<u8>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < seq.len() ==> #[trigger] seq[i] as int <= #[trigger] seq[j] as int
}

pub open spec fn input_digits_valid(seq: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < seq.len() ==> 1 <= #[trigger] seq[i] as int <= 3
}

proof fn lemma_count_digit_prefix_eq(s1: Seq<u8>, s2: Seq<u8>, v: int, end: int)
    requires
        0 <= end <= s1.len(),
        end <= s2.len(),
        forall|i: int| 0 <= i < end ==> s1[i] == s2[i],
    ensures
        count_digit(s1, v, end) == count_digit(s2, v, end),
    decreases end,
{
    if end > 0 {
        lemma_count_digit_prefix_eq(s1, s2, v, end - 1);
    }
}

proof fn lemma_count_digit_push(s: Seq<u8>, x: u8, v: int)
    ensures
        count_digit(s.push(x), v, s.len() as int + 1)
            == count_digit(s, v, s.len() as int) + (if x as int == v { 1nat } else { 0nat }),
{
    let s2 = s.push(x);
    lemma_count_digit_prefix_eq(s, s2, v, s.len() as int);
}

impl Solution {
    pub fn sort_digits(nums: Vec<u8>) -> (res: Vec<u8>)
        requires
            1 <= nums.len() <= 50,
            input_digits_valid(nums@),
        ensures
            res@.len() == nums@.len(),
            sorted(res@),
            forall|v: int| 1 <= v <= 3 ==>
                count_digit(res@, v, res@.len() as int) == count_digit(nums@, v, nums@.len() as int),
    {
        let n = nums.len();
        let mut c1 = 0usize;
        let mut c2 = 0usize;
        let mut c3 = 0usize;
        let mut i = 0usize;
        while i < n
            invariant
                n == nums.len(),
                1 <= n <= 50,
                input_digits_valid(nums@),
                0 <= i <= n,
                c1 + c2 + c3 == i,
                c1 as nat == count_digit(nums@, 1, i as int),
                c2 as nat == count_digit(nums@, 2, i as int),
                c3 as nat == count_digit(nums@, 3, i as int),
            decreases n - i,
        {
            if nums[i] == 1 {
                c1 += 1;
            } else if nums[i] == 2 {
                c2 += 1;
            } else {
                c3 += 1;
            }
            i += 1;
        }
        let mut res = Vec::new();
        let mut j = 0usize;
        while j < c1
            invariant
                0 <= j <= c1,
                c1 + c2 + c3 == n,
                res@.len() == j,
                forall|k: int| 0 <= k < res@.len() ==> res@[k] == 1u8,
                count_digit(res@, 1, res@.len() as int) == j as nat,
                count_digit(res@, 2, res@.len() as int) == 0nat,
                count_digit(res@, 3, res@.len() as int) == 0nat,
            decreases c1 - j,
        {
            let ghost old_res = res@;
            res.push(1u8);
            proof {
                lemma_count_digit_push(old_res, 1u8, 1);
                lemma_count_digit_push(old_res, 1u8, 2);
                lemma_count_digit_push(old_res, 1u8, 3);
            }
            j += 1;
        }
        j = 0;
        while j < c2
            invariant
                0 <= j <= c2,
                c1 + c2 + c3 == n,
                res@.len() == c1 + j,
                forall|k: int| 0 <= k < c1 as int ==> res@[k] == 1u8,
                forall|k: int| c1 as int <= k < res@.len() ==> res@[k] == 2u8,
                count_digit(res@, 1, res@.len() as int) == c1 as nat,
                count_digit(res@, 2, res@.len() as int) == j as nat,
                count_digit(res@, 3, res@.len() as int) == 0nat,
            decreases c2 - j,
        {
            let ghost old_res = res@;
            res.push(2u8);
            proof {
                lemma_count_digit_push(old_res, 2u8, 1);
                lemma_count_digit_push(old_res, 2u8, 2);
                lemma_count_digit_push(old_res, 2u8, 3);
            }
            j += 1;
        }
        j = 0;
        while j < c3
            invariant
                0 <= j <= c3,
                c1 + c2 + c3 == n,
                res@.len() == c1 + c2 + j,
                forall|k: int| 0 <= k < c1 as int ==> res@[k] == 1u8,
                forall|k: int| c1 as int <= k < (c1 + c2) as int ==> res@[k] == 2u8,
                forall|k: int| (c1 + c2) as int <= k < res@.len() ==> res@[k] == 3u8,
                count_digit(res@, 1, res@.len() as int) == c1 as nat,
                count_digit(res@, 2, res@.len() as int) == c2 as nat,
                count_digit(res@, 3, res@.len() as int) == j as nat,
            decreases c3 - j,
        {
            let ghost old_res = res@;
            res.push(3u8);
            proof {
                lemma_count_digit_push(old_res, 3u8, 1);
                lemma_count_digit_push(old_res, 3u8, 2);
                lemma_count_digit_push(old_res, 3u8, 3);
            }
            j += 1;
        }
        res
    }
}

}
