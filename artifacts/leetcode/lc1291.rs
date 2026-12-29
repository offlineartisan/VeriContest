use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

spec fn in_candidates(x: int) -> bool {
    x == 12 || x == 23 || x == 34 || x == 45 || x == 56 || x == 67 || x == 78 || x == 89 ||
    x == 123 || x == 234 || x == 345 || x == 456 || x == 567 || x == 678 || x == 789 ||
    x == 1234 || x == 2345 || x == 3456 || x == 4567 || x == 5678 || x == 6789 ||
    x == 12345 || x == 23456 || x == 34567 || x == 45678 || x == 56789 ||
    x == 123456 || x == 234567 || x == 345678 || x == 456789 ||
    x == 1234567 || x == 2345678 || x == 3456789 ||
    x == 12345678 || x == 23456789 ||
    x == 123456789
}

spec fn in_all_seq(x: int) -> bool {
    (1 <= x && x <= 9) || in_candidates(x)
}

proof fn lemma_seq_digits_exhaustive(x: int)
    requires
        Solution::is_sequential_digits(x),
    ensures
        in_all_seq(x),
    decreases x,
{
    if x >= 10 {
        let last = x % 10;
        let rest = x / 10;
        lemma_seq_digits_exhaustive(rest);
        assert(x == rest * 10 + last);
    }
}

proof fn lemma_candidates_are_seq()
    ensures
        forall|x: int| in_candidates(x) ==> Solution::is_sequential_digits(x),
{
    reveal_with_fuel(Solution::is_sequential_digits, 10);
}

impl Solution {
    pub closed spec fn is_sequential_digits(n: int) -> bool
        decreases n
    {
        if n < 10 {
            1 <= n && n <= 9
        } else {
            let last = n % 10;
            let rest = n / 10;
            let prev = rest % 10;
            2 <= last && last <= 9 && prev == last - 1 && Self::is_sequential_digits(rest)
        }
    }

    pub fn sequential_digits(low: i32, high: i32) -> (result: Vec<i32>)
        requires
            10 <= low <= high <= 1000000000,
        ensures
            forall|i: int| 0 <= i < result.len() ==> low <= #[trigger] result[i] <= high,
            forall|i: int| 0 <= i < result.len() ==> Self::is_sequential_digits(#[trigger] result[i] as int),
            forall|i: int, j: int| 0 <= i < j < result.len() ==> #[trigger] result[i] < #[trigger] result[j],
            forall|x: int| (low <= x <= high && Self::is_sequential_digits(x)) ==> exists|k: int| 0 <= k < result.len() && #[trigger] result[k] == x as i32,
    {
        let candidates = [
            12i32, 23, 34, 45, 56, 67, 78, 89,
            123, 234, 345, 456, 567, 678, 789,
            1234, 2345, 3456, 4567, 5678, 6789,
            12345, 23456, 34567, 45678, 56789,
            123456, 234567, 345678, 456789,
            1234567, 2345678, 3456789,
            12345678, 23456789,
            123456789,
        ];

        proof {
            lemma_candidates_are_seq();
            assert(candidates@.len() == 36);
            assert forall|a: int, b: int| 0 <= a < b < 36 implies candidates@[a] < candidates@[b] by {};
            assert forall|idx: int| 0 <= idx < 36 implies in_candidates(candidates@[idx] as int) by {};
            assert forall|x: int| in_candidates(x) implies exists|idx: int| 0 <= idx < 36 && candidates@[idx] as int == x by {
                if x == 12 { assert(candidates@[0] == 12); }
                else if x == 23 { assert(candidates@[1] == 23); }
                else if x == 34 { assert(candidates@[2] == 34); }
                else if x == 45 { assert(candidates@[3] == 45); }
                else if x == 56 { assert(candidates@[4] == 56); }
                else if x == 67 { assert(candidates@[5] == 67); }
                else if x == 78 { assert(candidates@[6] == 78); }
                else if x == 89 { assert(candidates@[7] == 89); }
                else if x == 123 { assert(candidates@[8] == 123); }
                else if x == 234 { assert(candidates@[9] == 234); }
                else if x == 345 { assert(candidates@[10] == 345); }
                else if x == 456 { assert(candidates@[11] == 456); }
                else if x == 567 { assert(candidates@[12] == 567); }
                else if x == 678 { assert(candidates@[13] == 678); }
                else if x == 789 { assert(candidates@[14] == 789); }
                else if x == 1234 { assert(candidates@[15] == 1234); }
                else if x == 2345 { assert(candidates@[16] == 2345); }
                else if x == 3456 { assert(candidates@[17] == 3456); }
                else if x == 4567 { assert(candidates@[18] == 4567); }
                else if x == 5678 { assert(candidates@[19] == 5678); }
                else if x == 6789 { assert(candidates@[20] == 6789); }
                else if x == 12345 { assert(candidates@[21] == 12345); }
                else if x == 23456 { assert(candidates@[22] == 23456); }
                else if x == 34567 { assert(candidates@[23] == 34567); }
                else if x == 45678 { assert(candidates@[24] == 45678); }
                else if x == 56789 { assert(candidates@[25] == 56789); }
                else if x == 123456 { assert(candidates@[26] == 123456); }
                else if x == 234567 { assert(candidates@[27] == 234567); }
                else if x == 345678 { assert(candidates@[28] == 345678); }
                else if x == 456789 { assert(candidates@[29] == 456789); }
                else if x == 1234567 { assert(candidates@[30] == 1234567); }
                else if x == 2345678 { assert(candidates@[31] == 2345678); }
                else if x == 3456789 { assert(candidates@[32] == 3456789); }
                else if x == 12345678 { assert(candidates@[33] == 12345678); }
                else if x == 23456789 { assert(candidates@[34] == 23456789); }
                else if x == 123456789 { assert(candidates@[35] == 123456789); }
            };
        }

        let mut result: Vec<i32> = Vec::new();
        let mut i = 0;
        while i < candidates.len()
            invariant
                0 <= i <= 36,
                candidates@.len() == 36,
                forall|a: int, b: int| 0 <= a < b < 36 ==> candidates@[a] < candidates@[b],
                forall|idx: int| 0 <= idx < 36 ==> in_candidates(candidates@[idx] as int),
                forall|x: int| in_candidates(x) ==> Self::is_sequential_digits(x),
                forall|x: int| in_candidates(x) ==> exists|idx: int| 0 <= idx < 36 && candidates@[idx] as int == x,
                forall|j: int| 0 <= j < result.len() ==> low <= #[trigger] result[j] <= high,
                forall|j: int| 0 <= j < result.len() ==> Self::is_sequential_digits(#[trigger] result[j] as int),
                forall|a: int, b: int| 0 <= a < b < result.len() ==> #[trigger] result[a] < #[trigger] result[b],
                forall|j: int| 0 <= j < result.len() && i < 36 ==> #[trigger] result[j] < candidates@[i as int],
                forall|c: int| 0 <= c < i && low <= #[trigger] candidates@[c] <= high ==> exists|k: int| 0 <= k < result.len() && result[k] == candidates@[c],
            decreases 36 - i,
        {
            let x = candidates[i];
            if low <= x && x <= high {
                let ghost prev_res = result@;
                result.push(x);
                proof {
                    assert forall|c: int| 0 <= c < i + 1 && low <= #[trigger] candidates@[c] <= high implies exists|k: int| 0 <= k < result@.len() && result@[k] == candidates@[c] by {
                        if c == i as int {
                            assert(result@[result@.len() - 1] == candidates@[c]);
                        } else {
                            let k = choose|k: int| 0 <= k < prev_res.len() && prev_res[k] == candidates@[c];
                            assert(result@[k] == candidates@[c]);
                        }
                    };
                }
            }
            i += 1;
        }
        proof {
            assert forall|x: int| (low <= x <= high && Self::is_sequential_digits(x)) implies exists|k: int| 0 <= k < result@.len() && #[trigger] result@[k] == x as i32 by {
                lemma_seq_digits_exhaustive(x);
                assert(in_candidates(x));
                let c = choose|idx: int| 0 <= idx < 36 && candidates@[idx] as int == x;
                let k = choose|k: int| 0 <= k < result@.len() && result@[k] == candidates@[c];
                assert(result@[k] == x as i32);
            };
        }
        result
    }
}

}
