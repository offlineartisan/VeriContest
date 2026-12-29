use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn ones_prefix(s: Seq<char>, n: int) -> int
        recommends
            0 <= n <= s.len(),
            forall |i: int| 0 <= i < s.len() ==> s[i] == '0' || s[i] == '1',
        decreases n,
    {
        if n <= 0 {
            0
        } else {
            Self::ones_prefix(s, n - 1) + if s[n - 1] == '1' { 1int } else { 0int }
        }
    }

    pub open spec fn inv_prefix(s: Seq<char>, n: int) -> int
        recommends
            0 <= n <= s.len(),
            forall |i: int| 0 <= i < s.len() ==> s[i] == '0' || s[i] == '1',
        decreases n,
    {
        if n <= 0 {
            0
        } else {
            Self::inv_prefix(s, n - 1)
                + if s[n - 1] == '0' { Self::ones_prefix(s, n - 1) } else { 0int }
        }
    }

    pub open spec fn answer_spec(s: Seq<char>) -> int {
        Self::inv_prefix(s, s.len() as int)
    }

    pub fn minimum_steps(s: String) -> (result: i64)
        requires
            1 <= s@.len() <= 100000,
            forall |i: int| 0 <= i < s@.len() ==> s@[i] == '0' || s@[i] == '1',
        ensures
            result as int == Self::answer_spec(s@),
    {
        let len = s.as_str().unicode_len();
        let mut i: usize = 0;
        let mut ones: i64 = 0;
        let mut steps: i64 = 0;

        while i < len
            invariant
                0 <= i <= len,
                len == s@.len(),
                1 <= len <= 100000,
                forall |k: int| 0 <= k < s@.len() ==> s@[k] == '0' || s@[k] == '1',
                0 <= ones <= i,
                0 <= steps <= (i as int) * (ones as int),
                ones as int == Self::ones_prefix(s@, i as int),
                steps as int == Self::inv_prefix(s@, i as int),
            decreases len - i,
        {
            let c = s.as_str().get_char(i);
            if c == '1' {
                proof {
                    let ii = i as int;
                    let oo = ones as int;
                    assert(ii * oo <= (ii + 1) * (oo + 1)) by (nonlinear_arith)
                        requires 0 <= ii, 0 <= oo;
                }
                ones = ones + 1;
            } else {
                proof {
                    let ii = i as int;
                    let oo = ones as int;
                    let st = steps as int;
                    assert(st + oo <= (ii + 1) * oo) by (nonlinear_arith)
                        requires
                            0 <= ii < 100000,
                            0 <= oo <= ii,
                            0 <= st <= ii * oo;
                    assert((ii + 1) * oo <= 100000 * 100000) by (nonlinear_arith)
                        requires
                            0 <= ii < 100000,
                            0 <= oo <= ii;
                }
                steps = steps + ones;
            }
            i = i + 1;
        }

        steps
    }
}

}
