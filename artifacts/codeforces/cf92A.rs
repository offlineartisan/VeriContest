use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn round_sum(n: int) -> int { n * (n + 1) / 2 }

pub open spec fn after_full_rounds(n: int, m: int) -> int {
    if round_sum(n) > 0 { m % round_sum(n) } else { m }
}

pub open spec fn final_remainder(n: int, rem: int, walrus: int) -> int
    decreases (n + 1) - walrus,
{
    if walrus < 1 || walrus > n || rem < walrus {
        rem
    } else {
        final_remainder(n, rem - walrus, walrus + 1)
    }
}

impl Solution {
    pub fn presenter_chips(n: u32, m: u32) -> (result: u32)
        requires
            1 <= n <= 50,
            1 <= m <= 10000,
        ensures
            result as int == final_remainder(n as int, after_full_rounds(n as int, m as int), 1),
            result < n,
    {
        assert((n as int) * ((n as int) + 1) <= 50 * 51) by (nonlinear_arith)
            requires
                1 <= n <= 50,
        ;
        let r_sum: u32 = n * (n + 1) / 2;
        assert(r_sum >= 1 && r_sum as int == round_sum(n as int)) by (nonlinear_arith)
            requires
                1 <= n <= 50,
                r_sum == n * (n + 1) / 2,
        ;
        let mut remaining: u32 = m % r_sum;
        let mut walrus: u32 = 1;
        while walrus <= n && remaining >= walrus
            invariant
                1 <= n <= 50,
                r_sum as int == round_sum(n as int),
                r_sum >= 1,
                1 <= walrus <= n + 1,
                final_remainder(n as int, remaining as int, walrus as int)
                    == final_remainder(n as int, after_full_rounds(n as int, m as int), 1),
                (remaining as int) + ((walrus as int) - 1) * (walrus as int) / 2 < r_sum as int,
            decreases (n + 1) - walrus,
        {
            proof {
                assert(((walrus as int) - 1) * (walrus as int) / 2 + (walrus as int)
                    == (walrus as int) * ((walrus as int) + 1) / 2) by (nonlinear_arith)
                    requires
                        walrus >= 1,
                ;
            }
            remaining = remaining - walrus;
            walrus = walrus + 1;
        }
        proof {
            if walrus > n {
                assert(walrus == n + 1);
                assert(((walrus as int) - 1) * (walrus as int) / 2 == r_sum as int);
                assert(false);
            }
        }
        remaining
    }
}

}
