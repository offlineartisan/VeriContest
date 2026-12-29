use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn ceil_div(n: int, a: int) -> int {
    (n + a - 1) / a
}

impl Solution {
    pub fn min_flagstones(n: u64, m: u64, a: u64) -> (result: u64)
        requires
            1 <= n <= 1_000_000_000,
            1 <= m <= 1_000_000_000,
            1 <= a <= 1_000_000_000,
        ensures
            result as int == ceil_div(n as int, a as int) * ceil_div(m as int, a as int),
    {
        let rows = (n + a - 1) / a;
        let cols = (m + a - 1) / a;
        proof {
            assert((n as int + a as int - 1) / (a as int) <= n as int) by (nonlinear_arith)
                requires
                    1 <= n as int <= 1_000_000_000,
                    1 <= a as int <= 1_000_000_000;
            assert((m as int + a as int - 1) / (a as int) <= m as int) by (nonlinear_arith)
                requires
                    1 <= m as int <= 1_000_000_000,
                    1 <= a as int <= 1_000_000_000;
            assert(rows as int * cols as int <= u64::MAX as int) by (nonlinear_arith)
                requires
                    0 <= rows as int <= 1_000_000_000,
                    0 <= cols as int <= 1_000_000_000;
        }
        rows * cols
    }
}

}
