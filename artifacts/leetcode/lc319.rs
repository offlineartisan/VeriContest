use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub fn bulb_switch(n: i32) -> (res: i32)
        requires
            0 <= n <= 1_000_000_000,
        ensures
            res >= 0,
            res * res <= n,
            (res + 1) * (res + 1) > n,
    {
        let mut i: i32 = 0;
        loop
            invariant
                0 <= n <= 1_000_000_000,
                0 <= i <= 31623,
                (i as int) * (i as int) <= n as int,
            ensures
                (i as int + 1) * (i as int + 1) > n as int,
            decreases 31623 - i,
        {
            assert(0 <= (i as int + 1) * (i as int + 1) <= 31624int * 31624int) by (nonlinear_arith)
                requires
                    0 <= i <= 31623,
            ;
            if (i as i64 + 1) * (i as i64 + 1) > n as i64 {
                break;
            }
            assert(i < 31623) by (nonlinear_arith)
                requires
                    0 <= i,
                    (i as int + 1) * (i as int + 1) <= n as int,
                    n <= 1_000_000_000,
            ;
            i += 1;
        }
        i
    }
}

}
