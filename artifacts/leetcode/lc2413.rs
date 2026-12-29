use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub fn smallest_even_multiple(n: i32) -> (result: i32)
        requires
            1 <= n <= 150,
        ensures
            result > 0,
            result as int % 2 == 0,
            result as int % (n as int) == 0,
            forall|m: int| m > 0 && m % 2 == 0 && #[trigger] (m % (n as int)) == 0 ==> result as int <= m,
    {
        if n % 2 == 0 {
            proof {
                assert((n as int) % (n as int) == 0) by(nonlinear_arith)
                    requires n >= 1;
                assert forall|m: int| m > 0 && m % 2 == 0 && #[trigger] (m % (n as int)) == 0 implies n as int <= m by {
                    if m < n as int {
                        assert(m % (n as int) == m) by(nonlinear_arith)
                            requires 0 < m < n as int;
                    }
                };
            }
            n
        } else {
            proof {
                assert(((n * 2) as int) % (n as int) == 0) by(nonlinear_arith)
                    requires 1 <= n <= 150;
                assert forall|m: int| m > 0 && m % 2 == 0 && #[trigger] (m % (n as int)) == 0 implies (n * 2) as int <= m by {
                    let q = m / (n as int);
                    assert(m == q * (n as int) + m % (n as int)) by(nonlinear_arith)
                        requires q == m / (n as int), n >= 1;
                    assert(q >= 1) by(nonlinear_arith)
                        requires m == q * (n as int), m > 0, n >= 1;
                    if q == 1 {
                        assert(m == n as int) by(nonlinear_arith)
                            requires m == q * (n as int), q == 1;
                    }
                    assert(q >= 2);
                    assert(m >= 2 * (n as int)) by(nonlinear_arith)
                        requires m == q * (n as int), q >= 2, n >= 1;
                };
            }
            n * 2
        }
    }
}

}
