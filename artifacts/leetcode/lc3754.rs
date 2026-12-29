use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn concat_non_zero_acc(m: int, place: int, acc: int) -> int
        decreases m,
    {
        if m <= 0 {
            acc
        } else {
            let d = m % 10;
            if d == 0 {
                Self::concat_non_zero_acc(m / 10, place, acc)
            } else {
                Self::concat_non_zero_acc(m / 10, place * 10, acc + d * place)
            }
        }
    }

    pub open spec fn sum_non_zero_acc(m: int, acc: int) -> int
        decreases m,
    {
        if m <= 0 {
            acc
        } else {
            let d = m % 10;
            if d == 0 {
                Self::sum_non_zero_acc(m / 10, acc)
            } else {
                Self::sum_non_zero_acc(m / 10, acc + d)
            }
        }
    }

    pub open spec fn concat_non_zero(n: int) -> int {
        Self::concat_non_zero_acc(n, 1, 0)
    }

    pub open spec fn sum_non_zero(n: int) -> int {
        Self::sum_non_zero_acc(n, 0)
    }

    pub fn sum_and_multiply(n: i32) -> (res: i64)
        requires
            0 <= n <= 1_000_000_000,
        ensures
            res as int == Self::concat_non_zero(n as int) * Self::sum_non_zero(n as int),
    {
        let mut m: i64 = n as i64;
        let mut place: i64 = 1;
        let mut x: i64 = 0;
        let mut sum: i64 = 0;

        while m > 0
            invariant
                0 <= n <= 1_000_000_000,
                0 <= m <= n,
                1 <= place,
                m > 0 ==> place <= n,
                0 <= x <= n,
                0 <= sum <= x,
                (x as int) + (m as int) * (place as int) <= n as int,
                Self::concat_non_zero_acc(m as int, place as int, x as int) == Self::concat_non_zero(n as int),
                Self::sum_non_zero_acc(m as int, sum as int) == Self::sum_non_zero(n as int),
            decreases m,
        {
            let digit: i64 = m % 10;
            proof {
                let q = (m / 10) as int;
                assert((m as int) == 10 * q + (digit as int));
                if digit == 0 {
                    assert((x as int) + q * (place as int) <= (x as int) + (m as int) * (place as int)) by (nonlinear_arith)
                        requires q >= 0, place >= 1, m as int == 10 * q;
                } else {
                    assert((digit as int) * (place as int) <= 9 * (n as int)) by (nonlinear_arith)
                        requires 1 <= digit <= 9, 1 <= place <= n;
                    assert((x as int) + (digit as int) * (place as int) + q * ((place as int) * 10) == (x as int) + (m as int) * (place as int)) by (nonlinear_arith)
                        requires m as int == 10 * q + digit as int;
                    assert(q * ((place as int) * 10) >= 0) by (nonlinear_arith)
                        requires q >= 0, place >= 1;
                    assert((digit as int) <= (digit as int) * (place as int)) by (nonlinear_arith)
                        requires 1 <= digit <= 9, place >= 1;
                }
            }
            if digit != 0 {
                x = x + digit * place;
                place = place * 10;
                sum = sum + digit;
            }
            m = m / 10;
            proof {
                if m > 0 {
                    assert((place as int) <= (m as int) * (place as int)) by (nonlinear_arith)
                        requires m >= 1, place >= 1;
                }
            }
        }

        proof {
            assert(0 <= (x as int) * (sum as int) <= 1_000_000_000_000_000_000) by (nonlinear_arith)
                requires 0 <= x <= 1_000_000_000, 0 <= sum <= 1_000_000_000;
        }
        x * sum
    }
}

}
