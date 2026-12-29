use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_div_decreases;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn digit_sum_base(n: nat, k: nat) -> nat
    decreases n
    when k >= 2
    via digit_sum_base_decreases
{
    if n == 0 {
        0
    } else {
        (n % k) + digit_sum_base(n / k, k)
    }
}

#[via_fn]
proof fn digit_sum_base_decreases(n: nat, k: nat) {
    if n > 0 && k >= 2 {
        lemma_div_decreases(n as int, k as int);
    }
}

proof fn lemma_digit_sum_bound(n: nat, k: nat)
    requires
        k >= 2,
    ensures
        digit_sum_base(n, k) <= n,
    decreases n,
{
    if n > 0 {
        lemma_div_decreases(n as int, k as int);
        lemma_digit_sum_bound(n / k, k);
        assert(n == (n / k) * k + (n % k)) by (nonlinear_arith)
            requires k >= 2;
        assert((n / k) * k >= 2 * (n / k)) by (nonlinear_arith)
            requires k >= 2;
    }
}

impl Solution {
    pub fn sum_base(n: i32, k: i32) -> (result: i32)
        requires
            1 <= n <= 100,
            2 <= k <= 10,
        ensures
            result == digit_sum_base(n as nat, k as nat) as i32,
    {
        proof {
            lemma_digit_sum_bound(n as nat, k as nat);
        }
        let mut sum: i32 = 0;
        let mut cur: i32 = n;
        while cur > 0
            invariant
                0 <= cur <= n,
                1 <= n <= 100,
                2 <= k <= 10,
                0 <= sum,
                sum as nat + digit_sum_base(cur as nat, k as nat) == digit_sum_base(n as nat, k as nat),
                digit_sum_base(n as nat, k as nat) <= n as nat,
            decreases cur,
        {
            proof {
                lemma_div_decreases(cur as int, k as int);
            }
            sum = sum + cur % k;
            cur = cur / k;
        }
        sum
    }
}

}
