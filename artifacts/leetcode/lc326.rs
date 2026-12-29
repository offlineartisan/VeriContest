use vstd::arithmetic::{logarithm::log, power::pow};
use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

proof fn lemma_pow3_step(e: nat)
    ensures
        pow(3, (e + 1) as nat) == 3 * pow(3, e),
{
    vstd::arithmetic::power::lemma_pow_adds(3, 1, e);
    vstd::arithmetic::power::lemma_pow1(3);
}

proof fn lemma_is_power_of_three_one()
    ensures
        Solution::spec_is_power_of_three(1) == true,
{
    vstd::arithmetic::logarithm::lemma_log0(3, 1);
    vstd::arithmetic::power::lemma_pow0(3);
}

proof fn lemma_is_power_of_three_div3(x: int)
    requires
        x > 1,
        x % 3 == 0,
    ensures
        Solution::spec_is_power_of_three(x) == Solution::spec_is_power_of_three(x / 3),
{
    assert(x >= 3);
    assert(x / 3 >= 1);
    vstd::arithmetic::logarithm::lemma_log_s(3, x);
    vstd::arithmetic::logarithm::lemma_log_nonnegative(3, x / 3);
    let e = log(3, x / 3) as nat;
    assert(log(3, x) as nat == e + 1);
    lemma_pow3_step(e);
}

proof fn lemma_is_power_of_three_not_div3(x: int)
    requires
        x > 1,
        x % 3 != 0,
    ensures
        Solution::spec_is_power_of_three(x) == false,
{
    if x < 3 {
        vstd::arithmetic::logarithm::lemma_log0(3, x);
        vstd::arithmetic::power::lemma_pow0(3);
    } else {
        vstd::arithmetic::logarithm::lemma_log_s(3, x);
        vstd::arithmetic::logarithm::lemma_log_nonnegative(3, x / 3);
        let e = log(3, x / 3) as nat;
        assert(log(3, x) as nat == e + 1);
        lemma_pow3_step(e);
        assert((3 * pow(3, e)) % 3 == 0);
    }
}

impl Solution {
    pub open spec fn spec_is_power_of_three(n: int) -> bool {
        if n <= 0 {
            false
        } else {
            pow(3, log(3, n) as nat) == n
        }
    }

    pub fn is_power_of_three(n: i32) -> (res: bool)
        requires
            -2_147_483_648 <= n <= 2_147_483_647,
        ensures
            res == Self::spec_is_power_of_three(n as int),
    {
        if n <= 0 {
            false
        } else {
            let mut x = n;
            while x > 1 && x % 3 == 0
                invariant
                    1 <= x <= n,
                    Self::spec_is_power_of_three(x as int) == Self::spec_is_power_of_three(n as int),
                decreases x,
            {
                proof {
                    lemma_is_power_of_three_div3(x as int);
                }
                x = x / 3;
            }
            proof {
                if x == 1 {
                    lemma_is_power_of_three_one();
                } else {
                    lemma_is_power_of_three_not_div3(x as int);
                }
            }
            x == 1
        }
    }
}

}
