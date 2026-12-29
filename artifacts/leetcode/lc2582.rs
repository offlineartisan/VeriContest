use vstd::arithmetic::div_mod::{
    lemma_mod_bound, lemma_mod_decreases, lemma_mod_equivalence, lemma_mod_is_zero,
    lemma_mod_multiples_basic, lemma_mod_multiples_vanish, lemma_mod_twice,
};
use vstd::arithmetic::logarithm::{lemma_log0, lemma_log_is_ordered, lemma_log_pow, log};
use vstd::arithmetic::mul::{
    lemma_mul_by_zero_is_zero, lemma_mul_increases, lemma_mul_is_distributive_add_other_way,
};
use vstd::arithmetic::power::pow;
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2, pow2};
use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn pass_the_pillow_spec_inner(n: nat, time: nat, pos: nat, dir: bool) -> nat
        decreases time,
    {
        if time == 0 {
            pos
        } else {
            let dir = if pos == 1 {
                true
            } else if pos == n {
                false
            } else {
                dir
            };
            Self::pass_the_pillow_spec_inner(
                n,
                (time - 1) as nat,
                (pos + if dir {
                    1
                } else {
                    -1
                }) as nat,
                dir,
            )
        }
    }

    pub open spec fn pass_the_pillow_spec(n: nat, time: nat) -> nat {
        Self::pass_the_pillow_spec_inner(n, time, 1, true)
    }

    proof fn lemma_pass_inner(n: nat, time: nat, p: nat, pos: nat, dir: bool)
        requires
            n >= 2,
            p < 2 * n - 2,
            pos == if p < n { p + 1 } else { (2 * n - p - 1) as nat },
            0 < p < n - 1 ==> dir == true,
            n - 1 < p < 2 * n - 2 ==> dir == false,
        ensures
            ({
                let m = (2 * n - 2) as nat;
                let t = (p + time) % m;
                Self::pass_the_pillow_spec_inner(n, time, pos, dir)
                    == if t < n { t + 1 } else { (2 * n - t - 1) as nat }
            }),
        decreases time,
    {
        let m = (2 * n - 2) as nat;
        if time == 0 {
            assert((p + 0) % m == p) by(nonlinear_arith)
                requires p < m, m > 0;
        } else {
            let next_dir = if pos == 1 {
                true
            } else if pos == n {
                false
            } else {
                dir
            };
            let next_pos = (pos + if next_dir { 1int } else { -1int }) as nat;
            let next_p = if p + 1 < m { (p + 1) as nat } else { 0nat };
            assert(next_p == (p + 1) % m) by(nonlinear_arith)
                requires
                    m > 0,
                    p < m,
                    next_p == if p + 1 < m { p + 1 } else { 0 };
            assert((next_p + (time - 1) as nat) % m == (p + time) % m) by(nonlinear_arith)
                requires
                    m > 0,
                    p < m,
                    time >= 1,
                    next_p == (p + 1) % m;
            Self::lemma_pass_inner(n, (time - 1) as nat, next_p, next_pos, next_dir);
        }
    }

    pub fn pass_the_pillow(n: i32, time: i32) -> (res: i32)
        requires
            2 <= n <= 1000,
            1 <= time <= 1000,
        ensures
            res == Self::pass_the_pillow_spec(n as nat, time as nat) as i32,
    {
        proof {
            Self::lemma_pass_inner(n as nat, time as nat, 0, 1, true);
        }
        let m = 2 * n - 2;
        let t = time % m;
        if t < n {
            t + 1
        } else {
            2 * n - t - 1
        }
    }
}

}
