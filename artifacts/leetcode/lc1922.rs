use vstd::arithmetic::power::pow;
use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

proof fn lemma_pow_mod_base(a: int, e: nat, m: int)
    requires
        m > 0,
    ensures
        pow(a % m, e) % m == pow(a, e) % m,
    decreases e,
{
    if e == 0 {
        vstd::arithmetic::power::lemma_pow0(a % m);
        vstd::arithmetic::power::lemma_pow0(a);
    } else {
        lemma_pow_mod_base(a, (e - 1) as nat, m);
        vstd::arithmetic::power::lemma_pow_adds(a % m, 1, (e - 1) as nat);
        vstd::arithmetic::power::lemma_pow_adds(a, 1, (e - 1) as nat);
        vstd::arithmetic::power::lemma_pow1(a % m);
        vstd::arithmetic::power::lemma_pow1(a);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop(a % m, pow(a % m, (e - 1) as nat), m);
        vstd::arithmetic::div_mod::lemma_mul_mod_noop(a, pow(a, (e - 1) as nat), m);
        vstd::arithmetic::div_mod::lemma_mod_twice(a, m);
    }
}

proof fn lemma_pow_square(b: int, e: nat)
    ensures
        pow(b * b, e) == pow(b, 2 * e),
    decreases e,
{
    if e == 0 {
        vstd::arithmetic::power::lemma_pow0(b * b);
        vstd::arithmetic::power::lemma_pow0(b);
    } else {
        lemma_pow_square(b, (e - 1) as nat);
        vstd::arithmetic::power::lemma_pow_adds(b * b, 1, (e - 1) as nat);
        vstd::arithmetic::power::lemma_pow1(b * b);
        vstd::arithmetic::power::lemma_pow_adds(b, 2, (2 * (e - 1)) as nat);
        vstd::arithmetic::power::lemma_pow_adds(b, 1, 1);
        vstd::arithmetic::power::lemma_pow1(b);
    }
}

proof fn lemma_pow2_64()
    ensures
        pow(2, 64) > u64::MAX as int,
{
    vstd::arithmetic::power::lemma_pow1(2);
    vstd::arithmetic::power::lemma_pow_adds(2, 1, 1);
    assert(pow(2, 2) == 4);
    vstd::arithmetic::power::lemma_pow_adds(2, 2, 2);
    assert(pow(2, 4) == 16);
    vstd::arithmetic::power::lemma_pow_adds(2, 4, 4);
    assert(pow(2, 8) == 256);
    vstd::arithmetic::power::lemma_pow_adds(2, 8, 8);
    assert(pow(2, 16) == 65536) by (nonlinear_arith)
        requires
            pow(2, 8) == 256,
            pow(2, 16) == pow(2, 8) * pow(2, 8),
    ;
    vstd::arithmetic::power::lemma_pow_adds(2, 16, 16);
    assert(pow(2, 32) == 4294967296) by (nonlinear_arith)
        requires
            pow(2, 16) == 65536,
            pow(2, 32) == pow(2, 16) * pow(2, 16),
    ;
    vstd::arithmetic::power::lemma_pow_adds(2, 32, 32);
    assert(pow(2, 64) > u64::MAX as int) by (nonlinear_arith)
        requires
            pow(2, 32) == 4294967296,
            pow(2, 64) == pow(2, 32) * pow(2, 32),
    ;
}

proof fn lemma_count_good_inner(n: nat)
    ensures
        Solution::count_good_numbers_spec_inner(n) as int
            == pow(20, (n / 2) as nat) * (if n % 2 == 1 { 5int } else { 1int }),
    decreases n,
{
    if n == 0 {
        vstd::arithmetic::power::lemma_pow0(20);
    } else if n % 2 == 1 {
        lemma_count_good_inner((n - 1) as nat);
    } else {
        lemma_count_good_inner((n - 1) as nat);
        let k = (n / 2) as nat;
        assert(((n - 1) / 2) as nat == (k - 1) as nat);
        vstd::arithmetic::power::lemma_pow_adds(20, 1, (k - 1) as nat);
        vstd::arithmetic::power::lemma_pow1(20);
        assert(4 * (pow(20, (k - 1) as nat) * 5) == 20 * pow(20, (k - 1) as nat)) by (nonlinear_arith);
    }
}

impl Solution {
    pub const M: u64 = 1_000_000_007;

    pub open spec fn count_good_numbers_spec_inner(n: nat) -> nat
        decreases n,
    {
        if n == 0 {
            1
        } else if n % 2 == 1 {
            5 * Self::count_good_numbers_spec_inner((n - 1) as nat)
        } else {
            4 * Self::count_good_numbers_spec_inner((n - 1) as nat)
        }
    }

    pub open spec fn count_good_numbers_spec(n: nat) -> nat {
        Self::count_good_numbers_spec_inner(n) % Self::M as nat
    }

    fn mod_pow(base: u64, exp: u64, modulus: u64) -> (res: u64)
        requires
            0 < modulus <= u32::MAX + 1,
        ensures
            res == (pow(base as int, exp as nat) % modulus as int) as u64,
    {
        if modulus == 1 {
            proof {
                assert(pow(base as int, exp as nat) % 1 == 0);
            }
            return 0
        }
        let mut result = 1;
        let mut base_pow = base % modulus;
        let mut i: u64 = 0;
        let mut mut_exp = exp;
        proof {
            lemma_pow2_64();
            lemma_pow_mod_base(base as int, exp as nat, modulus as int);
        }
        while mut_exp > 0
            invariant
                1 < modulus <= u32::MAX + 1,
                result < modulus,
                base_pow < modulus,
                0 <= i <= 64,
                mut_exp < pow(2, (64 - i) as nat),
                ((result as int) * pow(base_pow as int, mut_exp as nat)) % (modulus as int)
                    == pow(base as int, exp as nat) % (modulus as int),
            decreases mut_exp,
        {
            proof {
                let m = modulus as int;
                let r = result as int;
                let b = base_pow as int;
                let e = mut_exp as nat;
                let e2 = (e / 2) as nat;
                assert(r * b <= (u32::MAX as int) * (u32::MAX as int)) by (nonlinear_arith)
                    requires
                        0 <= r <= u32::MAX,
                        0 <= b <= u32::MAX,
                ;
                assert(b * b <= (u32::MAX as int) * (u32::MAX as int)) by (nonlinear_arith)
                    requires
                        0 <= b <= u32::MAX,
                ;
                lemma_pow_square(b, e2);
                lemma_pow_mod_base(b * b, e2, m);
                if e % 2 != 0 {
                    vstd::arithmetic::power::lemma_pow_adds(b, 1, (2 * e2) as nat);
                    vstd::arithmetic::power::lemma_pow1(b);
                    assert(r * (b * pow(b * b, e2)) == (r * b) * pow(b * b, e2)) by (nonlinear_arith);
                    vstd::arithmetic::div_mod::lemma_mul_mod_noop(r * b, pow(b * b, e2), m);
                    vstd::arithmetic::div_mod::lemma_mul_mod_noop((r * b) % m, pow((b * b) % m, e2), m);
                    vstd::arithmetic::div_mod::lemma_mod_twice(r * b, m);
                } else {
                    vstd::arithmetic::div_mod::lemma_mul_mod_noop(r, pow(b * b, e2), m);
                    vstd::arithmetic::div_mod::lemma_mul_mod_noop(r, pow((b * b) % m, e2), m);
                }
                assert((mut_exp >> 1u64) == mut_exp / 2) by (bit_vector);
                if i == 64 {
                    vstd::arithmetic::power::lemma_pow0(2);
                    assert(false);
                }
                vstd::arithmetic::power::lemma_pow_adds(2, 1, (64 - i - 1) as nat);
                vstd::arithmetic::power::lemma_pow1(2);
            }
            if mut_exp % 2 != 0 {
                result = result * base_pow % modulus;
            }
            base_pow = base_pow * base_pow % modulus;
            mut_exp >>= 1;
            i += 1;
        }
        proof {
            vstd::arithmetic::power::lemma_pow0(base_pow as int);
            vstd::arithmetic::div_mod::lemma_small_mod(result as nat, modulus as nat);
        }
        result
    }

    pub fn count_good_numbers(n: i64) -> (res: i32)
        requires
            1 <= n <= pow(10, 15),
        ensures
            res == Self::count_good_numbers_spec(n as nat) as i32,
    {
        proof {
            lemma_count_good_inner(n as nat);
            let p = pow(20, (n as nat / 2) as nat);
            let f = if n % 2 == 1 { 5int } else { 1int };
            let m = Self::M as int;
            vstd::arithmetic::div_mod::lemma_mul_mod_noop(p, f, m);
            vstd::arithmetic::div_mod::lemma_mul_mod_noop(p % m, f, m);
            vstd::arithmetic::div_mod::lemma_mod_twice(p, m);
            vstd::arithmetic::power::lemma_pow_positive(20, (n as nat / 2) as nat);
        }
        ((Self::mod_pow(4 * 5, n as u64 / 2, Self::M) * if n % 2 == 1 {
            5
        } else {
            1
        }) % Self::M) as i32
    }
}

}
