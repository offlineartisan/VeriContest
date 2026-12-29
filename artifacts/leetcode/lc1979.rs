use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;

fn main() {}

verus! {

pub struct Solution;

proof fn lemma_gcd_step(a: int, b: int, d: int)
    requires
        a >= 1,
        b >= 1,
        d >= 1,
    ensures
        (a % d == 0 && b % d == 0) <==> (b % d == 0 && (a % b) % d == 0),
{
    lemma_fundamental_div_mod(a, b);
    let q = a / b;
    let r = a % b;
    if a % d == 0 && b % d == 0 {
        lemma_fundamental_div_mod(a, d);
        lemma_fundamental_div_mod(b, d);
        let qa = a / d;
        let qb = b / d;
        assert(r == (qa - q * qb) * d) by (nonlinear_arith)
            requires
                a == b * q + r,
                a == d * qa,
                b == d * qb,
        ;
        lemma_mod_multiples_basic(qa - q * qb, d);
    }
    if b % d == 0 && r % d == 0 {
        lemma_fundamental_div_mod(b, d);
        lemma_fundamental_div_mod(r, d);
        let qb = b / d;
        let qr = r / d;
        assert(a == (q * qb + qr) * d) by (nonlinear_arith)
            requires
                a == b * q + r,
                b == d * qb,
                r == d * qr,
        ;
        lemma_mod_multiples_basic(q * qb + qr, d);
    }
}

impl Solution {
    pub open spec fn min_spec(s: Seq<i32>, hi: int) -> int
        decreases hi
    {
        if hi <= 1 { s[0] as int }
        else {
            let rest = Self::min_spec(s, hi - 1);
            if (s[hi - 1] as int) < rest { s[hi - 1] as int } else { rest }
        }
    }

    pub open spec fn max_spec(s: Seq<i32>, hi: int) -> int
        decreases hi
    {
        if hi <= 1 { s[0] as int }
        else {
            let rest = Self::max_spec(s, hi - 1);
            if (s[hi - 1] as int) > rest { s[hi - 1] as int } else { rest }
        }
    }

    pub open spec fn divides(d: int, n: int) -> bool
        recommends d > 0
    {
        n % d == 0
    }

    pub fn find_gcd(nums: Vec<i32>) -> (res: i32)
        requires
            2 <= nums.len() <= 1000,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1000,
        ensures
            res >= 1,
            Self::divides(res as int, Self::min_spec(nums@, nums.len() as int)),
            Self::divides(res as int, Self::max_spec(nums@, nums.len() as int)),
            forall |d: int| 1 <= d <= 1000
                && Self::divides(d, Self::min_spec(nums@, nums.len() as int))
                && Self::divides(d, Self::max_spec(nums@, nums.len() as int))
                ==> d <= res as int,
    {
        let n = nums.len();
        let mut min_v = nums[0];
        let mut max_v = nums[0];
        let mut i: usize = 1;
        while i < n
            invariant
                n == nums.len(),
                2 <= n <= 1000,
                1 <= i <= n,
                forall |k: int| 0 <= k < nums.len() ==> 1 <= #[trigger] nums[k] <= 1000,
                1 <= min_v <= 1000,
                1 <= max_v <= 1000,
                min_v as int == Self::min_spec(nums@, i as int),
                max_v as int == Self::max_spec(nums@, i as int),
            decreases n - i,
        {
            if nums[i] < min_v {
                min_v = nums[i];
            }
            if nums[i] > max_v {
                max_v = nums[i];
            }
            i += 1;
        }
        let mut a = max_v;
        let mut b = min_v;
        let ghost m0 = min_v as int;
        let ghost big_m0 = max_v as int;
        while b > 0
            invariant
                1 <= a <= 1000,
                0 <= b <= 1000,
                forall |d: int| 1 <= d <= 1000 ==>
                    ((Self::divides(d, a as int) && Self::divides(d, b as int))
                     <==> (Self::divides(d, big_m0) && Self::divides(d, m0))),
            decreases b,
        {
            let temp = b;
            proof {
                assert forall |d: int| 1 <= d <= 1000 implies
                    ((Self::divides(d, temp as int) && Self::divides(d, (a % temp) as int))
                     <==> (Self::divides(d, big_m0) && Self::divides(d, m0))) by {
                    lemma_gcd_step(a as int, temp as int, d);
                }
            }
            b = a % b;
            a = temp;
        }
        proof {
            assert(Self::divides(a as int, a as int));
            assert(Self::divides(a as int, 0));
            assert forall |d: int| 1 <= d <= 1000
                && Self::divides(d, m0)
                && Self::divides(d, big_m0)
                implies d <= a as int by {
                assert(Self::divides(d, a as int));
                if d > a as int {
                    lemma_small_mod(a as nat, d as nat);
                }
            }
        }
        a
    }
}

}
