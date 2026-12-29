use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn is_prime(n: int) -> bool {
    2 <= n && forall|d: int| 2 <= d && d <= n / d ==> #[trigger] (n % d) != 0
}

pub open spec fn is_t_prime(x: int) -> bool {
    exists|p: int| 2 <= p && p * p == x && is_prime(p)
}

impl Solution {
    fn floor_sqrt(x: u64) -> (r: u64)
        requires
            1u64 <= x <= 1_000_000_000_000u64,
        ensures
            r <= 1_000_000u64,
            r * r <= x,
            x < (r + 1) * (r + 1),
    {
        let mut lo = 1u64;
        let mut hi = 1_000_001u64;
        while lo < hi
            invariant
                1u64 <= x <= 1_000_000_000_000u64,
                1u64 <= lo <= hi <= 1_000_001u64,
                (lo - 1) * (lo - 1) <= x,
                (x as int) < (hi as int) * (hi as int),
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            proof {
                assert((mid as int) * (mid as int) <= 1_000_000_000_000int) by (nonlinear_arith)
                    requires 1 <= mid <= 1_000_000u64;
            }
            if mid * mid <= x {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let r = lo - 1;
        r
    }

    fn is_prime_runtime(n: u64) -> (res: bool)
        requires
            n <= 1_000_000u64,
        ensures
            res == is_prime(n as int),
    {
        if n < 2 {
            return false;
        }
        let mut d = 2u64;
        while d <= n / d
            invariant
                2u64 <= n <= 1_000_000u64,
                2u64 <= d <= n + 1,
                forall|k: int| 2 <= k < d ==> #[trigger] ((n as int) % k) != 0,
            decreases n + 1 - d,
        {
            if n % d == 0 {
                assert(2 <= d as int && d as int <= (n as int) / (d as int));
                assert((n as int) % (d as int) == 0);
                return false;
            }
            d += 1;
        }
        proof {
            let qd: int = (n as int) / (d as int);
            let rd: int = (n as int) % (d as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n as int, d as int);
            vstd::arithmetic::div_mod::lemma_mod_bound(n as int, d as int);
            assert((n as int) == (d as int) * qd + rd && 0 <= rd < d as int);
            assert(d as int >= qd + 1);
            assert((d as int) * (d as int) > n as int) by (nonlinear_arith)
                requires
                    2 <= d as int,
                    d as int >= qd + 1,
                    (n as int) == (d as int) * qd + rd,
                    0 <= rd < d as int;
            assert forall|k: int| 2 <= k && k <= (n as int) / k implies #[trigger] ((n as int) % k) != 0 by {
                if k >= d as int {
                    let qk: int = (n as int) / k;
                    let rk: int = (n as int) % k;
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n as int, k);
                    vstd::arithmetic::div_mod::lemma_mod_bound(n as int, k);
                    assert((n as int) == k * qk + rk && 0 <= rk < k);
                    assert(k * k <= n as int) by (nonlinear_arith)
                        requires
                            2 <= k,
                            k <= qk,
                            (n as int) == k * qk + rk,
                            0 <= rk < k;
                    assert(k * k >= (d as int) * (d as int)) by (nonlinear_arith)
                        requires 2 <= d as int, d as int <= k;
                    assert(false);
                }
            }
        }
        true
    }

    pub fn classify_t_primes(nums: Vec<u64>) -> (res: Vec<bool>)
        requires
            1 <= nums.len() <= 100_000,
            forall|i: int| 0 <= i < nums.len() ==> 1u64 <= #[trigger] nums[i] <= 1_000_000_000_000u64,
        ensures
            res.len() == nums.len(),
            forall|i: int| 0 <= i < res.len() ==> #[trigger] res[i] == is_t_prime(nums[i] as int),
    {
        let mut res = Vec::new();
        let mut i = 0usize;
        while i < nums.len()
            invariant
                0 <= i <= nums.len(),
                res.len() == i,
                forall|k: int| 0 <= k < nums.len() ==> 1u64 <= #[trigger] nums[k] <= 1_000_000_000_000u64,
                forall|k: int| 0 <= k < i ==> #[trigger] res[k] == is_t_prime(nums[k] as int),
            decreases nums.len() - i,
        {
            let x = nums[i];
            let root = Self::floor_sqrt(x);
            let answer = if root * root == x {
                Self::is_prime_runtime(root)
            } else {
                false
            };
            proof {
                if answer {
                    assert(2 <= root as int && (root as int) * (root as int) == x as int && is_prime(root as int));
                } else {
                    assert forall|p: int| !(2 <= p && p * p == x as int && is_prime(p)) by {
                        if 2 <= p && p * p == x as int {
                            if root * root == x {
                                if p < root as int {
                                    assert(p * p < (root as int) * (root as int)) by (nonlinear_arith)
                                        requires 0 <= p, p < root as int;
                                } else if p > root as int {
                                    assert(p * p > (root as int) * (root as int)) by (nonlinear_arith)
                                        requires 0 <= root as int, (root as int) < p;
                                }
                                assert(p == root as int);
                            } else {
                                if p <= root as int {
                                    assert(p * p <= (root as int) * (root as int)) by (nonlinear_arith)
                                        requires 0 <= p, p <= root as int;
                                } else {
                                    assert(p >= root as int + 1);
                                    assert(p * p >= (root as int + 1) * (root as int + 1)) by (nonlinear_arith)
                                        requires 0 <= root as int, p >= root as int + 1;
                                }
                                assert(false);
                            }
                        }
                    }
                }
            }
            res.push(answer);
            i += 1;
        }
        res
    }
}

}
