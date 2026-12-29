use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn divides(n: int, d: int) -> bool {
    1 <= d && n % d == 0
}

pub open spec fn has_factor_below(n: int, bound: int) -> bool
    recommends
        2 <= bound,
{
    exists|d: int| 2 <= d < bound && #[trigger] divides(n, d)
}

pub open spec fn least_divisor(n: int, d: int) -> bool {
    &&& 2 <= d <= n
    &&& divides(n, d)
    &&& forall|e: int| 2 <= e < d && #[trigger] divides(n, e) ==> false
}

pub open spec fn is_prime(n: int) -> bool {
    2 <= n && forall|d: int| 2 <= d < n && #[trigger] divides(n, d) ==> false
}

pub open spec fn smallest_divisor_from(n: int, d: int) -> int
    recommends
        2 <= d <= n,
    decreases n - d,
{
    if d >= n {
        n
    } else if n % d == 0 {
        d
    } else {
        smallest_divisor_from(n, d + 1)
    }
}

pub open spec fn smallest_prime_divisor(n: int) -> int
    recommends
        2 <= n,
{
    smallest_divisor_from(n, 2)
}

pub open spec fn omega(n: int) -> int
    recommends
        1 <= n,
    decreases n,
{
    if n <= 1 {
        0
    } else {
        let q = n / smallest_prime_divisor(n);
        if q >= n {
            1
        } else if q <= 1 {
            1
        } else {
            1 + omega(q)
        }
    }
}

pub open spec fn omega_prefix(n: int) -> int
    recommends
        0 <= n,
    decreases n,
{
    if n <= 1 {
        0
    } else {
        omega_prefix(n - 1) + omega(n)
    }
}

pub open spec fn omega_interval_sum(lo: int, hi: int) -> int
    recommends
        0 <= lo <= hi,
    decreases hi - lo,
{
    if hi <= lo {
        0
    } else {
        omega_interval_sum(lo, hi - 1) + omega(hi)
    }
}

proof fn lemma_smallest_divisor_from_eq(n: int, lo: int, d: int)
    requires
        2 <= lo <= d <= n,
        divides(n, d),
        forall|e: int| lo <= e < d ==> !#[trigger] divides(n, e),
    ensures
        smallest_divisor_from(n, lo) == d,
    decreases d - lo,
{
    if lo == d {
    } else {
        assert(!divides(n, lo));
        lemma_smallest_divisor_from_eq(n, lo + 1, d);
    }
}

proof fn lemma_between_multiples(j: int, i: int, x: int)
    requires
        i >= 2,
        j >= 0,
        j % i == 0,
        j < x < j + i,
    ensures
        !divides(x, i),
{
    lemma_fundamental_div_mod(j, i);
    let q = j / i;
    let r = x - j;
    assert(0 < r < i);
    assert(x == i * q + r);
    lemma_mod_multiples_vanish(q, r, i);
    lemma_small_mod(r as nat, i as nat);
}

proof fn lemma_omega_interval_diff(lo: int, hi: int)
    requires
        1 <= lo <= hi,
    ensures
        omega_interval_sum(lo, hi) == omega_prefix(hi) - omega_prefix(lo),
    decreases hi - lo,
{
    if hi == lo {
    } else {
        lemma_omega_interval_diff(lo, hi - 1);
    }
}

proof fn lemma_omega_bounds(n: int)
    requires
        1 <= n,
    ensures
        0 <= omega(n) <= n,
    decreases n,
{
    if n > 1 {
        let d = smallest_prime_divisor(n);
        let q = n / d;
        if q < n && q > 1 {
            lemma_omega_bounds(q);
        }
    }
}

proof fn lemma_omega_prefix_mono(lo: int, hi: int)
    requires
        0 <= lo <= hi,
    ensures
        omega_prefix(lo) <= omega_prefix(hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_omega_prefix_mono(lo, hi - 1);
        lemma_omega_bounds(hi);
    }
}

impl Solution {
    pub fn max_scores_for_games(queries: Vec<(i32, i32)>) -> (res: Vec<u64>)
        requires
            1 <= queries.len() <= 1_000_000,
            forall|k: int|
                0 <= k < queries.len() ==> {
                    let (a, b) = #[trigger] queries[k];
                    1 <= b <= a <= 5_000_000
                },
        ensures
            res.len() == queries.len(),
            forall|k: int|
                0 <= k < res.len() ==> #[trigger] res[k] as int == omega_interval_sum(
                    queries[k].1 as int,
                    queries[k].0 as int,
                ),
    {
        let mut spf: Vec<usize> = Vec::new();
        let mut i: usize = 0;
        while i <= 5_000_000usize
            invariant
                0 <= i <= 5_000_001,
                spf.len() == i,
                forall|x: int| 0 <= x < i ==> #[trigger] spf[x] == 0,
            decreases 5_000_001 - i,
        {
            spf.push(0usize);
            i = i + 1;
        }

        i = 2usize;
        while i <= 5_000_000usize
            invariant
                2 <= i <= 5_000_001,
                spf.len() == 5_000_001,
                forall|x: int| 2 <= x <= 5_000_000 && #[trigger] spf[x] == 0 ==>
                    !has_factor_below(x, i as int),
                forall|x: int| 2 <= x <= 5_000_000 && #[trigger] spf[x] != 0 ==>
                    2 <= spf[x] < i && spf[x] as int == smallest_prime_divisor(x) && spf[x] <= x,
            decreases 5_000_001 - i,
        {
            let mut j = i;
            proof {
                assert forall|x: int| 2 <= x < j as int && x <= 5_000_000 && #[trigger] divides(x, i as int) implies spf[x] != 0 by {
                    lemma_small_mod(x as nat, i as nat);
                }
            }
            while j <= 5_000_000usize
                invariant
                    2 <= i <= 5_000_000,
                    spf.len() == 5_000_001,
                    i <= j <= 5_000_000 + i,
                    (j as int) % (i as int) == 0,
                    forall|x: int| 2 <= x <= 5_000_000 && #[trigger] spf[x] == 0 ==>
                        !has_factor_below(x, i as int),
                    forall|x: int| 2 <= x < j as int && x <= 5_000_000 && #[trigger] divides(x, i as int) ==>
                        spf[x] != 0,
                    forall|x: int| 2 <= x <= 5_000_000 && #[trigger] spf[x] != 0 ==>
                        2 <= spf[x] <= i && spf[x] as int == smallest_prime_divisor(x) && spf[x] <= x,
                decreases 5_000_001 + i - j,
            {
                if spf[j] == 0usize {
                    proof {
                        assert(!has_factor_below(j as int, i as int));
                        assert forall|e: int| 2 <= e < i as int implies !#[trigger] divides(j as int, e) by {
                            if divides(j as int, e) {
                                assert(has_factor_below(j as int, i as int));
                            }
                        }
                        assert(divides(j as int, i as int));
                        lemma_smallest_divisor_from_eq(j as int, 2, i as int);
                    }
                    spf.set(j, i);
                }
                proof {
                    assert forall|x: int| 2 <= x < (j + i) as int && x <= 5_000_000 && #[trigger] divides(x, i as int) implies spf[x] != 0 by {
                        if x > j as int {
                            lemma_between_multiples(j as int, i as int, x);
                        }
                    }
                    assert(((j + i) as int) % (i as int) == 0) by {
                        lemma_mod_add_multiples_vanish(j as int, i as int);
                    }
                }
                j = j + i;
            }
            proof {
                assert forall|x: int| 2 <= x <= 5_000_000 && #[trigger] spf[x] == 0 implies
                    !has_factor_below(x, (i + 1) as int) by {
                    if has_factor_below(x, (i + 1) as int) {
                        let d = choose|d: int| 2 <= d < (i + 1) as int && divides(x, d);
                        if d == i as int {
                            assert(x < j as int);
                            assert(spf[x] != 0);
                        } else {
                            assert(has_factor_below(x, i as int));
                        }
                    }
                }
            }
            i = i + 1;
        }

        proof {
            assert forall|x: int| 2 <= x <= 5_000_000 implies
                2 <= #[trigger] spf[x] <= x && spf[x] as int == smallest_prime_divisor(x) by {
                if spf[x] == 0 {
                    assert(divides(x, x));
                    assert(has_factor_below(x, 5_000_001));
                    assert(false);
                }
            }
        }

        i = 2usize;
        while i <= 5_000_000usize
            invariant
                2 <= i <= 5_000_001,
                spf.len() == 5_000_001,
                forall|x: int| 2 <= x < i as int ==> #[trigger] spf[x] as int == omega(x) && 1 <= spf[x] <= x,
                forall|x: int| i as int <= x <= 5_000_000 ==> #[trigger] spf[x] as int == smallest_prime_divisor(x) && 2 <= spf[x] <= x,
            decreases 5_000_001 - i,
        {
            let d = spf[i];
            let q = i / d;
            proof {
                assert(d >= 2 && d <= i);
                assert(q < i) by (nonlinear_arith)
                    requires
                        d >= 2,
                        i >= 2,
                        q == i / d,
                ;
            }
            if q <= 1 {
                spf.set(i, 1usize);
            } else {
                let omega_val = spf[q] + 1;
                spf.set(i, omega_val);
            }
            i = i + 1;
        }

        let mut prefix: Vec<u64> = Vec::new();
        prefix.push(0u64);
        prefix.push(0u64);

        i = 2usize;
        while i <= 5_000_000usize
            invariant
                2 <= i <= 5_000_001,
                spf.len() == 5_000_001,
                prefix.len() == i,
                forall|x: int| 2 <= x <= 5_000_000 ==> #[trigger] spf[x] as int == omega(x) && 1 <= spf[x] <= x,
                forall|x: int| 0 <= x < i as int ==> #[trigger] prefix[x] as int == omega_prefix(x),
                forall|x: int| 0 <= x < i as int ==> #[trigger] prefix[x] as int <= x * 5_000_000,
            decreases 5_000_001 - i,
        {
            let value = spf[i] as u64;
            let total = prefix[i - 1] + value;
            prefix.push(total);
            i = i + 1;
        }

        let mut res = Vec::new();
        i = 0usize;
        while i < queries.len()
            invariant
                0 <= i <= queries.len(),
                1 <= queries.len() <= 1_000_000,
                prefix.len() == 5_000_001,
                res.len() == i,
                forall|k: int|
                    0 <= k < queries.len() ==> {
                        let (a, b) = #[trigger] queries[k];
                        1 <= b <= a <= 5_000_000
                    },
                forall|x: int| 0 <= x <= 5_000_000 ==> #[trigger] prefix[x] as int == omega_prefix(x),
                forall|k: int|
                    0 <= k < i as int ==> #[trigger] res[k] as int == omega_interval_sum(
                        queries[k].1 as int,
                        queries[k].0 as int,
                    ),
            decreases queries.len() - i,
        {
            let (a, b) = queries[i];
            proof {
                lemma_omega_prefix_mono(b as int, a as int);
                lemma_omega_interval_diff(b as int, a as int);
            }
            let answer = prefix[a as usize] - prefix[b as usize];
            res.push(answer);
            i = i + 1;
        }
        res
    }
}

}
