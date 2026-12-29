use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn spec_floor_sqrt_rec(lo: int, hi: int, n: int) -> int
        recommends
            0 <= lo < hi,
            lo * lo <= n,
            n < hi * hi,
        decreases hi - lo,
    {
        if lo + 1 >= hi {
            lo
        } else {
            let mid = lo + (hi - lo) / 2;
            if mid * mid <= n {
                Self::spec_floor_sqrt_rec(mid, hi, n)
            } else {
                Self::spec_floor_sqrt_rec(lo, mid, n)
            }
        }
    }

    pub open spec fn spec_floor_sqrt(n: int) -> int {
        if n <= 0 {
            0int
        } else {
            Self::spec_floor_sqrt_rec(0, n + 1, n)
        }
    }

    pub open spec fn spec_bulbs_on(n: int) -> int {
        n - Self::spec_floor_sqrt(n)
    }

    proof fn lemma_spec_floor_sqrt_rec(lo: int, hi: int, n: int)
        requires
            0 <= lo < hi,
            lo * lo <= n,
            n < hi * hi,
        ensures
            ({
                let r = Self::spec_floor_sqrt_rec(lo, hi, n);
                lo <= r < hi && r * r <= n && n < (r + 1) * (r + 1)
            }),
        decreases hi - lo,
    {
        if lo + 1 >= hi {
        } else {
            let mid = lo + (hi - lo) / 2;
            if mid * mid <= n {
                Self::lemma_spec_floor_sqrt_rec(mid, hi, n);
            } else {
                Self::lemma_spec_floor_sqrt_rec(lo, mid, n);
            }
        }
    }

    proof fn lemma_spec_floor_sqrt(n: int)
        requires
            n >= 1,
        ensures
            ({
                let r = Self::spec_floor_sqrt(n);
                1 <= r && r * r <= n && n < (r + 1) * (r + 1)
            }),
    {
        assert(n < (n + 1) * (n + 1)) by (nonlinear_arith)
            requires n >= 1;
        Self::lemma_spec_floor_sqrt_rec(0, n + 1, n);
        let r = Self::spec_floor_sqrt(n);
        if r == 0 {
            assert((r + 1) * (r + 1) == 1) by (nonlinear_arith)
                requires r == 0;
        }
    }

    proof fn lemma_floor_sqrt_unique(n: int, r: int)
        requires
            n >= 1,
            r >= 0,
            r * r <= n,
            n < (r + 1) * (r + 1),
        ensures
            r == Self::spec_floor_sqrt(n),
    {
        Self::lemma_spec_floor_sqrt(n);
        let s = Self::spec_floor_sqrt(n);
        if r < s {
            assert((r + 1) * (r + 1) <= s * s) by (nonlinear_arith)
                requires 0 <= r, r + 1 <= s;
        }
        if s < r {
            assert((s + 1) * (s + 1) <= r * r) by (nonlinear_arith)
                requires 0 <= s, s + 1 <= r;
        }
    }

    proof fn lemma_bulbs_on_step(n: int)
        requires
            n >= 1,
        ensures
            Self::spec_bulbs_on(n) <= Self::spec_bulbs_on(n + 1) <= Self::spec_bulbs_on(n) + 1,
    {
        Self::lemma_spec_floor_sqrt(n);
        Self::lemma_spec_floor_sqrt(n + 1);
        let s = Self::spec_floor_sqrt(n);
        let s2 = Self::spec_floor_sqrt(n + 1);
        if s2 < s {
            assert((s2 + 1) * (s2 + 1) <= s * s) by (nonlinear_arith)
                requires 1 <= s2, s2 + 1 <= s;
        }
        if s2 > s + 1 {
            assert((s + 2) * (s + 2) <= s2 * s2) by (nonlinear_arith)
                requires 1 <= s, s + 2 <= s2;
            assert((s + 1) * (s + 1) + 1 < (s + 2) * (s + 2)) by (nonlinear_arith)
                requires 1 <= s;
        }
    }

    proof fn lemma_bulbs_on_mono(a: int, b: int)
        requires
            1 <= a <= b,
        ensures
            Self::spec_bulbs_on(a) <= Self::spec_bulbs_on(b),
        decreases b - a,
    {
        if a < b {
            Self::lemma_bulbs_on_mono(a, b - 1);
            Self::lemma_bulbs_on_step(b - 1);
        }
    }

    pub fn floor_sqrt_u64(x: u64) -> (r: u64)
        requires
            1 <= x <= 1_000_000_002_000_001_000u64,
        ensures
            r as int == Self::spec_floor_sqrt(x as int),
            r <= 2_000_000_000u64,
    {
        let mut lo = 1u64;
        let mut hi = 2_000_000_001u64;
        while lo < hi
            invariant
                1 <= x <= 1_000_000_002_000_001_000u64,
                1 <= lo <= hi <= 2_000_000_001u64,
                ((lo - 1) as int) * ((lo - 1) as int) <= x as int,
                (x as int) < (hi as int) * (hi as int),
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            proof {
                assert((mid as int) * (mid as int) <= 4_000_000_000_000_000_000) by (nonlinear_arith)
                    requires 1 <= mid <= 2_000_000_000;
            }
            if mid * mid <= x {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let r = lo - 1;
        proof {
            Self::lemma_floor_sqrt_unique(x as int, r as int);
        }
        r
    }

    pub fn min_bulbs_n(k: u64) -> (n: u64)
        requires
            1 <= k <= 1_000_000_000_000_000_000u64,
        ensures
            Self::spec_bulbs_on(n as int) == k as int,
            forall|m: int|
                1 <= m < (n as int) ==> #[trigger] Self::spec_bulbs_on(m) < k as int,
    {
        let ub = k + 2_000_000_000u64 + 1000u64;
        let mut lo = 1u64;
        let mut hi = ub;
        proof {
            Self::lemma_spec_floor_sqrt(ub as int);
            let su = Self::spec_floor_sqrt(ub as int);
            assert(su < 2_000_000_000) by (nonlinear_arith)
                requires 1 <= su, su * su <= ub as int, ub as int <= 1_000_000_002_000_001_000;
            assert(Self::spec_bulbs_on(ub as int) >= k as int);
        }
        while lo < hi
            invariant
                1 <= k <= 1_000_000_000_000_000_000u64,
                ub == k + 2_000_000_000u64 + 1000u64,
                1 <= lo <= hi <= ub,
                Self::spec_bulbs_on(hi as int) >= k as int,
                lo > 1 ==> Self::spec_bulbs_on((lo - 1) as int) < k as int,
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let s = Self::floor_sqrt_u64(mid);
            proof {
                Self::lemma_spec_floor_sqrt(mid as int);
                assert(s as int <= mid as int) by (nonlinear_arith)
                    requires 1 <= s as int, (s as int) * (s as int) <= mid as int;
            }
            let cnt = mid - s;
            if cnt >= k {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        proof {
            if lo == 1 {
                Self::lemma_spec_floor_sqrt(1);
                assert(Self::spec_bulbs_on(1) == 0);
            }
            assert(lo > 1);
            Self::lemma_bulbs_on_step((lo - 1) as int);
            assert(Self::spec_bulbs_on(lo as int) == k as int);
            assert forall|m: int| 1 <= m < (lo as int) implies #[trigger] Self::spec_bulbs_on(m) < k as int by {
                Self::lemma_bulbs_on_mono(m, (lo - 1) as int);
            }
        }
        lo
    }
}

}
