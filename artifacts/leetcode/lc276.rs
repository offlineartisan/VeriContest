use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn paint_ways(n: int, k: int) -> int
        decreases n
    {
        if n <= 0 {
            0
        } else if n == 1 {
            k
        } else if n == 2 {
            k * k
        } else {
            (k - 1) * (Self::paint_ways(n - 1, k) + Self::paint_ways(n - 2, k))
        }
    }

    proof fn lemma_paint_ways_nonneg(m: int, k: int)
        requires
            k >= 1,
        ensures
            Self::paint_ways(m, k) >= 0,
        decreases m,
    {
        if m <= 0 {
        } else if m == 1 {
        } else if m == 2 {
            assert(k * k >= 0) by (nonlinear_arith) requires k >= 1;
        } else {
            Self::lemma_paint_ways_nonneg(m - 1, k);
            Self::lemma_paint_ways_nonneg(m - 2, k);
            let s = Self::paint_ways(m - 1, k) + Self::paint_ways(m - 2, k);
            assert((k - 1) * s >= 0) by (nonlinear_arith) requires k >= 1, s >= 0;
        }
    }

    proof fn lemma_paint_ways_k1(m: int)
        requires
            m >= 0,
        ensures
            0 <= Self::paint_ways(m, 1) <= 1,
        decreases m,
    {
        if m <= 2 {
        } else {
            Self::lemma_paint_ways_k1(m - 1);
            Self::lemma_paint_ways_k1(m - 2);
        }
    }

    proof fn lemma_paint_ways_mono(m: int, n: int, k: int)
        requires
            k >= 2,
            1 <= m <= n,
        ensures
            Self::paint_ways(m, k) <= Self::paint_ways(n, k),
        decreases n - m,
    {
        if m == n {
        } else {
            Self::lemma_paint_ways_mono(m, n - 1, k);
            if n == 2 {
                assert(k <= k * k) by (nonlinear_arith) requires k >= 2;
            } else {
                Self::lemma_paint_ways_nonneg(n - 1, k);
                Self::lemma_paint_ways_nonneg(n - 2, k);
                let p1 = Self::paint_ways(n - 1, k);
                let p2 = Self::paint_ways(n - 2, k);
                assert((k - 1) * (p1 + p2) >= p1) by (nonlinear_arith)
                    requires k >= 2, p1 >= 0, p2 >= 0;
            }
        }
    }

    pub fn num_ways(n: i32, k: i32) -> (res: i32)
        requires
            0 <= n <= 50,
            1 <= k <= 100000,
            Self::paint_ways(n as int, k as int) <= i32::MAX as int,
        ensures
            res as int == Self::paint_ways(n as int, k as int),
    {
        if n == 0 {
            return 0;
        }
        if n == 1 {
            return k;
        }

        proof {
            if k == 1 {
                Self::lemma_paint_ways_k1(2);
            } else {
                Self::lemma_paint_ways_mono(2, n as int, k as int);
            }
        }
        let mut prev2: i32 = k;
        let mut prev1: i32 = k * k;
        let mut i: i32 = 3;
        while i <= n
            invariant
                2 <= n <= 50,
                1 <= k <= 100000,
                3 <= i <= n + 1,
                Self::paint_ways(n as int, k as int) <= i32::MAX as int,
                prev2 as int == Self::paint_ways(i as int - 2, k as int),
                prev1 as int == Self::paint_ways(i as int - 1, k as int),
            decreases n - i + 1,
        {
            proof {
                Self::lemma_paint_ways_nonneg(i as int - 1, k as int);
                Self::lemma_paint_ways_nonneg(i as int - 2, k as int);
                if k == 1 {
                    Self::lemma_paint_ways_k1(i as int - 1);
                    Self::lemma_paint_ways_k1(i as int - 2);
                    Self::lemma_paint_ways_k1(i as int);
                } else {
                    Self::lemma_paint_ways_mono(i as int, n as int, k as int);
                    let p1 = prev1 as int;
                    let p2 = prev2 as int;
                    assert(p1 + p2 <= (k as int - 1) * (p1 + p2)) by (nonlinear_arith)
                        requires k as int >= 2, p1 >= 0, p2 >= 0;
                }
            }
            let sum = prev1 + prev2;
            let next = (k - 1) * sum;
            prev2 = prev1;
            prev1 = next;
            i = i + 1;
        }
        prev1
    }
}

}
