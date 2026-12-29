use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn max_additional(k: int, m: nat) -> int
    decreases m,
{
    if m == 0 {
        0
    } else {
        max_additional(k, (m - 1) as nat) + (k - m as int)
    }
}

proof fn lemma_max_additional_closed(k: int, m: nat)
    ensures
        2 * max_additional(k, m) == (m as int) * (2 * k - (m as int) - 1),
    decreases m,
{
    if m == 0 {
    } else {
        lemma_max_additional_closed(k, (m - 1) as nat);
        assert(2 * (max_additional(k, (m - 1) as nat) + (k - m as int))
            == (m as int) * (2 * k - (m as int) - 1)) by (nonlinear_arith)
            requires
                2 * max_additional(k, (m - 1) as nat) == (m as int - 1) * (2 * k - (m as int - 1) - 1),
        ;
    }
}

proof fn lemma_max_additional_mono(k: int, m1: nat, m2: nat)
    requires
        m1 <= m2 < k,
    ensures
        max_additional(k, m1) <= max_additional(k, m2),
    decreases m2 - m1,
{
    if m1 == m2 {
    } else {
        lemma_max_additional_mono(k, m1, (m2 - 1) as nat);
    }
}

impl Solution {
    fn max_additional_exec(k: i128, m: i128) -> (res: i128)
        requires
            2 <= k <= 1_000_000_000,
            0 <= m < k,
        ensures
            res as int == max_additional(k as int, m as nat),
    {
        proof {
            lemma_max_additional_closed(k as int, m as nat);
            assert(0 <= (m as int) * (2 * (k as int) - (m as int) - 1) <= 2_000_000_000_000_000_000) by (nonlinear_arith)
                requires
                    2 <= k <= 1_000_000_000,
                    0 <= m < k,
            ;
        }
        let res = m * (2 * k - m - 1) / 2;
        res
    }

    pub fn min_splitters(n: i128, k: i128) -> (res: i128)
        requires
            1 <= n <= 1_000_000_000_000_000_000,
            2 <= k <= 1_000_000_000,
        ensures
            n == 1 ==> res == 0,
            n > 1 && max_additional(k as int, (k - 1) as nat) < n as int - 1 ==> res == -1,
            n > 1 && max_additional(k as int, (k - 1) as nat) >= n as int - 1 ==> {
                1 <= res < k
                    && n as int - 1 <= max_additional(k as int, res as nat)
                    && forall|m: int| 0 <= m < res as int ==> #[trigger] max_additional(k as int, m as nat) < n as int - 1
            },
    {
        if n == 1 {
            return 0;
        }
        let need = n - 1;
        let total = Self::max_additional_exec(k, k - 1);
        if need > total {
            return -1;
        }
        let mut lo = 1i128;
        let mut hi = k - 1;
        while lo < hi
            invariant
                2 <= k <= 1_000_000_000,
                1 < n <= 1_000_000_000_000_000_000,
                need == n - 1,
                1 <= lo <= hi <= k - 1,
                max_additional(k as int, hi as nat) >= need as int,
                forall|m: int| 0 <= m < lo as int ==> #[trigger] max_additional(k as int, m as nat) < need as int,
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let max_mid = Self::max_additional_exec(k, mid);
            if max_mid >= need {
                hi = mid;
            } else {
                proof {
                    assert forall|m: int| 0 <= m < (mid + 1) as int implies #[trigger] max_additional(k as int, m as nat) < need as int by {
                        lemma_max_additional_mono(k as int, m as nat, mid as nat);
                    }
                }
                lo = mid + 1;
            }
        }
        lo
    }
}

}
