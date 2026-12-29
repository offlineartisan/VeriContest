use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn pref_sum(a: Seq<i64>, idx: int) -> int
    recommends
        0 <= idx <= a.len(),
    decreases idx,
{
    if idx <= 0 {
        0int
    } else {
        pref_sum(a, idx - 1) + a[idx - 1] as int
    }
}

pub open spec fn leftmost_l(s: Seq<u8>, lo: int, hi: int) -> int
    recommends
        0 <= lo <= hi <= s.len(),
    decreases if hi > lo { hi - lo } else { 0int },
{
    if lo >= hi {
        -1int
    } else if s[lo] == 1u8 {
        lo
    } else {
        leftmost_l(s, lo + 1, hi)
    }
}

pub open spec fn rightmost_r(s: Seq<u8>, lo: int, hi: int) -> int
    recommends
        0 <= lo <= hi <= s.len(),
    decreases if hi > lo { hi - lo } else { 0int },
{
    if lo >= hi {
        -1int
    } else if s[hi - 1] == 2u8 {
        hi - 1
    } else {
        rightmost_r(s, lo, hi - 1)
    }
}

#[via_fn]
proof fn greedy_decreases(a: Seq<i64>, s: Seq<u8>, lo: int, hi: int) {
    lemma_leftmost_l_bounds(s, lo, hi);
    lemma_rightmost_r_bounds(s, lo, hi);
}

proof fn lemma_leftmost_l_bounds(s: Seq<u8>, lo: int, hi: int)
    ensures
        leftmost_l(s, lo, hi) == -1int
            || (lo <= leftmost_l(s, lo, hi) < hi),
    decreases if hi > lo { hi - lo } else { 0int },
{
    if lo < hi && s[lo] != 1u8 {
        lemma_leftmost_l_bounds(s, lo + 1, hi);
    }
}

proof fn lemma_rightmost_r_bounds(s: Seq<u8>, lo: int, hi: int)
    ensures
        rightmost_r(s, lo, hi) == -1int
            || (lo <= rightmost_r(s, lo, hi) < hi),
    decreases if hi > lo { hi - lo } else { 0int },
{
    if lo < hi && s[hi - 1] != 2u8 {
        lemma_rightmost_r_bounds(s, lo, hi - 1);
    }
}

pub open spec fn greedy(a: Seq<i64>, s: Seq<u8>, lo: int, hi: int) -> int
    recommends
        a.len() == s.len(),
        0 <= lo <= hi <= a.len(),
    decreases if hi > lo { hi - lo } else { 0int },
    via greedy_decreases
{
    let l = leftmost_l(s, lo, hi);
    let r = rightmost_r(s, lo, hi);
    if l < 0 || r < 0 || l >= r {
        0int
    } else {
        (pref_sum(a, r + 1) - pref_sum(a, l)) + greedy(a, s, l + 1, r)
    }
}

proof fn lemma_leftmost_l_spec(s: Seq<u8>, lo: int, hi: int)
    requires
        0 <= lo <= hi <= s.len(),
    ensures
        leftmost_l(s, lo, hi) == -1 ==> forall|k: int| lo <= k < hi ==> s[k] != 1u8,
        leftmost_l(s, lo, hi) != -1 ==> (
            lo <= leftmost_l(s, lo, hi) < hi
            && s[leftmost_l(s, lo, hi)] == 1u8
            && forall|k: int| lo <= k < leftmost_l(s, lo, hi) ==> s[k] != 1u8
        ),
    decreases hi - lo,
{
    if lo < hi && s[lo] != 1u8 {
        lemma_leftmost_l_spec(s, lo + 1, hi);
    }
}

proof fn lemma_rightmost_r_spec(s: Seq<u8>, lo: int, hi: int)
    requires
        0 <= lo <= hi <= s.len(),
    ensures
        rightmost_r(s, lo, hi) == -1 ==> forall|k: int| lo <= k < hi ==> s[k] != 2u8,
        rightmost_r(s, lo, hi) != -1 ==> (
            lo <= rightmost_r(s, lo, hi) < hi
            && s[rightmost_r(s, lo, hi)] == 2u8
            && forall|k: int| rightmost_r(s, lo, hi) < k < hi ==> s[k] != 2u8
        ),
    decreases hi - lo,
{
    if lo < hi && s[hi - 1] != 2u8 {
        lemma_rightmost_r_spec(s, lo, hi - 1);
    }
}

proof fn lemma_pref_sum_mono(a: Seq<i64>, i: int, j: int)
    requires
        0 <= i <= j <= a.len(),
        forall|k: int| 0 <= k < a.len() ==> 1 <= #[trigger] a[k] <= 100_000,
    ensures
        0 <= pref_sum(a, j) - pref_sum(a, i) <= (j - i) * 100_000,
    decreases j - i,
{
    if i < j {
        lemma_pref_sum_mono(a, i, j - 1);
    }
}

impl Solution {
    pub fn max_score(a: Vec<i64>, s: Vec<u8>) -> (result: i64)
        requires
            2 <= a.len() <= 200_000,
            a.len() == s.len(),
            forall|i: int| 0 <= i < a.len() ==> 1 <= #[trigger] a[i] <= 100_000,
            forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] == 1u8 || s[i] == 2u8,
        ensures
            result as int == greedy(a@, s@, 0, a.len() as int),
    {
        let n = a.len();
        let mut prefix: Vec<i64> = Vec::with_capacity(n + 1);
        prefix.push(0);
        let mut i: usize = 0;
        while i < n
            invariant
                n == a.len(),
                2 <= n <= 200_000,
                forall|k: int| 0 <= k < a.len() ==> 1 <= #[trigger] a[k] <= 100_000,
                0 <= i <= n,
                prefix.len() == i + 1,
                forall|k: int| 0 <= k <= i ==> #[trigger] prefix[k] as int == pref_sum(a@, k),
                forall|k: int| 0 <= k <= i ==> 0 <= #[trigger] prefix[k] as int <= k * 100_000,
            decreases n - i,
        {
            let next = prefix[i] + a[i];
            prefix.push(next);
            i = i + 1;
        }
        let mut total: i64 = 0;
        let mut lo: usize = 0;
        let mut hi: usize = n;
        let mut keep_going: bool = true;
        while keep_going
            invariant
                n == a.len(),
                a.len() == s.len(),
                2 <= n <= 200_000,
                forall|k: int| 0 <= k < a.len() ==> 1 <= #[trigger] a[k] <= 100_000,
                forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] == 1u8 || s[k] == 2u8,
                prefix.len() == n + 1,
                forall|k: int| 0 <= k <= n ==> #[trigger] prefix[k] as int == pref_sum(a@, k),
                forall|k: int| 0 <= k <= n ==> 0 <= #[trigger] prefix[k] as int <= k * 100_000,
                0 <= lo <= hi <= n,
                0 <= total as int <= (n as int - (hi as int - lo as int)) * 20_000_000_000,
                keep_going ==> total as int + greedy(a@, s@, lo as int, hi as int) == greedy(a@, s@, 0, n as int),
                !keep_going ==> total as int == greedy(a@, s@, 0, n as int),
            decreases if keep_going { (hi - lo) as int + 1 } else { 0int },
        {
            let ghost old_lo: int = lo as int;
            let ghost old_hi: int = hi as int;
            while lo < hi && s[lo] != 1
                invariant
                    n == a.len(),
                    a.len() == s.len(),
                    0 <= old_lo <= lo <= hi <= n,
                    hi == old_hi,
                    forall|k: int| old_lo <= k < lo as int ==> s@[k] != 1u8,
                decreases hi - lo,
            {
                lo = lo + 1;
            }
            while lo < hi && s[hi - 1] != 2
                invariant
                    n == a.len(),
                    a.len() == s.len(),
                    0 <= old_lo <= lo <= hi <= old_hi <= n,
                    forall|k: int| old_lo <= k < lo as int ==> s@[k] != 1u8,
                    lo < old_hi ==> s@[lo as int] == 1u8,
                    forall|k: int| hi as int <= k < old_hi ==> s@[k] != 2u8,
                decreases hi - lo,
            {
                hi = hi - 1;
            }
            proof {
                lemma_leftmost_l_spec(s@, old_lo, old_hi);
                lemma_rightmost_r_spec(s@, old_lo, old_hi);
                let l = leftmost_l(s@, old_lo, old_hi);
                let r = rightmost_r(s@, old_lo, old_hi);
                if lo + 1 < hi {
                    assert(l == lo as int);
                    assert(r == hi as int - 1);
                    lemma_pref_sum_mono(a@, lo as int, hi as int);
                    assert(prefix[hi as int] as int - prefix[lo as int] as int
                        == pref_sum(a@, hi as int) - pref_sum(a@, lo as int));
                    assert(0 <= prefix[hi as int] as int - prefix[lo as int] as int <= 20_000_000_000);
                } else {
                    if lo < hi {
                        assert(hi == lo + 1);
                        assert(s@[lo as int] == 1u8 && s@[lo as int] == 2u8);
                    }
                    assert(lo == hi);
                    assert(l < 0 || r < 0 || l >= r);
                    assert(greedy(a@, s@, old_lo, old_hi) == 0);
                }
            }
            if lo + 1 < hi {
                total = total + prefix[hi] - prefix[lo];
                lo = lo + 1;
                hi = hi - 1;
            } else {
                keep_going = false;
            }
        }
        total
    }
}

}
