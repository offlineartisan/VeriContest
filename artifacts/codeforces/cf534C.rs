use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn sum_maxima(maxima: Seq<i64>, end: int) -> int
    recommends 0 <= end <= maxima.len(),
    decreases end,
{
    if end <= 0 {
        0
    } else {
        sum_maxima(maxima, end - 1) + maxima[end - 1] as int
    }
}

pub open spec fn other_sum_possible(maxima: Seq<i64>, i: int, rem: int) -> bool
    recommends 0 <= i < maxima.len(),
{
    maxima.len() - 1 <= rem <= sum_maxima(maxima, maxima.len() as int) - maxima[i] as int
}

pub open spec fn die_value_possible(maxima: Seq<i64>, total: int, i: int, x: int) -> bool
    recommends 0 <= i < maxima.len(),
{
    1 <= x <= maxima[i] as int && other_sum_possible(maxima, i, total - x)
}

pub open spec fn impossible_count_upto(maxima: Seq<i64>, total: int, i: int, limit: int) -> int
    recommends 0 <= i < maxima.len(), 0 <= limit <= maxima[i] as int,
    decreases limit,
{
    if limit <= 0 {
        0
    } else {
        impossible_count_upto(maxima, total, i, limit - 1)
            + if die_value_possible(maxima, total, i, limit) { 0int } else { 1int }
    }
}

pub open spec fn impossible_count(maxima: Seq<i64>, total: int, i: int) -> int
    recommends 0 <= i < maxima.len(),
{
    impossible_count_upto(maxima, total, i, maxima[i] as int)
}

proof fn lemma_impossible_count_upto(maxima: Seq<i64>, total: int, i: int, lo: int, hi: int, limit: int)
    requires
        0 <= i < maxima.len(),
        0 <= limit <= maxima[i] as int,
        1 <= lo,
        hi <= maxima[i] as int,
        forall|x: int| 1 <= x <= maxima[i] as int ==>
            (die_value_possible(maxima, total, i, x) <==> (lo <= x && x <= hi)),
    ensures
        impossible_count_upto(maxima, total, i, limit) ==
            if hi < lo {
                limit
            } else if limit < lo {
                limit
            } else if limit <= hi {
                lo - 1
            } else {
                lo - 1 + limit - hi
            },
    decreases limit,
{
    if limit > 0 {
        lemma_impossible_count_upto(maxima, total, i, lo, hi, limit - 1);
    }
}

impl Solution {
    pub fn impossible_face_counts(total: i64, maxima: Vec<i64>) -> (res: Vec<i64>)
        requires
            1 <= maxima.len() <= 200_000,
            forall|i: int| 0 <= i < maxima.len() ==> 1 <= #[trigger] maxima[i] <= 1_000_000,
            maxima.len() as int <= total as int <= sum_maxima(maxima@, maxima.len() as int),
        ensures
            res.len() == maxima.len(),
            forall|i: int| 0 <= i < res.len() ==> res[i] as int == impossible_count(maxima@, total as int, i),
    {
        let n = maxima.len();
        let mut sum_all = 0i64;
        let mut i = 0usize;
        while i < n
            invariant
                0 <= i <= n,
                n == maxima.len(),
                1 <= n <= 200_000,
                forall|k: int| 0 <= k < maxima.len() ==> 1 <= #[trigger] maxima[k] <= 1_000_000,
                sum_all as int == sum_maxima(maxima@, i as int),
                i as int <= sum_all as int <= (i as int) * 1_000_000,
            decreases n - i,
        {
            sum_all += maxima[i];
            i += 1;
        }
        let mut res = Vec::new();
        i = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == maxima.len(),
                1 <= n <= 200_000,
                forall|k: int| 0 <= k < maxima.len() ==> 1 <= #[trigger] maxima[k] <= 1_000_000,
                sum_all as int == sum_maxima(maxima@, n as int),
                n as int <= sum_all as int <= (n as int) * 1_000_000,
                n as int <= total as int <= sum_all as int,
                res.len() == i,
                forall|k: int| 0 <= k < i as int ==> res[k] as int == impossible_count(maxima@, total as int, k),
            decreases n - i,
        {
            let mut lo = total - (sum_all - maxima[i]);
            if lo < 1 {
                lo = 1;
            }
            let mut hi = total - (n as i64 - 1);
            if hi > maxima[i] {
                hi = maxima[i];
            }
            let bad = if hi < lo {
                maxima[i]
            } else if hi == maxima[i] {
                lo - 1
            } else {
                lo - 1 + maxima[i] - hi
            };
            proof {
                lemma_impossible_count_upto(maxima@, total as int, i as int, lo as int, hi as int, maxima[i as int] as int);
            }
            res.push(bad);
            i += 1;
        }
        res
    }
}

}
