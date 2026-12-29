use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn sum_range(a: Seq<u32>, l: int, r: int) -> int
    recommends 0 <= l <= r <= a.len(),
    decreases r - l,
{
    if l >= r { 0int }
    else { a[l] as int + sum_range(a, l + 1, r) }
}

proof fn lemma_sum_range_append(a: Seq<u32>, l: int, r: int)
    requires
        0 <= l <= r < a.len(),
    ensures
        sum_range(a, l, r + 1) == sum_range(a, l, r) + a[r] as int,
    decreases r - l,
{
    if l < r {
        lemma_sum_range_append(a, l + 1, r);
    } else {
        assert(sum_range(a, r + 1, r + 1) == 0);
    }
}

proof fn lemma_sum_range_split(a: Seq<u32>, l: int, m: int, r: int)
    requires
        0 <= l <= m <= r <= a.len(),
    ensures
        sum_range(a, l, r) == sum_range(a, l, m) + sum_range(a, m, r),
    decreases m - l,
{
    if l < m {
        lemma_sum_range_split(a, l + 1, m, r);
    }
}

proof fn lemma_sum_range_bounds(a: Seq<u32>, l: int, r: int)
    requires
        0 <= l <= r <= a.len(),
        forall|i: int| 0 <= i < a.len() ==> 1 <= #[trigger] a[i] <= 1_000_000_000,
    ensures
        0 <= sum_range(a, l, r) <= (r - l) * 1_000_000_000,
    decreases r - l,
{
    if l < r {
        lemma_sum_range_bounds(a, l + 1, r);
    }
}

impl Solution {
    pub fn odd_queries(
        a: Vec<u32>,
        n: usize,
        ls: Vec<u32>,
        rs: Vec<u32>,
        ks: Vec<u32>,
        q: usize,
    ) -> (result: Vec<bool>)
        requires
            1 <= n <= 200_000,
            1 <= q <= 200_000,
            a.len() == n,
            ls.len() == q,
            rs.len() == q,
            ks.len() == q,
            forall|i: int| 0 <= i < a.len() ==> 1 <= #[trigger] a[i] <= 1_000_000_000,
            forall|i: int| 0 <= i < ls.len() ==> 1 <= #[trigger] ls[i] && ls[i] as int <= rs[i] as int && rs[i] as int <= n as int,
            forall|i: int| 0 <= i < rs.len() ==> 1 <= #[trigger] rs[i] && rs[i] as int <= n as int,
            forall|i: int| 0 <= i < ks.len() ==> 1 <= #[trigger] ks[i] <= 1_000_000_000,
        ensures
            result.len() == q,
            forall|i: int| 0 <= i < q ==> #[trigger] result[i] == (
                (sum_range(a@, 0, ls[i] as int - 1) +
                 ks[i] as int * (rs[i] as int - ls[i] as int + 1) +
                 sum_range(a@, rs[i] as int, n as int)) % 2 == 1
            ),
    {
        let mut prefix: Vec<i64> = Vec::with_capacity(n + 1);
        prefix.push(0i64);
        let mut s: i64 = 0;
        let mut i: usize = 0;
        while i < n
            invariant
                1 <= n <= 200_000,
                a.len() == n,
                0 <= i <= n,
                prefix.len() == i + 1,
                forall|k: int| 0 <= k < a.len() ==> 1 <= #[trigger] a[k] <= 1_000_000_000,
                0 <= s <= (i as int) * 1_000_000_000,
                s as int == sum_range(a@, 0, i as int),
                forall|k: int| 0 <= k <= i ==> 0 <= #[trigger] prefix[k] <= k * 1_000_000_000,
                forall|k: int| 0 <= k <= i ==> #[trigger] prefix[k] as int == sum_range(a@, 0, k),
            decreases n - i,
        {
            proof {
                lemma_sum_range_append(a@, 0, i as int);
            }
            s += a[i] as i64;
            prefix.push(s);
            i += 1;
        }
        let pref_n: i64 = prefix[n];
        let mut result: Vec<bool> = Vec::with_capacity(q);
        let mut j: usize = 0;
        while j < q
            invariant
                1 <= n <= 200_000,
                1 <= q <= 200_000,
                a.len() == n,
                ls.len() == q,
                rs.len() == q,
                ks.len() == q,
                prefix.len() == n + 1,
                pref_n == prefix[n as int],
                0 <= j <= q,
                result.len() == j,
                forall|k: int| 0 <= k < a.len() ==> 1 <= #[trigger] a[k] <= 1_000_000_000,
                forall|k: int| 0 <= k < ls.len() ==> 1 <= #[trigger] ls[k] && ls[k] as int <= rs[k] as int && rs[k] as int <= n as int,
                forall|k: int| 0 <= k < rs.len() ==> 1 <= #[trigger] rs[k] && rs[k] as int <= n as int,
                forall|k: int| 0 <= k < ks.len() ==> 1 <= #[trigger] ks[k] <= 1_000_000_000,
                forall|k: int| 0 <= k <= n ==> 0 <= #[trigger] prefix[k] <= k * 1_000_000_000,
                forall|k: int| 0 <= k <= n ==> #[trigger] prefix[k] as int == sum_range(a@, 0, k),
                forall|k: int| 0 <= k < j ==> #[trigger] result[k] == (
                    (sum_range(a@, 0, ls[k] as int - 1) +
                     ks[k] as int * (rs[k] as int - ls[k] as int + 1) +
                     sum_range(a@, rs[k] as int, n as int)) % 2 == 1
                ),
            decreases q - j,
        {
            let l = ls[j] as usize;
            let r = rs[j] as usize;
            let k_val = ks[j] as i64;
            let count: i64 = (r - l + 1) as i64;
            let pref_l_minus_1 = prefix[l - 1];
            let pref_r_v = prefix[r];
            proof {
                lemma_sum_range_split(a@, 0, r as int, n as int);
                lemma_sum_range_bounds(a@, r as int, n as int);
                assert(0 <= (k_val as int) * (count as int) <= 200_000_000_000_000int) by (nonlinear_arith)
                    requires
                        1 <= k_val <= 1_000_000_000i64,
                        1 <= count <= 200_000i64;
            }
            let outside: i64 = pref_l_minus_1 + (pref_n - pref_r_v);
            let mid: i64 = k_val * count;
            let total: i64 = outside + mid;
            let answer: bool = total % 2 == 1;
            result.push(answer);
            j += 1;
        }
        result
    }
}

}
