use vstd::prelude::*;

fn main() {}

verus! {

pub open spec fn subarray_all_leq(a: Seq<i64>, q: i64, l: int, r: int) -> bool {
    forall|i: int| l <= i && i <= r ==> #[trigger] a[i] <= q
}

pub open spec fn valid_interval(n: int, k: int, q: i64, a: Seq<i64>, l: int, r: int) -> bool {
    0 <= l && l <= r && r < n && r - l + 1 >= k && subarray_all_leq(a, q, l, r)
}

pub open spec fn pair_contrib(n: int, k: int, q: i64, a: Seq<i64>, l: int, r: int) -> int {
    if valid_interval(n, k, q, a, l, r) {
        1
    } else {
        0
    }
}

pub open spec fn sum_r(n: int, k: int, q: i64, a: Seq<i64>, l: int, r: int) -> int
    decreases n - r
{
    if r >= n {
        0
    } else {
        pair_contrib(n, k, q, a, l, r) + sum_r(n, k, q, a, l, r + 1)
    }
}

pub open spec fn sum_l(n: int, k: int, q: i64, a: Seq<i64>, l: int) -> int
    decreases n - l
{
    if l >= n {
        0
    } else {
        sum_r(n, k, q, a, l, l) + sum_l(n, k, q, a, l + 1)
    }
}

pub open spec fn vacation_count(n: int, k: int, q: i64, a: Seq<i64>) -> int {
    if n <= 0 {
        0
    } else {
        sum_l(n, k, q, a, 0)
    }
}

pub open spec fn extend_good_end(q: i64, a: Seq<i64>, pos: int) -> int
    recommends
        0 <= pos <= a.len(),
    decreases a.len() as int - pos
{
    let n = a.len() as int;
    if pos >= n {
        n
    } else if a[pos] > q {
        pos
    } else {
        extend_good_end(q, a, pos + 1)
    }
}

proof fn lemma_extend_good_end_bounds(q: i64, a: Seq<i64>, pos: int)
    ensures
        extend_good_end(q, a, pos) <= a.len() as int,
        pos <= a.len() as int ==> pos <= extend_good_end(q, a, pos),
        pos < a.len() as int && a[pos] <= q ==> pos < extend_good_end(q, a, pos),
    decreases (if pos < a.len() as int { a.len() as int - pos } else { 0 }),
{
    if pos < a.len() as int && a[pos] <= q {
        lemma_extend_good_end_bounds(q, a, pos + 1);
    }
}

#[verifier::decreases_by]
proof fn scan_total_decreases(k: int, q: i64, a: Seq<i64>, pos: int) {
    if !(pos >= a.len() as int) && !(a[pos] > q) {
        lemma_extend_good_end_bounds(q, a, pos);
    }
}

pub open spec fn triangle_contrib(L: int, k: int) -> int {
    if L >= k {
        (L - k + 1) * (L - k + 2) / 2
    } else {
        0
    }
}

pub open spec fn scan_total(k: int, q: i64, a: Seq<i64>, pos: int) -> int
    recommends
        0 <= pos <= a.len(),
    decreases a.len() as int - pos
    via scan_total_decreases
{
    let n = a.len() as int;
    if pos >= n {
        0
    } else if a[pos] > q {
        scan_total(k, q, a, pos + 1)
    } else {
        let end = extend_good_end(q, a, pos);
        triangle_contrib(end - pos, k) + scan_total(k, q, a, end)
    }
}

pub struct Solution;

impl Solution {
    pub fn count_vacations(n: usize, k: usize, q: i64, a: Vec<i64>) -> (res: i64)
        requires
            1 <= n && n <= 200000,
            1 <= k && k <= n,
            a.len() == n,
            forall|i: int| 0 <= i && i < n ==> -1000000000 <= a@[i] && a@[i] <= 1000000000,
            -1000000000 <= q && q <= 1000000000,
        ensures
            res as int == scan_total(k as int, q, a@, 0),
    {
        let mut pos: usize = 0;
        let mut total: i64 = 0;
        while pos < n
            invariant
                1 <= n <= 200000,
                1 <= k <= n,
                a.len() == n,
                0 <= pos <= n,
                0 <= total as int <= (pos as int) * (pos as int + 1) / 2,
                total as int + scan_total(k as int, q, a@, pos as int) == scan_total(k as int, q, a@, 0),
            decreases n - pos,
        {
            if a[pos] > q {
                proof {
                    assert((pos as int) * (pos as int + 1) / 2 <= (pos as int + 1) * (pos as int + 2) / 2) by (nonlinear_arith)
                        requires 0 <= pos as int;
                }
                pos += 1;
            } else {
                let start = pos;
                while pos < n && a[pos] <= q
                    invariant
                        1 <= n <= 200000,
                        a.len() == n,
                        start <= pos <= n,
                        a[start as int] <= q,
                        extend_good_end(q, a@, pos as int) == extend_good_end(q, a@, start as int),
                    decreases n - pos,
                {
                    pos += 1;
                }
                let seg_len = pos - start;
                proof {
                    assert(pos as int == extend_good_end(q, a@, start as int));
                    assert(pos > start);
                    assert((start as int) * (start as int + 1) / 2 <= (pos as int) * (pos as int + 1) / 2) by (nonlinear_arith)
                        requires 0 <= start as int <= pos as int;
                }
                if seg_len >= k {
                    let x = (seg_len - k) as i64 + 1;
                    proof {
                        assert(1 <= x as int <= seg_len as int);
                        assert(0 <= (x as int) * (x as int + 1) <= 200000 * 200001) by (nonlinear_arith)
                            requires 1 <= x as int <= 200000;
                        assert((start as int) * (start as int + 1) / 2 + (x as int) * (x as int + 1) / 2 <= (pos as int) * (pos as int + 1) / 2) by (nonlinear_arith)
                            requires 0 <= start as int, 1 <= x as int <= seg_len as int, pos as int == start as int + seg_len as int;
                        assert((pos as int) * (pos as int + 1) / 2 <= 200000 * 200001 / 2) by (nonlinear_arith)
                            requires 0 <= pos as int <= 200000;
                    }
                    total += x * (x + 1) / 2;
                }
            }
        }
        total
    }
}

}
