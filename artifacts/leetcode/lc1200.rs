use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn abs_diff(a: int, b: int) -> int {
    if a >= b { a - b } else { b - a }
}

pub open spec fn seq_contains(s: Seq<i32>, v: i32) -> bool {
    exists |i: int| 0 <= i < s.len() && s[i] == v
}

pub open spec fn consec_diff(s: Seq<i32>, k: int) -> int
    recommends 0 <= k < s.len() - 1,
{
    s[k + 1] - s[k]
}

pub open spec fn has_pair(res: Seq<Vec<i32>>, a: i32, b: i32) -> bool {
    exists |k: int| 0 <= k < res.len() && res[k][0] == a && res[k][1] == b
}

impl Solution {
    pub fn minimum_abs_difference(arr: Vec<i32>) -> (res: Vec<Vec<i32>>)
        requires
            2 <= arr.len() <= 100_000,
            forall |i: int| 0 <= i < arr.len() ==> -1_000_000 <= #[trigger] arr[i] <= 1_000_000,
            forall |i: int, j: int| 0 <= i < j < arr.len() ==> arr[i] != arr[j],
        ensures
            res.len() >= 1,
            forall |i: int| 0 <= i < res.len() ==> (#[trigger] res[i]).len() == 2,
            forall |i: int| 0 <= i < res.len() ==> (#[trigger] res[i])[0] < res[i][1],
            forall |i: int| 0 <= i < res.len() ==>
                #[trigger] seq_contains(arr@, res[i][0]),
            forall |i: int| 0 <= i < res.len() ==>
                #[trigger] seq_contains(arr@, res[i][1]),
            forall |i: int| 0 <= i < res.len() ==>
                ((#[trigger] res[i])[1] - res[i][0]) == (res[0][1] - res[0][0]),
            forall |p: int, q: int| 0 <= p < q < arr.len() ==>
                #[trigger] abs_diff(arr[p] as int, arr[q] as int) >= (res[0][1] - res[0][0]) as int,
            forall |i: int, j: int| 0 <= i < j < res.len() ==>
                (#[trigger] res[i])[0] < (#[trigger] res[j])[0],
            forall |p: int, q: int| 0 <= p < arr.len() && 0 <= q < arr.len()
                && arr[p] < arr[q]
                && #[trigger] abs_diff(arr[p] as int, arr[q] as int) == (res[0][1] - res[0][0]) as int
                ==> has_pair(res@, arr[p], arr[q]),
    {
        let ghost orig = arr@;
        let n = arr.len();
        let mut sorted = arr;

        let mut i: usize = 1;
        while i < n
            invariant
                1 <= i <= n,
                n == sorted.len(),
                n == orig.len(),
                2 <= n <= 100_000,
                forall |k: int| 0 <= k < n ==> -1_000_000 <= #[trigger] sorted[k] <= 1_000_000,
                forall |a: int, b: int| 0 <= a < b < n ==> sorted[a] != sorted[b],
                forall |a: int, b: int| 0 <= a < b < i ==> sorted[a] < sorted[b],
                forall |k: int| 0 <= k < n ==> #[trigger] seq_contains(orig, sorted[k]),
                forall |k: int| 0 <= k < n ==> #[trigger] seq_contains(sorted@, orig[k]),
            decreases n - i,
        {
            let ghost prev = sorted@;
            let key = sorted[i];
            let mut j = i;
            while j > 0 && sorted[j - 1] > key
                invariant
                    0 <= j <= i < n,
                    n == sorted.len(),
                    n == prev.len(),
                    key == prev[i as int],
                    forall |k: int| 0 <= k < j ==> sorted[k] == prev[k],
                    forall |k: int| j < k <= i ==> sorted[k] == prev[k - 1] && sorted[k] > key,
                    forall |k: int| i < k < n ==> sorted[k] == prev[k],
                decreases j,
            {
                sorted.set(j, sorted[j - 1]);
                j = j - 1;
            }
            sorted.set(j, key);
            proof {
                assert forall |k: int| 0 <= k < n implies
                    -1_000_000 <= #[trigger] sorted[k] <= 1_000_000 && seq_contains(orig, sorted[k])
                by {
                    if k < j as int {
                        assert(sorted[k] == prev[k]);
                    } else if k == j as int {
                        assert(sorted[k] == prev[i as int]);
                    } else if k <= i as int {
                        assert(sorted[k] == prev[k - 1]);
                    } else {
                        assert(sorted[k] == prev[k]);
                    }
                };
                assert forall |k: int| 0 <= k < n implies #[trigger] seq_contains(sorted@, orig[k]) by {
                    assert(seq_contains(prev, orig[k]));
                    let idx = choose |m: int| 0 <= m < n && prev[m] == orig[k];
                    if idx < j as int {
                        assert(sorted[idx] == orig[k]);
                    } else if idx < i as int {
                        assert(sorted[idx + 1] == orig[k]);
                    } else if idx == i as int {
                        assert(sorted[j as int] == orig[k]);
                    } else {
                        assert(sorted[idx] == orig[k]);
                    }
                };
                assert forall |a: int, b: int| 0 <= a < b < n implies sorted[a] != sorted[b] by {
                    let pa: int = if a < j as int { a } else if a == j as int { i as int } else if a <= i as int { a - 1 } else { a };
                    let pb: int = if b < j as int { b } else if b == j as int { i as int } else if b <= i as int { b - 1 } else { b };
                    assert(sorted[a] == prev[pa]);
                    assert(sorted[b] == prev[pb]);
                    assert(pa != pb);
                };
                assert forall |a: int, b: int| 0 <= a < b < (i + 1) as int implies sorted[a] < sorted[b] by {
                    if b < j as int {
                        assert(sorted[a] == prev[a] && sorted[b] == prev[b]);
                    } else if b == j as int {
                        assert(a <= j - 1);
                        assert(sorted[a] == prev[a]);
                        if a < j - 1 {
                            assert(prev[a] < prev[j - 1]);
                        }
                        assert(prev[j - 1] <= key);
                        assert(prev[j - 1] != key);
                    } else if a < j as int {
                        assert(sorted[a] == prev[a] && sorted[b] == prev[b - 1]);
                        assert(a < b - 1 || a == b - 1);
                        if a == b - 1 {
                            // impossible since a < j < b => a <= j - 1 and b - 1 >= j => a < b - 1
                        }
                        assert(a < b - 1);
                    } else if a == j as int {
                        assert(sorted[a] == key && sorted[b] > key);
                    } else {
                        assert(sorted[a] == prev[a - 1] && sorted[b] == prev[b - 1]);
                    }
                };
            }
            i = i + 1;
        }

        let mut min_diff: i32 = sorted[1] - sorted[0];
        assert(consec_diff(sorted@, 0) == min_diff);
        let mut i: usize = 2;
        while i < n
            invariant
                2 <= i <= n,
                n == sorted.len(),
                2 <= n <= 100_000,
                forall |k: int| 0 <= k < n ==> -1_000_000 <= #[trigger] sorted[k] <= 1_000_000,
                forall |a: int, b: int| 0 <= a < b < n ==> sorted[a] < sorted[b],
                min_diff >= 1,
                forall |k: int| 0 <= k < i - 1 ==> #[trigger] consec_diff(sorted@, k) >= min_diff,
                exists |k: int| 0 <= k < i - 1 && #[trigger] consec_diff(sorted@, k) == min_diff,
            decreases n - i,
        {
            let diff = sorted[i] - sorted[i - 1];
            if diff < min_diff {
                min_diff = diff;
            }
            proof {
                assert(consec_diff(sorted@, (i - 1) as int) == diff);
            }
            i = i + 1;
        }

        let mut result: Vec<Vec<i32>> = Vec::new();
        let mut i: usize = 1;
        while i < n
            invariant
                1 <= i <= n,
                n == sorted.len(),
                2 <= n <= 100_000,
                forall |k: int| 0 <= k < n ==> -1_000_000 <= #[trigger] sorted[k] <= 1_000_000,
                forall |a: int, b: int| 0 <= a < b < n ==> sorted[a] < sorted[b],
                forall |k: int| 0 <= k < n ==> #[trigger] seq_contains(orig, sorted[k]),
                min_diff >= 1,
                forall |k: int| 0 <= k < n - 1 ==> #[trigger] consec_diff(sorted@, k) >= min_diff,
                exists |k: int| 0 <= k < n - 1 && #[trigger] consec_diff(sorted@, k) == min_diff,
                forall |r: int| 0 <= r < result.len() ==> (#[trigger] result[r]).len() == 2,
                forall |r: int| 0 <= r < result.len() ==> (#[trigger] result[r])[0] < result[r][1],
                forall |r: int| 0 <= r < result.len() ==> (#[trigger] result[r])[1] - result[r][0] == min_diff,
                forall |r: int| 0 <= r < result.len() ==> #[trigger] seq_contains(orig, result[r][0]),
                forall |r: int| 0 <= r < result.len() ==> #[trigger] seq_contains(orig, result[r][1]),
                forall |r: int| 0 <= r < result.len() ==> (#[trigger] result[r])[0] < sorted[i - 1],
                forall |r1: int, r2: int| 0 <= r1 < r2 < result.len() ==> (#[trigger] result[r1])[0] < (#[trigger] result[r2])[0],
                forall |k: int| 0 <= k < i - 1 && #[trigger] consec_diff(sorted@, k) == min_diff ==> has_pair(result@, sorted[k], sorted[k + 1]),
            decreases n - i,
        {
            let ghost prev_res = result@;
            if sorted[i] - sorted[i - 1] == min_diff {
                let pair: Vec<i32> = vec![sorted[i - 1], sorted[i]];
                result.push(pair);
                proof {
                    assert(result@[result@.len() - 1][0] == sorted[i - 1]);
                    assert(result@[result@.len() - 1][1] == sorted[i as int]);
                }
            }
            proof {
                assert forall |r: int| 0 <= r < result.len() implies (#[trigger] result[r])[0] < sorted[i as int] by {
                    if sorted[i as int] - sorted[i - 1] == min_diff && r == result.len() - 1 {
                        assert(result[r][0] == sorted[i - 1] < sorted[i as int]);
                    } else {
                        assert(result[r][0] < sorted[i - 1] || result[r][0] == sorted[i - 1]);
                        assert(sorted[i - 1] < sorted[i as int]);
                    }
                };
                assert forall |k: int| 0 <= k < i && #[trigger] consec_diff(sorted@, k) == min_diff
                implies has_pair(result@, sorted[k], sorted[k + 1]) by {
                    if k < i - 1 {
                        assert(has_pair(prev_res, sorted[k], sorted[k + 1]));
                        let r = choose |r: int| 0 <= r < prev_res.len() && prev_res[r][0] == sorted[k] && prev_res[r][1] == sorted[k + 1];
                        assert(result@[r][0] == sorted[k] && result@[r][1] == sorted[k + 1]);
                    } else {
                        assert(k == i - 1);
                        assert(sorted[i as int] - sorted[i - 1] == min_diff);
                        assert(result@[result@.len() - 1][0] == sorted[k] && result@[result@.len() - 1][1] == sorted[k + 1]);
                    }
                };
            }
            i = i + 1;
        }

        proof {
            let witness_k = choose |k: int| 0 <= k < n - 1 && #[trigger] consec_diff(sorted@, k) == min_diff;
            assert(has_pair(result@, sorted[witness_k], sorted[witness_k + 1]));
            assert(result.len() >= 1);
            assert(result[0][1] - result[0][0] == min_diff);

            assert forall |p: int, q: int| 0 <= p < q < orig.len() implies
                #[trigger] abs_diff(orig[p] as int, orig[q] as int) >= (result[0][1] - result[0][0]) as int
            by {
                assert(seq_contains(sorted@, orig[p]));
                assert(seq_contains(sorted@, orig[q]));
                let up = choose |u: int| 0 <= u < n && sorted[u] == orig[p];
                let uq = choose |u: int| 0 <= u < n && sorted[u] == orig[q];
                assert(up != uq);
                if up < uq {
                    assert(consec_diff(sorted@, up) >= min_diff);
                    if up + 1 < uq {
                        assert(sorted[up + 1] < sorted[uq]);
                    }
                } else {
                    assert(consec_diff(sorted@, uq) >= min_diff);
                    if uq + 1 < up {
                        assert(sorted[uq + 1] < sorted[up]);
                    }
                }
            };

            assert forall |p: int, q: int| 0 <= p < orig.len() && 0 <= q < orig.len()
                && orig[p] < orig[q]
                && #[trigger] abs_diff(orig[p] as int, orig[q] as int) == (result[0][1] - result[0][0]) as int
            implies has_pair(result@, orig[p], orig[q])
            by {
                assert(seq_contains(sorted@, orig[p]));
                assert(seq_contains(sorted@, orig[q]));
                let up = choose |u: int| 0 <= u < n && sorted[u] == orig[p];
                let uq = choose |u: int| 0 <= u < n && sorted[u] == orig[q];
                assert(up < uq);
                assert(consec_diff(sorted@, up) >= min_diff);
                if up + 1 < uq {
                    assert(sorted[up + 1] < sorted[uq]);
                    assert(sorted[uq] - sorted[up] > min_diff);
                }
                assert(uq == up + 1);
                assert(consec_diff(sorted@, up) == min_diff);
                assert(has_pair(result@, sorted[up], sorted[up + 1]));
            };
        }

        result
    }
}

}
