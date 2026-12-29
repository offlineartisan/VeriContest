use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn freq_at(requests: Seq<Vec<i32>>, idx: int, k: int) -> int
        decreases requests.len() - k
    {
        if k >= requests.len() as int {
            0
        } else {
            (if requests[k]@[0] as int <= idx && idx <= requests[k]@[1] as int {
                1int
            } else {
                0int
            }) + Self::freq_at(requests, idx, k + 1)
        }
    }

    pub open spec fn freq_vec(requests: Seq<Vec<i32>>, n: int) -> Seq<int> {
        Seq::new(n as nat, |i: int| Self::freq_at(requests, i, 0))
    }

    pub open spec fn to_int_seq(s: Seq<i32>) -> Seq<int> {
        Seq::new(s.len(), |i: int| s[i] as int)
    }

    pub open spec fn dot_product_int(a: Seq<int>, b: Seq<int>, k: int) -> int
        decreases a.len() - k
    {
        if k >= a.len() as int {
            0
        } else {
            a[k] * b[k] + Self::dot_product_int(a, b, k + 1)
        }
    }

    pub open spec fn is_sorted_int(s: Seq<int>) -> bool {
        forall |i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j]
    }

    pub open spec fn count_int(s: Seq<int>, v: int) -> int
        decreases s.len()
    {
        if s.len() == 0 {
            0
        } else {
            (if s.last() == v { 1int } else { 0int })
                + Self::count_int(s.drop_last(), v)
        }
    }

    pub open spec fn is_perm_int(a: Seq<int>, b: Seq<int>) -> bool {
        a.len() == b.len()
            && forall |v: int| Self::count_int(a, v) == Self::count_int(b, v)
    }

    pub open spec fn to_int_seq_i64(s: Seq<i64>) -> Seq<int> {
        Seq::new(s.len(), |i: int| s[i] as int)
    }

    pub open spec fn count_occ(s: Seq<i32>, val: i32) -> int
        decreases s.len()
    {
        if s.len() == 0 { 0 }
        else {
            (if s.last() == val { 1int } else { 0int })
                + Self::count_occ(s.drop_last(), val)
        }
    }

    pub open spec fn is_perm(a: Seq<i32>, b: Seq<i32>) -> bool {
        a.len() == b.len()
            && forall |v: i32| Self::count_occ(a, v) == Self::count_occ(b, v)
    }

    pub open spec fn is_sorted(s: Seq<i32>) -> bool {
        forall |i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j]
    }

    pub open spec fn count_occ_i64(s: Seq<i64>, val: i64) -> int
        decreases s.len()
    {
        if s.len() == 0 { 0 }
        else {
            (if s.last() == val { 1int } else { 0int })
                + Self::count_occ_i64(s.drop_last(), val)
        }
    }

    pub open spec fn is_perm_i64(a: Seq<i64>, b: Seq<i64>) -> bool {
        a.len() == b.len()
            && forall |v: i64| Self::count_occ_i64(a, v) == Self::count_occ_i64(b, v)
    }

    pub open spec fn is_sorted_i64(s: Seq<i64>) -> bool {
        forall |i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j]
    }

    // ---- Helper spec & proof lemmas ----

    spec fn prefix_sum_i64(s: Seq<i64>, end: int) -> int
        decreases end
    {
        if end <= 0 { 0 }
        else { Self::prefix_sum_i64(s, end - 1) + s[end - 1] as int }
    }

    spec fn freq_prefix(requests: Seq<Vec<i32>>, idx: int, r: int) -> int
        decreases r
    {
        if r <= 0 { 0 }
        else {
            Self::freq_prefix(requests, idx, r - 1) +
            if requests[r - 1]@[0] as int <= idx && idx <= requests[r - 1]@[1] as int { 1int } else { 0int }
        }
    }

    spec fn dot_prefix(a: Seq<int>, b: Seq<int>, k: int) -> int
        decreases k
    {
        if k <= 0 { 0 }
        else { Self::dot_prefix(a, b, k - 1) + a[k - 1] * b[k - 1] }
    }

    proof fn lemma_count_occ_push(s: Seq<i32>, x: i32, v: i32)
        ensures
            Self::count_occ(s.push(x), v) == Self::count_occ(s, v) + (if x == v { 1int } else { 0int }),
    {
        assert(s.push(x).drop_last() =~= s);
    }

    proof fn lemma_count_occ_concat(a: Seq<i32>, b: Seq<i32>, v: i32)
        ensures
            Self::count_occ(a + b, v) == Self::count_occ(a, v) + Self::count_occ(b, v),
        decreases b.len(),
    {
        if b.len() == 0 {
            assert(a + b =~= a);
        } else {
            assert((a + b).drop_last() =~= a + b.drop_last());
            assert((a + b).last() == b.last());
            Self::lemma_count_occ_concat(a, b.drop_last(), v);
        }
    }

    proof fn lemma_merge_push_left(old_res: Seq<i32>, a: Seq<i32>, b: Seq<i32>, i: int, j: int)
        requires
            0 <= i < a.len(),
            0 <= j <= b.len(),
            Self::is_perm(old_res, a.subrange(0, i) + b.subrange(0, j)),
        ensures
            Self::is_perm(old_res.push(a[i]), a.subrange(0, i + 1) + b.subrange(0, j)),
    {
        let old_a = a.subrange(0, i);
        let old_b = b.subrange(0, j);
        let new_a = a.subrange(0, i + 1);
        assert(new_a =~= old_a.push(a[i]));
        assert forall |v: i32| Self::count_occ(old_res.push(a[i]), v) == Self::count_occ(new_a + old_b, v) by {
            Self::lemma_count_occ_push(old_res, a[i], v);
            Self::lemma_count_occ_concat(old_a, old_b, v);
            Self::lemma_count_occ_concat(new_a, old_b, v);
            Self::lemma_count_occ_push(old_a, a[i], v);
        };
    }

    proof fn lemma_merge_push_right(old_res: Seq<i32>, a: Seq<i32>, b: Seq<i32>, i: int, j: int)
        requires
            0 <= i <= a.len(),
            0 <= j < b.len(),
            Self::is_perm(old_res, a.subrange(0, i) + b.subrange(0, j)),
        ensures
            Self::is_perm(old_res.push(b[j]), a.subrange(0, i) + b.subrange(0, j + 1)),
    {
        let old_a = a.subrange(0, i);
        let old_b = b.subrange(0, j);
        let new_b = b.subrange(0, j + 1);
        assert(new_b =~= old_b.push(b[j]));
        assert forall |v: i32| Self::count_occ(old_res.push(b[j]), v) == Self::count_occ(old_a + new_b, v) by {
            Self::lemma_count_occ_push(old_res, b[j], v);
            Self::lemma_count_occ_concat(old_a, old_b, v);
            Self::lemma_count_occ_concat(old_a, new_b, v);
            Self::lemma_count_occ_push(old_b, b[j], v);
        };
    }

    proof fn lemma_sort_combine(res: Seq<i32>, sl: Seq<i32>, sr: Seq<i32>, l: Seq<i32>, r: Seq<i32>, inp: Seq<i32>)
        requires
            l + r =~= inp,
            Self::is_perm(sl, l),
            Self::is_perm(sr, r),
            Self::is_perm(res, sl + sr),
        ensures
            Self::is_perm(res, inp),
    {
        assert forall |v: i32| Self::count_occ(res, v) == Self::count_occ(inp, v) by {
            Self::lemma_count_occ_concat(sl, sr, v);
            Self::lemma_count_occ_concat(l, r, v);
        };
    }

    proof fn lemma_count_occ_i64_push(s: Seq<i64>, x: i64, v: i64)
        ensures
            Self::count_occ_i64(s.push(x), v) == Self::count_occ_i64(s, v) + (if x == v { 1int } else { 0int }),
    {
        assert(s.push(x).drop_last() =~= s);
    }

    proof fn lemma_count_occ_i64_concat(a: Seq<i64>, b: Seq<i64>, v: i64)
        ensures
            Self::count_occ_i64(a + b, v) == Self::count_occ_i64(a, v) + Self::count_occ_i64(b, v),
        decreases b.len(),
    {
        if b.len() == 0 {
            assert(a + b =~= a);
        } else {
            assert((a + b).drop_last() =~= a + b.drop_last());
            assert((a + b).last() == b.last());
            Self::lemma_count_occ_i64_concat(a, b.drop_last(), v);
        }
    }

    proof fn lemma_merge_push_left_i64(old_res: Seq<i64>, a: Seq<i64>, b: Seq<i64>, i: int, j: int)
        requires
            0 <= i < a.len(),
            0 <= j <= b.len(),
            Self::is_perm_i64(old_res, a.subrange(0, i) + b.subrange(0, j)),
        ensures
            Self::is_perm_i64(old_res.push(a[i]), a.subrange(0, i + 1) + b.subrange(0, j)),
    {
        let old_a = a.subrange(0, i);
        let old_b = b.subrange(0, j);
        let new_a = a.subrange(0, i + 1);
        assert(new_a =~= old_a.push(a[i]));
        assert forall |v: i64| Self::count_occ_i64(old_res.push(a[i]), v) == Self::count_occ_i64(new_a + old_b, v) by {
            Self::lemma_count_occ_i64_push(old_res, a[i], v);
            Self::lemma_count_occ_i64_concat(old_a, old_b, v);
            Self::lemma_count_occ_i64_concat(new_a, old_b, v);
            Self::lemma_count_occ_i64_push(old_a, a[i], v);
        };
    }

    proof fn lemma_merge_push_right_i64(old_res: Seq<i64>, a: Seq<i64>, b: Seq<i64>, i: int, j: int)
        requires
            0 <= i <= a.len(),
            0 <= j < b.len(),
            Self::is_perm_i64(old_res, a.subrange(0, i) + b.subrange(0, j)),
        ensures
            Self::is_perm_i64(old_res.push(b[j]), a.subrange(0, i) + b.subrange(0, j + 1)),
    {
        let old_a = a.subrange(0, i);
        let old_b = b.subrange(0, j);
        let new_b = b.subrange(0, j + 1);
        assert(new_b =~= old_b.push(b[j]));
        assert forall |v: i64| Self::count_occ_i64(old_res.push(b[j]), v) == Self::count_occ_i64(old_a + new_b, v) by {
            Self::lemma_count_occ_i64_push(old_res, b[j], v);
            Self::lemma_count_occ_i64_concat(old_a, old_b, v);
            Self::lemma_count_occ_i64_concat(old_a, new_b, v);
            Self::lemma_count_occ_i64_push(old_b, b[j], v);
        };
    }

    proof fn lemma_sort_combine_i64(res: Seq<i64>, sl: Seq<i64>, sr: Seq<i64>, l: Seq<i64>, r: Seq<i64>, inp: Seq<i64>)
        requires
            l + r =~= inp,
            Self::is_perm_i64(sl, l),
            Self::is_perm_i64(sr, r),
            Self::is_perm_i64(res, sl + sr),
        ensures
            Self::is_perm_i64(res, inp),
    {
        assert forall |v: i64| Self::count_occ_i64(res, v) == Self::count_occ_i64(inp, v) by {
            Self::lemma_count_occ_i64_concat(sl, sr, v);
            Self::lemma_count_occ_i64_concat(l, r, v);
        };
    }

    proof fn lemma_count_int_to_int_seq(s: Seq<i32>, v: int)
        ensures
            Self::count_int(Self::to_int_seq(s), v) ==
                if i32::MIN as int <= v && v <= i32::MAX as int {
                    Self::count_occ(s, v as i32)
                } else {
                    0int
                },
        decreases s.len(),
    {
        if s.len() > 0 {
            assert(Self::to_int_seq(s).drop_last() =~= Self::to_int_seq(s.drop_last()));
            assert(Self::to_int_seq(s).last() == s.last() as int);
            Self::lemma_count_int_to_int_seq(s.drop_last(), v);
        }
    }

    proof fn lemma_count_int_to_int_seq_i64(s: Seq<i64>, v: int)
        ensures
            Self::count_int(Self::to_int_seq_i64(s), v) ==
                if i64::MIN as int <= v && v <= i64::MAX as int {
                    Self::count_occ_i64(s, v as i64)
                } else {
                    0int
                },
        decreases s.len(),
    {
        if s.len() > 0 {
            assert(Self::to_int_seq_i64(s).drop_last() =~= Self::to_int_seq_i64(s.drop_last()));
            assert(Self::to_int_seq_i64(s).last() == s.last() as int);
            Self::lemma_count_int_to_int_seq_i64(s.drop_last(), v);
        }
    }

    proof fn lemma_count_occ_nonneg(s: Seq<i32>, v: i32)
        ensures
            Self::count_occ(s, v) >= 0,
        decreases s.len(),
    {
        if s.len() > 0 {
            Self::lemma_count_occ_nonneg(s.drop_last(), v);
        }
    }

    proof fn lemma_count_occ_contains(s: Seq<i32>, idx: int)
        requires
            0 <= idx < s.len(),
        ensures
            Self::count_occ(s, s[idx]) >= 1,
        decreases s.len(),
    {
        if idx < s.len() - 1 {
            Self::lemma_count_occ_contains(s.drop_last(), idx);
        } else {
            Self::lemma_count_occ_nonneg(s.drop_last(), s[idx]);
        }
    }

    proof fn lemma_count_occ_exists(s: Seq<i32>, v: i32) -> (idx: int)
        requires
            Self::count_occ(s, v) >= 1,
        ensures
            0 <= idx < s.len(),
            s[idx] == v,
        decreases s.len(),
    {
        if s.last() == v {
            s.len() - 1
        } else {
            Self::lemma_count_occ_exists(s.drop_last(), v)
        }
    }

    proof fn lemma_perm_bounds_i32(sorted: Seq<i32>, orig: Seq<i32>)
        requires
            Self::is_perm(sorted, orig),
            forall |i: int| 0 <= i < orig.len() ==> 0 <= #[trigger] orig[i] <= 100_000,
        ensures
            forall |i: int| 0 <= i < sorted.len() ==> 0 <= #[trigger] sorted[i] <= 100_000,
    {
        assert forall |i: int| 0 <= i < sorted.len() implies 0 <= #[trigger] sorted[i] <= 100_000 by {
            Self::lemma_count_occ_contains(sorted, i);
            let oi = Self::lemma_count_occ_exists(orig, sorted[i]);
            assert(0 <= orig[oi] <= 100_000);
        };
    }

    proof fn lemma_count_occ_i64_nonneg(s: Seq<i64>, v: i64)
        ensures
            Self::count_occ_i64(s, v) >= 0,
        decreases s.len(),
    {
        if s.len() > 0 {
            Self::lemma_count_occ_i64_nonneg(s.drop_last(), v);
        }
    }

    proof fn lemma_count_occ_i64_contains(s: Seq<i64>, idx: int)
        requires
            0 <= idx < s.len(),
        ensures
            Self::count_occ_i64(s, s[idx]) >= 1,
        decreases s.len(),
    {
        if idx < s.len() - 1 {
            Self::lemma_count_occ_i64_contains(s.drop_last(), idx);
        } else {
            Self::lemma_count_occ_i64_nonneg(s.drop_last(), s[idx]);
        }
    }

    proof fn lemma_count_occ_i64_exists(s: Seq<i64>, v: i64) -> (idx: int)
        requires
            Self::count_occ_i64(s, v) >= 1,
        ensures
            0 <= idx < s.len(),
            s[idx] == v,
        decreases s.len(),
    {
        if s.last() == v {
            s.len() - 1
        } else {
            Self::lemma_count_occ_i64_exists(s.drop_last(), v)
        }
    }

    proof fn lemma_perm_bounds_i64(sorted: Seq<i64>, orig: Seq<i64>, bound: int)
        requires
            Self::is_perm_i64(sorted, orig),
            forall |i: int| 0 <= i < orig.len() ==> 0 <= #[trigger] orig[i] <= bound,
        ensures
            forall |i: int| 0 <= i < sorted.len() ==> 0 <= #[trigger] sorted[i] <= bound,
    {
        assert forall |i: int| 0 <= i < sorted.len() implies 0 <= #[trigger] sorted[i] <= bound by {
            Self::lemma_count_occ_i64_contains(sorted, i);
            let oi = Self::lemma_count_occ_i64_exists(orig, sorted[i]);
            assert(0 <= orig[oi] <= bound);
        };
    }

    proof fn lemma_count_int_nonneg(s: Seq<int>, v: int)
        ensures
            Self::count_int(s, v) >= 0,
        decreases s.len(),
    {
        if s.len() > 0 {
            Self::lemma_count_int_nonneg(s.drop_last(), v);
        }
    }

    proof fn lemma_count_int_contains(s: Seq<int>, idx: int)
        requires
            0 <= idx < s.len(),
        ensures
            Self::count_int(s, s[idx]) >= 1,
        decreases s.len(),
    {
        if idx < s.len() - 1 {
            Self::lemma_count_int_contains(s.drop_last(), idx);
        } else {
            Self::lemma_count_int_nonneg(s.drop_last(), s[idx]);
        }
    }

    proof fn lemma_count_int_exists(s: Seq<int>, v: int) -> (idx: int)
        requires
            Self::count_int(s, v) >= 1,
        ensures
            0 <= idx < s.len(),
            s[idx] == v,
        decreases s.len(),
    {
        if s.last() == v {
            s.len() - 1
        } else {
            Self::lemma_count_int_exists(s.drop_last(), v)
        }
    }

    proof fn lemma_count_int_update(s: Seq<int>, idx: int, new_val: int, v: int)
        requires
            0 <= idx < s.len(),
        ensures
            Self::count_int(s.update(idx, new_val), v)
                == Self::count_int(s, v) - (if s[idx] == v { 1int } else { 0int }) + (if new_val == v { 1int } else { 0int }),
        decreases s.len(),
    {
        let u = s.update(idx, new_val);
        if idx == s.len() - 1 {
            assert(u.drop_last() =~= s.drop_last());
            assert(u.last() == new_val);
        } else {
            assert(u.drop_last() =~= s.drop_last().update(idx, new_val));
            assert(u.last() == s.last());
            Self::lemma_count_int_update(s.drop_last(), idx, new_val, v);
        }
    }

    proof fn lemma_dot_product_update(a: Seq<int>, b: Seq<int>, idx: int, new_val: int, k: int)
        requires
            a.len() == b.len(),
            0 <= idx < a.len(),
            0 <= k <= a.len(),
        ensures
            Self::dot_product_int(a.update(idx, new_val), b, k)
                == Self::dot_product_int(a, b, k) + if k <= idx { (new_val - a[idx]) * b[idx] } else { 0int },
        decreases a.len() - k,
    {
        if k < a.len() {
            Self::lemma_dot_product_update(a, b, idx, new_val, k + 1);
            if k == idx {
                assert(new_val * b[k] - a[k] * b[k] == (new_val - a[k]) * b[k]) by (nonlinear_arith);
            }
        }
    }

    proof fn lemma_dot_product_drop_last(a: Seq<int>, b: Seq<int>, k: int)
        requires
            a.len() == b.len(),
            a.len() > 0,
            0 <= k < a.len(),
        ensures
            Self::dot_product_int(a, b, k)
                == Self::dot_product_int(a.drop_last(), b.drop_last(), k) + a.last() * b.last(),
        decreases a.len() - 1 - k,
    {
        if k == a.len() - 1 {
            assert(Self::dot_product_int(a, b, k + 1) == 0);
            assert(Self::dot_product_int(a.drop_last(), b.drop_last(), k) == 0);
        } else {
            Self::lemma_dot_product_drop_last(a, b, k + 1);
        }
    }

    proof fn lemma_rearrangement(sv: Seq<int>, sf: Seq<int>, c: Seq<int>)
        requires
            sv.len() == sf.len(),
            c.len() == sv.len(),
            Self::is_sorted_int(sv),
            Self::is_sorted_int(sf),
            Self::is_perm_int(c, sv),
        ensures
            Self::dot_product_int(sv, sf, 0) >= Self::dot_product_int(c, sf, 0),
        decreases sv.len(),
    {
        let n = sv.len() as int;
        if n == 0 {
        } else {
            let v_max = sv[n - 1];
            Self::lemma_count_int_contains(sv, n - 1);
            let p = Self::lemma_count_int_exists(c, v_max);
            Self::lemma_count_int_contains(c, n - 1);
            let q = Self::lemma_count_int_exists(sv, c[n - 1]);
            assert(c[n - 1] == sv[q] && sv[q] <= v_max);
            assert(sf[p] <= sf[n - 1]);

            let c1 = c.update(p, c[n - 1]);
            let c2 = c1.update(n - 1, v_max);

            Self::lemma_dot_product_update(c, sf, p, c[n - 1], 0);
            Self::lemma_dot_product_update(c1, sf, n - 1, v_max, 0);
            if p == n - 1 {
                assert(c2 =~= c);
            } else {
                assert(c1[n - 1] == c[n - 1]);
                assert((c[n - 1] - v_max) * sf[p] + (v_max - c[n - 1]) * sf[n - 1]
                    == (v_max - c[n - 1]) * (sf[n - 1] - sf[p])) by (nonlinear_arith);
                assert((v_max - c[n - 1]) * (sf[n - 1] - sf[p]) >= 0) by (nonlinear_arith)
                    requires v_max >= c[n - 1], sf[n - 1] >= sf[p];
                assert(Self::dot_product_int(c2, sf, 0) >= Self::dot_product_int(c, sf, 0));
            }

            assert forall |v: int| Self::count_int(c2, v) == Self::count_int(c, v) by {
                Self::lemma_count_int_update(c, p, c[n - 1], v);
                Self::lemma_count_int_update(c1, n - 1, v_max, v);
            };
            assert(Self::is_perm_int(c2, sv));
            assert(c2.last() == sv.last());
            assert forall |v: int| Self::count_int(c2.drop_last(), v) == Self::count_int(sv.drop_last(), v) by {
                assert(Self::count_int(c2, v) == Self::count_int(sv, v));
            };
            assert(Self::is_perm_int(c2.drop_last(), sv.drop_last()));
            Self::lemma_rearrangement(sv.drop_last(), sf.drop_last(), c2.drop_last());
            Self::lemma_dot_product_drop_last(sv, sf, 0);
            Self::lemma_dot_product_drop_last(c2, sf, 0);
        }
    }

    proof fn lemma_prefix_sum_update(s: Seq<i64>, pos: int, new_val: i64, end: int)
        requires
            0 <= pos < s.len(),
            0 <= end <= s.len(),
        ensures
            Self::prefix_sum_i64(s.update(pos, new_val), end)
                == Self::prefix_sum_i64(s, end) + if pos < end { new_val as int - s[pos] as int } else { 0int },
        decreases end,
    {
        if end > 0 {
            Self::lemma_prefix_sum_update(s, pos, new_val, end - 1);
        }
    }

    proof fn lemma_prefix_sum_zeros(s: Seq<i64>, end: int)
        requires
            0 <= end <= s.len(),
            forall |k: int| 0 <= k < end ==> s[k] == 0,
        ensures
            Self::prefix_sum_i64(s, end) == 0,
        decreases end,
    {
        if end > 0 {
            Self::lemma_prefix_sum_zeros(s, end - 1);
        }
    }

    proof fn lemma_diff_step(
        d0: Seq<i64>,
        d1: Seq<i64>,
        d2: Seq<i64>,
        requests: Seq<Vec<i32>>,
        r: int,
        s: int,
        e: int,
    )
        requires
            0 <= r < requests.len(),
            requests[r]@.len() == 2,
            s == requests[r]@[0] as int,
            e == requests[r]@[1] as int,
            0 <= s <= e < d0.len(),
            d0.len() == d1.len() && d1.len() == d2.len(),
            -(r) <= d0[s] <= r,
            r < 100_000,
            d1 =~= d0.update(s, (d0[s] + 1) as i64),
            if e + 1 < d0.len() {
                -(r + 1) <= d1[e + 1] <= r + 1 && d2 =~= d1.update(e + 1, (d1[e + 1] - 1) as i64)
            } else {
                d2 =~= d1
            },
            forall |idx: int| 0 <= idx < d0.len() ==>
                Self::prefix_sum_i64(d0, idx + 1) == #[trigger] Self::freq_prefix(requests, idx, r),
        ensures
            forall |idx: int| 0 <= idx < d2.len() ==>
                Self::prefix_sum_i64(d2, idx + 1) == #[trigger] Self::freq_prefix(requests, idx, r + 1),
    {
        assert forall |idx: int| 0 <= idx < d2.len() implies
            Self::prefix_sum_i64(d2, idx + 1) == #[trigger] Self::freq_prefix(requests, idx, r + 1) by {
            assert(Self::prefix_sum_i64(d0, idx + 1) == Self::freq_prefix(requests, idx, r));
            Self::lemma_prefix_sum_update(d0, s, (d0[s] + 1) as i64, idx + 1);
            if e + 1 < d0.len() {
                Self::lemma_prefix_sum_update(d1, e + 1, (d1[e + 1] - 1) as i64, idx + 1);
            }
        };
    }

    proof fn lemma_freq_prefix_eq_at(requests: Seq<Vec<i32>>, idx: int, k: int)
        requires
            0 <= k <= requests.len(),
        ensures
            Self::freq_prefix(requests, idx, k) + Self::freq_at(requests, idx, k)
                == Self::freq_at(requests, idx, 0),
        decreases k,
    {
        if k > 0 {
            Self::lemma_freq_prefix_eq_at(requests, idx, k - 1);
        }
    }

    proof fn lemma_freq_at_bounds(requests: Seq<Vec<i32>>, idx: int, k: int)
        requires
            0 <= k <= requests.len(),
        ensures
            0 <= Self::freq_at(requests, idx, k) <= requests.len() - k,
        decreases requests.len() - k,
    {
        if k < requests.len() {
            Self::lemma_freq_at_bounds(requests, idx, k + 1);
        }
    }

    proof fn lemma_dot_prefix_eq(a: Seq<int>, b: Seq<int>, k: int)
        requires
            a.len() == b.len(),
            0 <= k <= a.len(),
        ensures
            Self::dot_prefix(a, b, k) + Self::dot_product_int(a, b, k)
                == Self::dot_product_int(a, b, 0),
        decreases k,
    {
        if k > 0 {
            Self::lemma_dot_prefix_eq(a, b, k - 1);
        }
    }

    proof fn lemma_mod_add_const(x: int, y: int)
        requires
            x >= 0,
            y >= 0,
        ensures
            ((x % 1_000_000_007) + y) % 1_000_000_007 == (x + y) % 1_000_000_007,
    {
    }

    proof fn lemma_finalize_postcondition(
        orig_nums: Seq<i32>,
        requests: Seq<Vec<i32>>,
        count: Seq<i64>,
        sorted_nums: Seq<i32>,
        sorted_count: Seq<i64>,
        result: i64,
    )
        requires
            orig_nums.len() == count.len(),
            sorted_nums.len() == orig_nums.len(),
            sorted_count.len() == orig_nums.len(),
            Self::is_sorted(sorted_nums),
            Self::is_sorted_i64(sorted_count),
            Self::is_perm(sorted_nums, orig_nums),
            Self::is_perm_i64(sorted_count, count),
            Self::to_int_seq_i64(count) =~= Self::freq_vec(requests, orig_nums.len() as int),
            result as int == Self::dot_prefix(Self::to_int_seq(sorted_nums), Self::to_int_seq_i64(sorted_count), orig_nums.len() as int) % 1_000_000_007,
        ensures
            exists |sv: Seq<int>, sf: Seq<int>|
                sv.len() == orig_nums.len()
                && sf.len() == orig_nums.len()
                && Self::is_sorted_int(sv)
                && Self::is_sorted_int(sf)
                && Self::is_perm_int(sv, Self::to_int_seq(orig_nums))
                && Self::is_perm_int(sf, Self::freq_vec(requests, orig_nums.len() as int))
                && result as int
                    == Self::dot_product_int(sv, sf, 0) % 1_000_000_007
                && forall |c: Seq<int>|
                    c.len() == sv.len() && Self::is_perm_int(c, sv)
                        ==> Self::dot_product_int(sv, sf, 0)
                            >= Self::dot_product_int(c, sf, 0),
    {
        let sv = Self::to_int_seq(sorted_nums);
        let sf = Self::to_int_seq_i64(sorted_count);
        Self::lemma_dot_prefix_eq(sv, sf, orig_nums.len() as int);
        assert(Self::dot_product_int(sv, sf, orig_nums.len() as int) == 0);
        assert(Self::is_sorted_int(sv));
        assert(Self::is_sorted_int(sf));
        assert forall |v: int| Self::count_int(sv, v) == Self::count_int(Self::to_int_seq(orig_nums), v) by {
            Self::lemma_count_int_to_int_seq(sorted_nums, v);
            Self::lemma_count_int_to_int_seq(orig_nums, v);
        };
        assert(Self::is_perm_int(sv, Self::to_int_seq(orig_nums)));
        assert forall |v: int| Self::count_int(sf, v) == Self::count_int(Self::freq_vec(requests, orig_nums.len() as int), v) by {
            Self::lemma_count_int_to_int_seq_i64(sorted_count, v);
            Self::lemma_count_int_to_int_seq_i64(count, v);
        };
        assert(Self::is_perm_int(sf, Self::freq_vec(requests, orig_nums.len() as int)));
        assert forall |c: Seq<int>| c.len() == sv.len() && Self::is_perm_int(c, sv)
            implies Self::dot_product_int(sv, sf, 0) >= #[trigger] Self::dot_product_int(c, sf, 0) by {
            Self::lemma_rearrangement(sv, sf, c);
        };
    }

    fn ms_merge(a: &Vec<i32>, b: &Vec<i32>) -> (result: Vec<i32>)
        requires Self::is_sorted(a@), Self::is_sorted(b@)
        ensures
            Self::is_sorted(result@),
            result@.len() == a@.len() + b@.len(),
            Self::is_perm(result@, a@ + b@),
    {
        let mut result: Vec<i32> = Vec::new();
        let mut i: usize = 0;
        let mut j: usize = 0;
        proof {
            assert(a@.subrange(0, 0) + b@.subrange(0, 0) =~= Seq::<i32>::empty());
        }
        while i < a.len() || j < b.len()
            invariant
                0 <= i <= a@.len(),
                0 <= j <= b@.len(),
                Self::is_sorted(a@),
                Self::is_sorted(b@),
                Self::is_sorted(result@),
                result@.len() == i + j,
                Self::is_perm(result@, a@.subrange(0, i as int) + b@.subrange(0, j as int)),
                forall |k: int| 0 <= k < result@.len() ==> (
                    (i < a@.len() ==> result@[k] <= a@[i as int])
                    && (j < b@.len() ==> result@[k] <= b@[j as int])
                ),
            decreases a@.len() - i + b@.len() - j,
        {
            if i < a.len() && (j >= b.len() || a[i] <= b[j]) {
                let ghost old_res = result@;
                result.push(a[i]);
                proof {
                    Self::lemma_merge_push_left(old_res, a@, b@, i as int, j as int);
                }
                i = i + 1;
            } else {
                let ghost old_res = result@;
                result.push(b[j]);
                proof {
                    Self::lemma_merge_push_right(old_res, a@, b@, i as int, j as int);
                }
                j = j + 1;
            }
        }
        proof {
            assert(a@.subrange(0, a@.len() as int) =~= a@);
            assert(b@.subrange(0, b@.len() as int) =~= b@);
            assert(a@.subrange(0, i as int) + b@.subrange(0, j as int) =~= a@ + b@);
        }
        result
    }

    fn ms_sort(input: &Vec<i32>) -> (result: Vec<i32>)
        ensures
            Self::is_sorted(result@),
            result@.len() == input@.len(),
            Self::is_perm(result@, input@),
        decreases input.len(),
    {
        let n = input.len();
        if n <= 1 {
            let mut result = Vec::new();
            if n == 1 {
                result.push(input[0]);
            }
            proof {
                assert(result@ =~= input@);
            }
            return result;
        }
        let mid = n / 2;
        let mut left: Vec<i32> = Vec::new();
        let mut i: usize = 0;
        while i < mid
            invariant
                0 <= i <= mid,
                mid == n / 2,
                n == input@.len(),
                left@ =~= input@.subrange(0, i as int),
            decreases mid - i,
        {
            left.push(input[i]);
            i = i + 1;
        }
        let mut right: Vec<i32> = Vec::new();
        let mut j: usize = mid;
        while j < n
            invariant
                mid <= j <= n,
                mid == n / 2,
                n == input@.len(),
                right@ =~= input@.subrange(mid as int, j as int),
            decreases n - j,
        {
            right.push(input[j]);
            j = j + 1;
        }
        let sorted_left = Self::ms_sort(&left);
        let sorted_right = Self::ms_sort(&right);
        let result = Self::ms_merge(&sorted_left, &sorted_right);
        proof {
            Self::lemma_sort_combine(result@, sorted_left@, sorted_right@, left@, right@, input@);
        }
        result
    }

    fn ms_merge_i64(a: &Vec<i64>, b: &Vec<i64>) -> (result: Vec<i64>)
        requires Self::is_sorted_i64(a@), Self::is_sorted_i64(b@)
        ensures
            Self::is_sorted_i64(result@),
            result@.len() == a@.len() + b@.len(),
            Self::is_perm_i64(result@, a@ + b@),
    {
        let mut result: Vec<i64> = Vec::new();
        let mut i: usize = 0;
        let mut j: usize = 0;
        proof {
            assert(a@.subrange(0, 0) + b@.subrange(0, 0) =~= Seq::<i64>::empty());
        }
        while i < a.len() || j < b.len()
            invariant
                0 <= i <= a@.len(),
                0 <= j <= b@.len(),
                Self::is_sorted_i64(a@),
                Self::is_sorted_i64(b@),
                Self::is_sorted_i64(result@),
                result@.len() == i + j,
                Self::is_perm_i64(result@, a@.subrange(0, i as int) + b@.subrange(0, j as int)),
                forall |k: int| 0 <= k < result@.len() ==> (
                    (i < a@.len() ==> result@[k] <= a@[i as int])
                    && (j < b@.len() ==> result@[k] <= b@[j as int])
                ),
            decreases a@.len() - i + b@.len() - j,
        {
            if i < a.len() && (j >= b.len() || a[i] <= b[j]) {
                let ghost old_res = result@;
                result.push(a[i]);
                proof {
                    Self::lemma_merge_push_left_i64(old_res, a@, b@, i as int, j as int);
                }
                i = i + 1;
            } else {
                let ghost old_res = result@;
                result.push(b[j]);
                proof {
                    Self::lemma_merge_push_right_i64(old_res, a@, b@, i as int, j as int);
                }
                j = j + 1;
            }
        }
        proof {
            assert(a@.subrange(0, a@.len() as int) =~= a@);
            assert(b@.subrange(0, b@.len() as int) =~= b@);
            assert(a@.subrange(0, i as int) + b@.subrange(0, j as int) =~= a@ + b@);
        }
        result
    }

    fn ms_sort_i64(input: &Vec<i64>) -> (result: Vec<i64>)
        ensures
            Self::is_sorted_i64(result@),
            result@.len() == input@.len(),
            Self::is_perm_i64(result@, input@),
        decreases input.len(),
    {
        let n = input.len();
        if n <= 1 {
            let mut result = Vec::new();
            if n == 1 {
                result.push(input[0]);
            }
            proof {
                assert(result@ =~= input@);
            }
            return result;
        }
        let mid = n / 2;
        let mut left: Vec<i64> = Vec::new();
        let mut i: usize = 0;
        while i < mid
            invariant
                0 <= i <= mid,
                mid == n / 2,
                n == input@.len(),
                left@ =~= input@.subrange(0, i as int),
            decreases mid - i,
        {
            left.push(input[i]);
            i = i + 1;
        }
        let mut right: Vec<i64> = Vec::new();
        let mut j: usize = mid;
        while j < n
            invariant
                mid <= j <= n,
                mid == n / 2,
                n == input@.len(),
                right@ =~= input@.subrange(mid as int, j as int),
            decreases n - j,
        {
            right.push(input[j]);
            j = j + 1;
        }
        let sorted_left = Self::ms_sort_i64(&left);
        let sorted_right = Self::ms_sort_i64(&right);
        let result = Self::ms_merge_i64(&sorted_left, &sorted_right);
        proof {
            Self::lemma_sort_combine_i64(result@, sorted_left@, sorted_right@, left@, right@, input@);
        }
        result
    }

    pub fn max_sum_range_query(nums: Vec<i32>, requests: Vec<Vec<i32>>) -> (result: i32)
        requires
            1 <= nums@.len() <= 100_000,
            forall |i: int| 0 <= i < nums@.len() ==>
                0 <= #[trigger] nums@[i] <= 100_000,
            1 <= requests@.len() <= 100_000,
            forall |i: int| 0 <= i < requests@.len() ==> (
                (#[trigger] requests@[i])@.len() == 2
                    && 0 <= requests@[i]@[0]
                    && requests@[i]@[0] <= requests@[i]@[1]
                    && (requests@[i]@[1] as int) < nums@.len() as int
            ),
        ensures
            0 <= result < 1_000_000_007,
            exists |sv: Seq<int>, sf: Seq<int>|
                sv.len() == nums@.len()
                && sf.len() == nums@.len()
                && Self::is_sorted_int(sv)
                && Self::is_sorted_int(sf)
                && Self::is_perm_int(sv, Self::to_int_seq(nums@))
                && Self::is_perm_int(sf, Self::freq_vec(requests@, nums@.len() as int))
                && result as int
                    == Self::dot_product_int(sv, sf, 0) % 1_000_000_007
                && forall |c: Seq<int>|
                    c.len() == sv.len() && Self::is_perm_int(c, sv)
                        ==> Self::dot_product_int(sv, sf, 0)
                            >= Self::dot_product_int(c, sf, 0),
    {
        let ghost orig_nums = nums@;
        let n = nums.len();
        let m = requests.len();
        let modval: i64 = 1_000_000_007;
        let mut diff: Vec<i64> = Vec::new();
        let mut z: usize = 0;
        while z < n
            invariant
                0 <= z <= n,
                n == nums@.len(),
                diff@.len() == z,
                forall |idx: int| 0 <= idx < z as int ==> diff@[idx] == 0,
            decreases n - z,
        {
            diff.push(0);
            z = z + 1;
        }
        proof {
            assert forall |idx: int| 0 <= idx < n as int implies
                Self::prefix_sum_i64(diff@, idx + 1) == #[trigger] Self::freq_prefix(requests@, idx, 0) by {
                Self::lemma_prefix_sum_zeros(diff@, idx + 1);
            };
        }
        let mut r: usize = 0;
        while r < m
            invariant
                0 <= r <= m,
                n == nums@.len(),
                m == requests@.len(),
                1 <= n <= 100_000,
                1 <= m <= 100_000,
                diff@.len() == n,
                forall |i: int| 0 <= i < m ==> (
                    (#[trigger] requests@[i])@.len() == 2
                        && 0 <= requests@[i]@[0]
                        && requests@[i]@[0] <= requests@[i]@[1]
                        && (requests@[i]@[1] as int) < n as int
                ),
                forall |idx: int| 0 <= idx < n as int ==> -(r as int) <= #[trigger] diff@[idx] <= r as int,
                forall |idx: int| 0 <= idx < n as int ==>
                    Self::prefix_sum_i64(diff@, idx + 1) == #[trigger] Self::freq_prefix(requests@, idx, r as int),
            decreases m - r,
        {
            let s = requests[r][0] as usize;
            let e = requests[r][1] as usize;
            let ghost d0 = diff@;
            diff.set(s, diff[s] + 1);
            let ghost d1 = diff@;
            if e + 1 < n {
                diff.set(e + 1, diff[e + 1] - 1);
            }
            proof {
                Self::lemma_diff_step(d0, d1, diff@, requests@, r as int, s as int, e as int);
            }
            r = r + 1;
        }
        proof {
            assert forall |idx: int| 0 <= idx < n as int implies
                Self::prefix_sum_i64(diff@, idx + 1) == #[trigger] Self::freq_at(requests@, idx, 0)
                && 0 <= Self::prefix_sum_i64(diff@, idx + 1) <= m as int by {
                assert(Self::prefix_sum_i64(diff@, idx + 1) == Self::freq_prefix(requests@, idx, m as int));
                Self::lemma_freq_prefix_eq_at(requests@, idx, m as int);
                Self::lemma_freq_at_bounds(requests@, idx, 0);
            };
        }
        let mut count: Vec<i64> = Vec::new();
        let mut running: i64 = 0;
        let mut idx: usize = 0;
        while idx < n
            invariant
                0 <= idx <= n,
                n == nums@.len(),
                m == requests@.len(),
                1 <= n <= 100_000,
                1 <= m <= 100_000,
                diff@.len() == n,
                count@.len() == idx,
                forall |k: int| 0 <= k < n as int ==> -(m as int) <= #[trigger] diff@[k] <= m as int,
                forall |k: int| 0 <= k < n as int ==>
                    Self::prefix_sum_i64(diff@, k + 1) == #[trigger] Self::freq_at(requests@, k, 0)
                    && 0 <= Self::prefix_sum_i64(diff@, k + 1) <= m as int,
                running as int == Self::prefix_sum_i64(diff@, idx as int),
                0 <= running as int <= m as int,
                forall |k: int| 0 <= k < idx as int ==>
                    (#[trigger] count@[k]) as int == Self::freq_at(requests@, k, 0)
                    && 0 <= count@[k] <= m as int,
            decreases n - idx,
        {
            proof {
                assert(Self::prefix_sum_i64(diff@, idx as int + 1) == Self::freq_at(requests@, idx as int, 0));
                assert(Self::prefix_sum_i64(diff@, idx as int + 1) == Self::prefix_sum_i64(diff@, idx as int) + diff@[idx as int] as int);
            }
            running = running + diff[idx];
            count.push(running);
            idx = idx + 1;
        }
        let nums = Self::ms_sort(&nums);
        let sorted_count = Self::ms_sort_i64(&count);
        let ghost sv = Self::to_int_seq(nums@);
        let ghost sf = Self::to_int_seq_i64(sorted_count@);
        proof {
            assert(Self::to_int_seq_i64(count@) =~= Self::freq_vec(requests@, n as int));
            Self::lemma_perm_bounds_i32(nums@, orig_nums);
            Self::lemma_perm_bounds_i64(sorted_count@, count@, m as int);
        }
        let mut result: i64 = 0;
        let mut k: usize = 0;
        while k < n
            invariant
                0 <= k <= n,
                n == nums@.len(),
                sorted_count@.len() == n,
                modval == 1_000_000_007,
                sv == Self::to_int_seq(nums@),
                sf == Self::to_int_seq_i64(sorted_count@),
                forall |i: int| 0 <= i < n as int ==> 0 <= #[trigger] nums@[i] <= 100_000,
                forall |i: int| 0 <= i < n as int ==> 0 <= #[trigger] sorted_count@[i] <= 100_000,
                0 <= result < modval,
                0 <= Self::dot_prefix(sv, sf, k as int),
                result as int == Self::dot_prefix(sv, sf, k as int) % 1_000_000_007,
            decreases n - k,
        {
            proof {
                let prod: int = (nums@[k as int] as int) * (sorted_count@[k as int] as int);
                assert(0 <= prod <= 10_000_000_000) by (nonlinear_arith)
                    requires 0 <= nums@[k as int] <= 100_000, 0 <= sorted_count@[k as int] <= 100_000,
                        prod == (nums@[k as int] as int) * (sorted_count@[k as int] as int);
                assert(sv[k as int] * sf[k as int] == prod);
                Self::lemma_mod_add_const(Self::dot_prefix(sv, sf, k as int), prod);
            }
            result = (result + nums[k] as i64 * sorted_count[k]) % modval;
            k = k + 1;
        }
        proof {
            Self::lemma_finalize_postcondition(orig_nums, requests@, count@, nums@, sorted_count@, result);
        }
        result as i32
    }
}

}
