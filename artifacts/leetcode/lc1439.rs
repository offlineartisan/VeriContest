use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn count_sums(mat: Seq<Vec<i32>>, row: int, col: int, remaining: int) -> nat
    decreases mat.len() - row, (if 0 <= row < mat.len() as int { mat[row].len() - col } else { 0 })
{
    if row >= mat.len() as int {
        if remaining >= 0 { 1 } else { 0 }
    } else if row < 0 || col >= mat[row].len() as int {
        0
    } else {
        count_sums(mat, row + 1, 0, remaining - mat[row][col] as int) +
        count_sums(mat, row, col + 1, remaining)
    }
}

pub open spec fn total_combos(mat: Seq<Vec<i32>>, row: int) -> int
    decreases mat.len() - row
{
    if row >= mat.len() as int { 1 }
    else { mat[row].len() as int * total_combos(mat, row + 1) }
}

pub open spec fn min_spec(a: int, b: int) -> int {
    if a <= b { a } else { b }
}

pub open spec fn sorted_asc(s: Seq<int>) -> bool {
    forall|i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j]
}

pub open spec fn merge_seq(a: Seq<int>, b: Seq<int>) -> Seq<int>
    decreases a.len() + b.len()
{
    if a.len() == 0 {
        b
    } else if b.len() == 0 {
        a
    } else if a[0] <= b[0] {
        seq![a[0]] + merge_seq(a.drop_first(), b)
    } else {
        seq![b[0]] + merge_seq(a, b.drop_first())
    }
}

pub open spec fn all_between(s: Seq<int>, lo: int, hi: int) -> bool {
    forall|i: int| 0 <= i < s.len() ==> lo <= #[trigger] s[i] <= hi
}

pub open spec fn merge_capped(a: Seq<int>, b: Seq<int>, cap: int) -> Seq<int> {
    merge_seq(a, b).take(min_spec(cap, merge_seq(a, b).len() as int))
}

pub open spec fn shift_seq(s: Seq<int>, shift: int) -> Seq<int> {
    s.map_values(|e: int| shift + e)
}

pub open spec fn fold_cols(mat: Seq<Vec<i32>>, row: int, col: int, tail: Seq<int>, cap: int) -> Seq<int>
    decreases (if 0 <= row < mat.len() && col <= mat[row].len() { mat[row].len() - col } else { 0 }),
{
    if !(0 <= row < mat.len()) || col >= mat[row].len() {
        Seq::<int>::empty()
    } else {
        merge_capped(shift_seq(tail, mat[row][col] as int), fold_cols(mat, row, col + 1, tail, cap), cap)
    }
}

pub open spec fn capped_sums(mat: Seq<Vec<i32>>, row: int, cap: int) -> Seq<int>
    decreases mat.len() - row,
{
    if row >= mat.len() {
        seq![0int].take(min_spec(cap, 1))
    } else {
        fold_cols(mat, row, 0, capped_sums(mat, row + 1, cap), cap)
    }
}

pub open spec fn to_int_seq(s: Seq<i32>) -> Seq<int> {
    s.map_values(|x: i32| x as int)
}

proof fn lemma_filter_cons(x: int, rest: Seq<int>, p: spec_fn(int) -> bool)
    ensures
        (seq![x] + rest).filter(p).len()
            == (if p(x) { 1nat } else { 0nat }) + rest.filter(p).len(),
    decreases rest.len(),
{
    reveal_with_fuel(Seq::filter, 2);
    if rest.len() == 0 {
        assert(seq![x] + rest =~= seq![x]);
        assert(seq![x].drop_last() =~= Seq::<int>::empty());
        assert(seq![x].last() == x);
        assert(rest =~= Seq::<int>::empty());
        assert(Seq::<int>::empty().filter(p) =~= Seq::<int>::empty());
        assert(seq![x].filter(p) == if p(x) { Seq::<int>::empty().push(x) } else { Seq::<int>::empty() });
        assert(seq![x].filter(p).len() == if p(x) { 1nat } else { 0nat });
    } else {
        let r1 = rest.drop_last();
        let s = seq![x] + rest;
        assert(s.drop_last() =~= seq![x] + r1);
        assert(s.last() == rest.last());
        lemma_filter_cons(x, r1, p);
        assert(s.filter(p).len() == s.drop_last().filter(p).len() + if p(s.last()) { 1nat } else { 0nat });
        assert(rest.filter(p).len() == r1.filter(p).len() + if p(rest.last()) { 1nat } else { 0nat });
    }
}

proof fn lemma_merge_seq_props(a: Seq<int>, b: Seq<int>, lo: int, hi: int)
    requires
        sorted_asc(a),
        sorted_asc(b),
        all_between(a, lo, hi),
        all_between(b, lo, hi),
    ensures
        merge_seq(a, b).len() == a.len() + b.len(),
        sorted_asc(merge_seq(a, b)),
        all_between(merge_seq(a, b), lo, hi),
        a.len() > 0 && b.len() > 0 ==> merge_seq(a, b)[0] == min_spec(a[0], b[0]),
        a.len() > 0 && b.len() == 0 ==> merge_seq(a, b)[0] == a[0],
        a.len() == 0 && b.len() > 0 ==> merge_seq(a, b)[0] == b[0],
    decreases a.len() + b.len(),
{
    if a.len() == 0 || b.len() == 0 {
    } else if a[0] <= b[0] {
        let a1 = a.drop_first();
        assert(sorted_asc(a1));
        assert(all_between(a1, lo, hi));
        lemma_merge_seq_props(a1, b, lo, hi);
        let m = merge_seq(a1, b);
        let res = seq![a[0]] + m;
        assert(res == merge_seq(a, b));
        assert forall|i: int, j: int| 0 <= i <= j < res.len() implies res[i] <= res[j] by {
            if i == 0 && j > 0 {
                assert(m[0] <= m[j - 1]);
                if a1.len() > 0 {
                    assert(a[0] <= a1[0]);
                }
            } else if i > 0 {
                assert(m[i - 1] <= m[j - 1]);
            }
        }
        assert forall|i: int| 0 <= i < res.len() implies lo <= #[trigger] res[i] <= hi by {
            if i > 0 {
                assert(res[i] == m[i - 1]);
            }
        }
    } else {
        let b1 = b.drop_first();
        assert(sorted_asc(b1));
        assert(all_between(b1, lo, hi));
        lemma_merge_seq_props(a, b1, lo, hi);
        let m = merge_seq(a, b1);
        let res = seq![b[0]] + m;
        assert(res == merge_seq(a, b));
        assert forall|i: int, j: int| 0 <= i <= j < res.len() implies res[i] <= res[j] by {
            if i == 0 && j > 0 {
                assert(m[0] <= m[j - 1]);
                if b1.len() > 0 {
                    assert(b[0] <= b1[0]);
                }
            } else if i > 0 {
                assert(m[i - 1] <= m[j - 1]);
            }
        }
        assert forall|i: int| 0 <= i < res.len() implies lo <= #[trigger] res[i] <= hi by {
            if i > 0 {
                assert(res[i] == m[i - 1]);
            }
        }
    }
}

proof fn lemma_merge_seq_filter(a: Seq<int>, b: Seq<int>, p: spec_fn(int) -> bool)
    ensures
        merge_seq(a, b).filter(p).len()
            == a.filter(p).len() + b.filter(p).len(),
    decreases a.len() + b.len(),
{
    if a.len() == 0 {
        reveal(Seq::filter);
        assert(a.filter(p).len() == 0);
    } else if b.len() == 0 {
        reveal(Seq::filter);
        assert(b.filter(p).len() == 0);
    } else if a[0] <= b[0] {
        let a1 = a.drop_first();
        assert(seq![a[0]] + a1 =~= a);
        lemma_filter_cons(a[0], a1, p);
        lemma_filter_cons(a[0], merge_seq(a1, b), p);
        lemma_merge_seq_filter(a1, b, p);
    } else {
        let b1 = b.drop_first();
        assert(seq![b[0]] + b1 =~= b);
        lemma_filter_cons(b[0], b1, p);
        lemma_filter_cons(b[0], merge_seq(a, b1), p);
        lemma_merge_seq_filter(a, b1, p);
    }
}

proof fn lemma_sorted_filter_empty(s: Seq<int>, p: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> !p(s[i]),
    ensures
        s.filter(p).len() == 0,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        lemma_sorted_filter_empty(s.drop_last(), p);
    }
}

proof fn lemma_sorted_filter_all(s: Seq<int>, p: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> p(s[i]),
    ensures
        s.filter(p).len() == s.len(),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        lemma_sorted_filter_all(s.drop_last(), p);
    }
}

proof fn lemma_sorted_take_filter(s: Seq<int>, m: int, bound: int, p: spec_fn(int) -> bool)
    requires
        sorted_asc(s),
        0 <= m <= s.len(),
        forall|v: int| #[trigger] p(v) == (v <= bound),
    ensures
        s.take(m).filter(p).len()
            == min_spec(s.filter(p).len() as int, m),
    decreases s.len(),
{
    if m == 0 {
        reveal(Seq::filter);
        assert(s.take(0) =~= Seq::<int>::empty());
    } else if s.len() == 0 {
    } else if s[0] <= bound {
        let s1 = s.drop_first();
        assert(seq![s[0]] + s1 =~= s);
        assert(seq![s[0]] + s1.take(m - 1) =~= s.take(m));
        lemma_filter_cons(s[0], s1, p);
        lemma_filter_cons(s[0], s1.take(m - 1), p);
        assert(sorted_asc(s1));
        lemma_sorted_take_filter(s1, m - 1, bound, p);
    } else {
        assert forall|i: int| 0 <= i < s.len() implies !p(s[i]) by {
            assert(s[0] <= s[i]);
        }
        assert forall|i: int| 0 <= i < s.take(m).len() implies !p(s.take(m)[i]) by {
            assert(s.take(m)[i] == s[i]);
        }
        lemma_sorted_filter_empty(s, p);
        lemma_sorted_filter_empty(s.take(m), p);
    }
}

proof fn lemma_shift_seq_props(s: Seq<int>, shift: int, lo: int, hi: int)
    requires
        sorted_asc(s),
        all_between(s, lo, hi),
    ensures
        shift_seq(s, shift).len() == s.len(),
        sorted_asc(shift_seq(s, shift)),
        all_between(shift_seq(s, shift), lo + shift, hi + shift),
{
    let sh = shift_seq(s, shift);
    assert forall|i: int, j: int| 0 <= i <= j < sh.len() implies sh[i] <= sh[j] by {
        assert(s[i] <= s[j]);
    }
    assert forall|i: int| 0 <= i < sh.len() implies lo + shift <= #[trigger] sh[i] <= hi + shift by {
        assert(lo <= s[i] <= hi);
    }
}

proof fn lemma_shift_seq_filter(s: Seq<int>, shift: int, bound: int, p: spec_fn(int) -> bool, q: spec_fn(int) -> bool)
    requires
        forall|v: int| #[trigger] p(v) == (v <= bound),
        forall|v: int| #[trigger] q(v) == (v <= bound - shift),
    ensures
        shift_seq(s, shift).filter(p).len() == s.filter(q).len(),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let s1 = s.drop_last();
        assert(shift_seq(s, shift).drop_last() =~= shift_seq(s1, shift));
        assert(shift_seq(s, shift).last() == shift + s.last());
        lemma_shift_seq_filter(s1, shift, bound, p, q);
    }
}

proof fn lemma_fold_cols_props(mat: Seq<Vec<i32>>, row: int, col: int, tail: Seq<int>, cap: int, hi: int)
    requires
        0 <= row < mat.len(),
        0 <= col <= mat[row].len(),
        0 <= cap,
        0 <= hi,
        forall|j: int| 0 <= j < mat[row].len() ==> 1 <= #[trigger] mat[row][j] <= 5000,
        sorted_asc(tail),
        all_between(tail, 0, hi),
        tail.len() <= cap,
    ensures
        fold_cols(mat, row, col, tail, cap).len() == min_spec((mat[row].len() - col) * tail.len(), cap),
        sorted_asc(fold_cols(mat, row, col, tail, cap)),
        all_between(fold_cols(mat, row, col, tail, cap), 0, hi + 5000),
    decreases mat[row].len() - col,
{
    if col >= mat[row].len() {
    } else {
        lemma_fold_cols_props(mat, row, col + 1, tail, cap, hi);
        let sh = shift_seq(tail, mat[row][col] as int);
        lemma_shift_seq_props(tail, mat[row][col] as int, 0, hi);
        assert(all_between(sh, 0, hi + 5000));
        let rest = fold_cols(mat, row, col + 1, tail, cap);
        lemma_merge_seq_props(sh, rest, 0, hi + 5000);
        let m = merge_seq(sh, rest);
        let k = min_spec(cap, m.len() as int);
        let res = m.take(k);
        assert(res == fold_cols(mat, row, col, tail, cap));
        assert(sorted_asc(res));
        assert forall|i: int| 0 <= i < res.len() implies 0 <= #[trigger] res[i] <= hi + 5000 by {
            assert(res[i] == m[i]);
        }
        assert((mat[row].len() - col) * tail.len() == tail.len() + (mat[row].len() - (col + 1)) * tail.len()) by (nonlinear_arith);
    }
}

proof fn lemma_capped_sums_props(mat: Seq<Vec<i32>>, row: int, cap: int)
    requires
        0 <= row <= mat.len(),
        mat.len() <= 40,
        0 <= cap <= 200,
        forall|i: int| 0 <= i < mat.len() ==> (#[trigger] mat[i]).len() >= 1 && mat[i].len() <= 40,
        forall|i: int, j: int| 0 <= i < mat.len() && 0 <= j < mat[i].len() ==>
            1 <= #[trigger] mat[i][j] <= 5000,
    ensures
        capped_sums(mat, row, cap).len() == min_spec(total_combos(mat, row), cap),
        sorted_asc(capped_sums(mat, row, cap)),
        all_between(capped_sums(mat, row, cap), 0, (mat.len() - row) * 5000),
    decreases mat.len() - row,
{
    if row >= mat.len() {
    } else {
        lemma_capped_sums_props(mat, row + 1, cap);
        let tail = capped_sums(mat, row + 1, cap);
        lemma_fold_cols_props(mat, row, 0, tail, cap, (mat.len() - (row + 1)) * 5000);
        let cols = mat[row].len() as int;
        let t = total_combos(mat, row + 1);
        assert(min_spec(cols * min_spec(t, cap), cap) == min_spec(cols * t, cap)) by (nonlinear_arith)
            requires cols >= 1, t >= 0, cap >= 0;
    }
}

proof fn lemma_fold_cols_filter(mat: Seq<Vec<i32>>, row: int, col: int, tail: Seq<int>, cap: int, bound: int, p: spec_fn(int) -> bool)
    requires
        0 <= row < mat.len(),
        0 <= col <= mat[row].len(),
        0 <= cap,
        forall|j: int| 0 <= j < mat[row].len() ==> 1 <= #[trigger] mat[row][j] <= 5000,
        sorted_asc(tail),
        all_between(tail, 0, 1_000_000),
        tail.len() <= cap,
        forall|v: int| #[trigger] p(v) == (v <= bound),
        forall|x: int, q: spec_fn(int) -> bool|
            (forall|v: int| #[trigger] q(v) == (v <= x))
            ==> #[trigger] tail.filter(q).len() == min_spec(#[trigger] count_sums(mat, row + 1, 0, x) as int, cap),
    ensures
        fold_cols(mat, row, col, tail, cap).filter(p).len()
            == min_spec(count_sums(mat, row, col, bound) as int, cap),
    decreases mat[row].len() - col,
{
    if col >= mat[row].len() {
        reveal(Seq::filter);
    } else {
        lemma_fold_cols_filter(mat, row, col + 1, tail, cap, bound, p);
        lemma_fold_cols_props(mat, row, col + 1, tail, cap, 1_000_000);
        let sh = shift_seq(tail, mat[row][col] as int);
        lemma_shift_seq_props(tail, mat[row][col] as int, 0, 1_000_000);
        let x = bound - mat[row][col] as int;
        let q = |v: int| v <= x;
        lemma_shift_seq_filter(tail, mat[row][col] as int, bound, p, q);
        assert(tail.filter(q).len() == min_spec(count_sums(mat, row + 1, 0, x) as int, cap));
        let rest = fold_cols(mat, row, col + 1, tail, cap);
        lemma_merge_seq_props(sh, rest, 0, 1_005_000);
        lemma_merge_seq_filter(sh, rest, p);
        let m = merge_seq(sh, rest);
        lemma_sorted_take_filter(m, min_spec(cap, m.len() as int), bound, p);
        m.lemma_filter_len(p);
    }
}

proof fn lemma_capped_sums_filter(mat: Seq<Vec<i32>>, row: int, cap: int, bound: int, p: spec_fn(int) -> bool)
    requires
        0 <= row <= mat.len(),
        mat.len() <= 40,
        0 <= cap <= 200,
        forall|i: int| 0 <= i < mat.len() ==> (#[trigger] mat[i]).len() >= 1 && mat[i].len() <= 40,
        forall|i: int, j: int| 0 <= i < mat.len() && 0 <= j < mat[i].len() ==>
            1 <= #[trigger] mat[i][j] <= 5000,
        forall|v: int| #[trigger] p(v) == (v <= bound),
    ensures
        capped_sums(mat, row, cap).filter(p).len()
            == min_spec(count_sums(mat, row, 0, bound) as int, cap),
    decreases mat.len() - row,
{
    if row >= mat.len() {
        reveal_with_fuel(Seq::filter, 2);
        if cap == 0 {
            assert(seq![0int].take(0) =~= Seq::<int>::empty());
            assert(Seq::<int>::empty().filter(p) =~= Seq::<int>::empty());
        } else {
            assert(seq![0int].take(1) =~= seq![0int]);
            assert(seq![0int].drop_last() =~= Seq::<int>::empty());
            assert(seq![0int].last() == 0int);
            assert(Seq::<int>::empty().filter(p) =~= Seq::<int>::empty());
            assert(p(0int) == (0 <= bound));
            assert(seq![0int].filter(p) == if p(0int) { Seq::<int>::empty().push(0int) } else { Seq::<int>::empty() });
            assert(seq![0int].filter(p).len() == if 0 <= bound { 1nat } else { 0nat });
        }
    } else {
        lemma_capped_sums_props(mat, row + 1, cap);
        let tail = capped_sums(mat, row + 1, cap);
        assert forall|x: int, q: spec_fn(int) -> bool|
            (forall|v: int| #[trigger] q(v) == (v <= x))
            implies #[trigger] tail.filter(q).len() == min_spec(#[trigger] count_sums(mat, row + 1, 0, x) as int, cap) by {
            lemma_capped_sums_filter(mat, row + 1, cap, x, q);
        }
        lemma_fold_cols_filter(mat, row, 0, tail, cap, bound, p);
    }
}

fn merge_capped_exec(a: &Vec<i32>, b: &Vec<i32>, cap: usize) -> (result: Vec<i32>)
    requires
        sorted_asc(to_int_seq(a@)),
        sorted_asc(to_int_seq(b@)),
        a.len() <= 1000,
        b.len() <= 1000,
    ensures
        to_int_seq(result@) == merge_capped(to_int_seq(a@), to_int_seq(b@), cap as int),
{
    let mut result: Vec<i32> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = 0;
    proof {
        assert(to_int_seq(a@).skip(0) =~= to_int_seq(a@));
        assert(to_int_seq(b@).skip(0) =~= to_int_seq(b@));
        assert(to_int_seq(result@) + merge_seq(to_int_seq(a@), to_int_seq(b@)) =~= merge_seq(to_int_seq(a@), to_int_seq(b@)));
    }
    while result.len() < cap && (i < a.len() || j < b.len())
        invariant
            a.len() <= 1000,
            b.len() <= 1000,
            0 <= i <= a.len(),
            0 <= j <= b.len(),
            result.len() == i + j,
            result.len() <= cap,
            to_int_seq(result@) + merge_seq(to_int_seq(a@).skip(i as int), to_int_seq(b@).skip(j as int))
                == merge_seq(to_int_seq(a@), to_int_seq(b@)),
        decreases (a.len() - i) + (b.len() - j),
    {
        if j >= b.len() || (i < a.len() && a[i] <= b[j]) {
            proof {
                let sa = to_int_seq(a@).skip(i as int);
                let sb = to_int_seq(b@).skip(j as int);
                assert(sa.len() > 0 && sa[0] == a[i as int] as int);
                assert(sa.drop_first() =~= to_int_seq(a@).skip((i + 1) as int));
                if j < b.len() {
                    assert(sb.len() > 0 && sb[0] == b[j as int] as int);
                } else {
                    assert(sb.len() == 0);
                }
                assert(merge_seq(sa, sb) =~= seq![a[i as int] as int] + merge_seq(sa.drop_first(), sb));
                assert(to_int_seq(result@.push(a[i as int])) =~= to_int_seq(result@) + seq![a[i as int] as int]);
                assert(to_int_seq(result@.push(a[i as int])) + merge_seq(sa.drop_first(), sb)
                    =~= to_int_seq(result@) + merge_seq(sa, sb));
            }
            result.push(a[i]);
            i += 1;
        } else {
            proof {
                let sa = to_int_seq(a@).skip(i as int);
                let sb = to_int_seq(b@).skip(j as int);
                assert(sb.len() > 0 && sb[0] == b[j as int] as int);
                assert(sb.drop_first() =~= to_int_seq(b@).skip((j + 1) as int));
                if i < a.len() {
                    assert(sa.len() > 0 && sa[0] == a[i as int] as int);
                } else {
                    assert(sa.len() == 0);
                }
                assert(merge_seq(sa, sb) =~= seq![b[j as int] as int] + merge_seq(sa, sb.drop_first()));
                assert(to_int_seq(result@.push(b[j as int])) =~= to_int_seq(result@) + seq![b[j as int] as int]);
                assert(to_int_seq(result@.push(b[j as int])) + merge_seq(sa, sb.drop_first())
                    =~= to_int_seq(result@) + merge_seq(sa, sb));
            }
            result.push(b[j]);
            j += 1;
        }
    }
    proof {
        let m = merge_seq(to_int_seq(a@), to_int_seq(b@));
        let r = to_int_seq(result@);
        if i == a.len() && j == b.len() {
            assert(to_int_seq(a@).skip(i as int).len() == 0);
            assert(to_int_seq(b@).skip(j as int).len() == 0);
            assert(r =~= m);
        }
        assert(r =~= m.take(min_spec(cap as int, m.len() as int)));
    }
    result
}

fn shift_exec(s: &Vec<i32>, shift: i32) -> (result: Vec<i32>)
    requires
        all_between(to_int_seq(s@), 0, 1_000_000),
        0 <= shift <= 5000,
    ensures
        to_int_seq(result@) == shift_seq(to_int_seq(s@), shift as int),
{
    let mut result: Vec<i32> = Vec::new();
    let mut idx: usize = 0;
    while idx < s.len()
        invariant
            all_between(to_int_seq(s@), 0, 1_000_000),
            0 <= shift <= 5000,
            0 <= idx <= s.len(),
            result.len() == idx,
            forall|k: int| 0 <= k < idx ==> result[k] as int == s[k] as int + shift as int,
        decreases s.len() - idx,
    {
        proof {
            assert(to_int_seq(s@)[idx as int] == s[idx as int] as int);
        }
        result.push(s[idx] + shift);
        idx += 1;
    }
    proof {
        assert(to_int_seq(result@) =~= shift_seq(to_int_seq(s@), shift as int));
    }
    result
}

fn fold_cols_exec(mat: &Vec<Vec<i32>>, row: usize, tail: &Vec<i32>, cap: usize) -> (result: Vec<i32>)
    requires
        row < mat.len(),
        mat.len() <= 40,
        cap <= 200,
        forall|i: int| 0 <= i < mat.len() ==> (#[trigger] mat[i]).len() >= 1 && mat[i].len() <= 40,
        forall|i: int, j: int| 0 <= i < mat.len() && 0 <= j < mat[i].len() ==>
            1 <= #[trigger] mat[i][j] <= 5000,
        forall|i: int, j: int| 0 <= i < mat.len() && 0 <= j < mat[i].len() - 1 ==>
            #[trigger] mat[i][j] <= mat[i][j + 1],
        to_int_seq(tail@) == capped_sums(mat@, row as int + 1, cap as int),
    ensures
        to_int_seq(result@) == fold_cols(mat@, row as int, 0, to_int_seq(tail@), cap as int),
{
    let n = mat[row].len();
    let mut acc: Vec<i32> = Vec::new();
    let mut c: usize = n;
    proof {
        lemma_capped_sums_props(mat@, row as int + 1, cap as int);
        assert(to_int_seq(acc@) =~= fold_cols(mat@, row as int, n as int, to_int_seq(tail@), cap as int));
    }
    while c > 0
        invariant
            row < mat.len(),
            mat.len() <= 40,
            cap <= 200,
            n == mat[row as int].len(),
            0 <= c <= n,
            forall|i: int| 0 <= i < mat.len() ==> (#[trigger] mat[i]).len() >= 1 && mat[i].len() <= 40,
            forall|i: int, j: int| 0 <= i < mat.len() && 0 <= j < mat[i].len() ==>
                1 <= #[trigger] mat[i][j] <= 5000,
            to_int_seq(tail@) == capped_sums(mat@, row as int + 1, cap as int),
            sorted_asc(to_int_seq(tail@)),
            all_between(to_int_seq(tail@), 0, (mat.len() - (row as int + 1)) * 5000),
            tail.len() <= cap,
            to_int_seq(acc@) == fold_cols(mat@, row as int, c as int, to_int_seq(tail@), cap as int),
        decreases c,
    {
        c -= 1;
        proof {
            assert(all_between(to_int_seq(tail@), 0, 1_000_000));
            lemma_fold_cols_props(mat@, row as int, (c + 1) as int, to_int_seq(tail@), cap as int, (mat.len() - (row as int + 1)) * 5000);
        }
        let shifted = shift_exec(tail, mat[row][c]);
        proof {
            lemma_shift_seq_props(to_int_seq(tail@), mat[row as int][c as int] as int, 0, (mat.len() - (row as int + 1)) * 5000);
        }
        acc = merge_capped_exec(&shifted, &acc, cap);
    }
    acc
}

fn capped_sums_exec(mat: &Vec<Vec<i32>>, cap: usize) -> (result: Vec<i32>)
    requires
        1 <= mat.len() <= 40,
        cap <= 200,
        forall|i: int| 0 <= i < mat.len() ==> (#[trigger] mat[i]).len() >= 1 && mat[i].len() <= 40,
        forall|i: int, j: int| 0 <= i < mat.len() && 0 <= j < mat[i].len() ==>
            1 <= #[trigger] mat[i][j] <= 5000,
        forall|i: int, j: int| 0 <= i < mat.len() && 0 <= j < mat[i].len() - 1 ==>
            #[trigger] mat[i][j] <= mat[i][j + 1],
    ensures
        to_int_seq(result@) == capped_sums(mat@, 0, cap as int),
{
    let mut tail: Vec<i32> = Vec::new();
    if cap >= 1 {
        tail.push(0);
    }
    let m = mat.len();
    let mut row: usize = m;
    proof {
        assert(to_int_seq(tail@) =~= capped_sums(mat@, m as int, cap as int));
    }
    while row > 0
        invariant
            m == mat.len(),
            1 <= m <= 40,
            cap <= 200,
            0 <= row <= m,
            forall|i: int| 0 <= i < mat.len() ==> (#[trigger] mat[i]).len() >= 1 && mat[i].len() <= 40,
            forall|i: int, j: int| 0 <= i < mat.len() && 0 <= j < mat[i].len() ==>
                1 <= #[trigger] mat[i][j] <= 5000,
            forall|i: int, j: int| 0 <= i < mat.len() && 0 <= j < mat[i].len() - 1 ==>
                #[trigger] mat[i][j] <= mat[i][j + 1],
            to_int_seq(tail@) == capped_sums(mat@, row as int, cap as int),
        decreases row,
    {
        row -= 1;
        tail = fold_cols_exec(mat, row, &tail, cap);
    }
    tail
}

impl Solution {
    pub fn kth_smallest(mat: Vec<Vec<i32>>, k: i32) -> (result: i32)
        requires
            1 <= mat.len() <= 40,
            forall|i: int| 0 <= i < mat.len() ==> #[trigger] mat[i].len() >= 1 && mat[i].len() <= 40,
            forall|i: int| 0 <= i < mat.len() ==> (#[trigger] mat[i]).len() == mat[0].len(),
            forall|i: int, j: int| 0 <= i < mat.len() && 0 <= j < mat[i].len() ==>
                1 <= #[trigger] mat[i][j] <= 5000,
            forall|i: int, j: int| 0 <= i < mat.len() && 0 <= j < mat[i].len() - 1 ==>
                #[trigger] mat[i][j] <= mat[i][j + 1],
            1 <= k <= 200,
            k as int <= total_combos(mat@, 0),
        ensures
            count_sums(mat@, 0, 0, result as int) >= k as int,
            count_sums(mat@, 0, 0, result as int - 1) < k as int,
    {
        let l = capped_sums_exec(&mat, k as usize);
        proof {
            lemma_capped_sums_props(mat@, 0, k as int);
        }
        let ans = l[(k - 1) as usize];
        proof {
            let s = to_int_seq(l@);
            assert(s.len() == k as int);
            assert(sorted_asc(s));
            assert(s[(k - 1) as int] == ans as int);

            let p1 = |v: int| v <= ans as int;
            lemma_capped_sums_filter(mat@, 0, k as int, ans as int, p1);
            assert forall|i: int| 0 <= i < s.len() implies p1(s[i]) by {
                assert(s[i] <= s[(k - 1) as int]);
            }
            lemma_sorted_filter_all(s, p1);
            assert(count_sums(mat@, 0, 0, ans as int) >= k as int);

            let p2 = |v: int| v <= ans as int - 1;
            lemma_capped_sums_filter(mat@, 0, k as int, ans as int - 1, p2);
            reveal(Seq::filter);
            assert(s.filter(p2) == s.drop_last().filter(p2));
            s.drop_last().lemma_filter_len(p2);
            assert(s.filter(p2).len() <= k - 1);
            assert(count_sums(mat@, 0, 0, ans as int - 1) < k as int);
        }
        ans
    }
}

}
