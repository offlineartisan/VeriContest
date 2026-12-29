use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn count_pred(s: Seq<i32>, p: spec_fn(i32) -> bool) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 }
    else { (if p(s.last()) { 1int } else { 0int }) + count_pred(s.drop_last(), p) }
}

proof fn lemma_count_occ_push(s: Seq<i32>, x: i32, val: i32)
    ensures
        Solution::count_occ(s.push(x), val) == Solution::count_occ(s, val) + (if x == val { 1int } else { 0int }),
{
    let sp = s.push(x);
    assert(sp.drop_last() =~= s);
    assert(sp.last() == x);
}

proof fn lemma_count_occ_concat(a: Seq<i32>, b: Seq<i32>, val: i32)
    ensures
        Solution::count_occ(a + b, val) == Solution::count_occ(a, val) + Solution::count_occ(b, val),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_count_occ_concat(a, b.drop_last(), val);
    }
}

proof fn lemma_count_occ_nonneg(s: Seq<i32>, val: i32)
    ensures
        Solution::count_occ(s, val) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_occ_nonneg(s.drop_last(), val);
    }
}

proof fn lemma_count_occ_pos_iff_exists(s: Seq<i32>, val: i32)
    ensures
        Solution::count_occ(s, val) > 0 <==> exists |i: int| 0 <= i < s.len() && #[trigger] s[i] == val,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_occ_nonneg(s.drop_last(), val);
        lemma_count_occ_pos_iff_exists(s.drop_last(), val);
        if s.last() == val {
            assert(0 <= s.len() - 1 < s.len() && s[s.len() - 1] == val);
        }
        if exists |i: int| 0 <= i < s.len() && s[i] == val {
            let i = choose |i: int| 0 <= i < s.len() && #[trigger] s[i] == val;
            if i < s.len() - 1 {
                assert(s.drop_last()[i] == val);
            }
        }
    }
}

proof fn lemma_count_pred_concat(a: Seq<i32>, b: Seq<i32>, p: spec_fn(i32) -> bool)
    ensures
        count_pred(a + b, p) == count_pred(a, p) + count_pred(b, p),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_count_pred_concat(a, b.drop_last(), p);
    }
}

proof fn lemma_count_pred_remove(s: Seq<i32>, idx: int, p: spec_fn(i32) -> bool)
    requires
        0 <= idx < s.len(),
    ensures
        count_pred(s, p) == count_pred(s.subrange(0, idx) + s.subrange(idx + 1, s.len() as int), p) + (if p(s[idx]) { 1int } else { 0int }),
{
    let left = s.subrange(0, idx);
    let mid = seq![s[idx]];
    let right = s.subrange(idx + 1, s.len() as int);
    assert(s =~= (left + mid) + right);
    lemma_count_pred_concat(left + mid, right, p);
    lemma_count_pred_concat(left, mid, p);
    lemma_count_pred_concat(left, right, p);
    assert(mid.drop_last() =~= Seq::<i32>::empty());
    assert(mid.last() == s[idx]);
    assert(count_pred(Seq::<i32>::empty(), p) == 0);
    assert(count_pred(mid, p) == if p(s[idx]) { 1int } else { 0int });
}

proof fn lemma_count_occ_remove(s: Seq<i32>, idx: int, val: i32)
    requires
        0 <= idx < s.len(),
    ensures
        Solution::count_occ(s, val) == Solution::count_occ(s.subrange(0, idx) + s.subrange(idx + 1, s.len() as int), val) + (if s[idx] == val { 1int } else { 0int }),
{
    let left = s.subrange(0, idx);
    let mid = seq![s[idx]];
    let right = s.subrange(idx + 1, s.len() as int);
    assert(s =~= (left + mid) + right);
    lemma_count_occ_concat(left + mid, right, val);
    lemma_count_occ_concat(left, mid, val);
    lemma_count_occ_concat(left, right, val);
    assert(mid.drop_last() =~= Seq::<i32>::empty());
    assert(mid.last() == s[idx]);
    assert(Solution::count_occ(Seq::<i32>::empty(), val) == 0);
    assert(Solution::count_occ(mid, val) == if s[idx] == val { 1int } else { 0int });
}

proof fn lemma_perm_count_pred(a: Seq<i32>, b: Seq<i32>, p: spec_fn(i32) -> bool)
    requires
        Solution::is_permutation(a, b),
    ensures
        count_pred(a, p) == count_pred(b, p),
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() > 0 {
            let x = b.last();
            lemma_count_occ_nonneg(b.drop_last(), x);
            assert(Solution::count_occ(b, x) >= 1);
            assert(Solution::count_occ(a, x) == 0);
            assert(false);
        }
    } else {
        let x = a.last();
        lemma_count_occ_nonneg(a.drop_last(), x);
        assert(Solution::count_occ(a, x) >= 1);
        assert(Solution::count_occ(b, x) >= 1);
        lemma_count_occ_pos_iff_exists(b, x);
        let idx = choose |i: int| 0 <= i < b.len() && #[trigger] b[i] == x;
        let b2 = b.subrange(0, idx) + b.subrange(idx + 1, b.len() as int);
        assert(Solution::is_permutation(a.drop_last(), b2)) by {
            assert forall |v: i32| Solution::count_occ(a.drop_last(), v) == Solution::count_occ(b2, v) by {
                lemma_count_occ_remove(b, idx, v);
                assert(Solution::count_occ(a, v) == Solution::count_occ(b, v));
            }
        }
        lemma_perm_count_pred(a.drop_last(), b2, p);
        lemma_count_pred_remove(b, idx, p);
    }
}

proof fn lemma_seq_max_min_props(s: Seq<i32>)
    requires
        s.len() >= 1,
    ensures
        forall |i: int| 0 <= i < s.len() ==> Solution::seq_min(s) <= #[trigger] s[i] as int <= Solution::seq_max(s),
        exists |i: int| 0 <= i < s.len() && #[trigger] s[i] as int == Solution::seq_max(s),
        exists |i: int| 0 <= i < s.len() && #[trigger] s[i] as int == Solution::seq_min(s),
    decreases s.len(),
{
    if s.len() == 1 {
        assert(0 <= 0 < s.len() && s[0] as int == Solution::seq_max(s));
        assert(0 <= 0 < s.len() && s[0] as int == Solution::seq_min(s));
    } else {
        let d = s.drop_last();
        lemma_seq_max_min_props(d);
        assert forall |i: int| 0 <= i < s.len() implies Solution::seq_min(s) <= #[trigger] s[i] as int <= Solution::seq_max(s) by {
            if i < s.len() - 1 {
                assert(d[i] == s[i]);
            }
        }
        let imax = choose |i: int| 0 <= i < d.len() && #[trigger] d[i] as int == Solution::seq_max(d);
        let imin = choose |i: int| 0 <= i < d.len() && #[trigger] d[i] as int == Solution::seq_min(d);
        if s.last() as int >= Solution::seq_max(d) {
            assert(0 <= s.len() - 1 < s.len() && s[s.len() - 1] as int == Solution::seq_max(s));
        } else {
            assert(0 <= imax < s.len() && s[imax] as int == Solution::seq_max(s));
        }
        if (s.last() as int) <= Solution::seq_min(d) {
            assert(0 <= s.len() - 1 < s.len() && s[s.len() - 1] as int == Solution::seq_min(s));
        } else {
            assert(0 <= imin < s.len() && s[imin] as int == Solution::seq_min(s));
        }
    }
}

proof fn lemma_count_pred_bounds(s: Seq<i32>, p: spec_fn(i32) -> bool)
    ensures
        0 <= count_pred(s, p) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_pred_bounds(s.drop_last(), p);
    }
}

proof fn lemma_count_pred_all_false(s: Seq<i32>, p: spec_fn(i32) -> bool)
    requires
        forall |i: int| 0 <= i < s.len() ==> !p(#[trigger] s[i]),
    ensures
        count_pred(s, p) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        assert(!p(s[s.len() - 1]));
        lemma_count_pred_all_false(s.drop_last(), p);
    }
}

proof fn lemma_count_pred_all_true(s: Seq<i32>, p: spec_fn(i32) -> bool)
    requires
        forall |i: int| 0 <= i < s.len() ==> p(#[trigger] s[i]),
    ensures
        count_pred(s, p) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(p(s[s.len() - 1]));
        lemma_count_pred_all_true(s.drop_last(), p);
    }
}

proof fn lemma_num_changes_clamped(a: Seq<i32>, m: Seq<i32>, lo: i32, hi: i32)
    requires
        a.len() == m.len(),
        lo <= hi,
        forall |i: int| 0 <= i < a.len() ==>
            m[i] == (if a[i] < lo { lo } else if a[i] > hi { hi } else { a[i] }),
    ensures
        Solution::num_changes(a, m) == count_pred(a, |x: i32| x < lo || x > hi),
    decreases a.len(),
{
    if a.len() > 0 {
        assert(m[a.len() - 1] == (if a[a.len() - 1] < lo { lo } else if a[a.len() - 1] > hi { hi } else { a[a.len() - 1] }));
        lemma_num_changes_clamped(a.drop_last(), m.drop_last(), lo, hi);
    }
}

proof fn lemma_num_changes_ge_outside(a: Seq<i32>, m: Seq<i32>, mn: int, mx: int)
    requires
        a.len() == m.len(),
        mn <= mx,
        forall |i: int| 0 <= i < m.len() ==> mn <= #[trigger] m[i] as int <= mx,
    ensures
        count_pred(a, |x: i32| (x as int) < mn) + count_pred(a, |x: i32| (x as int) > mx) <= Solution::num_changes(a, m),
    decreases a.len(),
{
    if a.len() > 0 {
        assert(mn <= m[a.len() - 1] as int <= mx);
        lemma_num_changes_ge_outside(a.drop_last(), m.drop_last(), mn, mx);
    }
}

proof fn lemma_sorted_count_outside(s: Seq<i32>, k: int)
    requires
        Solution::is_sorted(s),
        s.len() > 4,
        0 <= k <= 3,
    ensures
        count_pred(s, |x: i32| x < s[k] || x > s[s.len() - 4 + k]) <= 3,
{
    let n = s.len() as int;
    let lo = s[k];
    let hi = s[n - 4 + k];
    let p = |x: i32| x < lo || x > hi;
    let p1 = s.subrange(0, k);
    let p2 = s.subrange(k, n - 3 + k);
    let p3 = s.subrange(n - 3 + k, n);
    assert(s =~= (p1 + p2) + p3);
    lemma_count_pred_concat(p1 + p2, p3, p);
    lemma_count_pred_concat(p1, p2, p);
    lemma_count_pred_bounds(p1, p);
    lemma_count_pred_bounds(p3, p);
    assert forall |i: int| 0 <= i < p2.len() implies !p(#[trigger] p2[i]) by {
        assert(p2[i] == s[k + i]);
        assert(s[k] <= s[k + i] <= s[n - 4 + k]);
    }
    lemma_count_pred_all_false(p2, p);
}

proof fn lemma_sorted_lt_bound(s: Seq<i32>, mn: int, c: int)
    requires
        Solution::is_sorted(s),
        0 <= c < s.len(),
        count_pred(s, |x: i32| (x as int) < mn) == c,
    ensures
        mn <= s[c] as int,
{
    let p = |x: i32| (x as int) < mn;
    if (s[c] as int) < mn {
        let p1 = s.subrange(0, c + 1);
        let p2 = s.subrange(c + 1, s.len() as int);
        assert(s =~= p1 + p2);
        lemma_count_pred_concat(p1, p2, p);
        lemma_count_pred_bounds(p2, p);
        assert forall |i: int| 0 <= i < p1.len() implies p(#[trigger] p1[i]) by {
            assert(p1[i] == s[i]);
            assert(s[i] <= s[c]);
        }
        lemma_count_pred_all_true(p1, p);
        assert(false);
    }
}

proof fn lemma_sorted_gt_bound(s: Seq<i32>, mx: int, c: int)
    requires
        Solution::is_sorted(s),
        0 <= c < s.len(),
        count_pred(s, |x: i32| (x as int) > mx) == c,
    ensures
        s[s.len() - 1 - c] as int <= mx,
{
    let p = |x: i32| (x as int) > mx;
    let start = s.len() - 1 - c;
    if (s[start] as int) > mx {
        let p1 = s.subrange(0, start);
        let p2 = s.subrange(start, s.len() as int);
        assert(s =~= p1 + p2);
        lemma_count_pred_concat(p1, p2, p);
        lemma_count_pred_bounds(p1, p);
        assert forall |i: int| 0 <= i < p2.len() implies p(#[trigger] p2[i]) by {
            assert(p2[i] == s[start + i]);
            assert(s[start] <= s[start + i]);
        }
        lemma_count_pred_all_true(p2, p);
        assert(false);
    }
}

impl Solution {
    pub open spec fn num_changes(a: Seq<i32>, b: Seq<i32>) -> int
        decreases a.len(),
    {
        if a.len() == 0 || a.len() != b.len() { 0 }
        else {
            (if a.last() != b.last() { 1int } else { 0int })
                + Self::num_changes(a.drop_last(), b.drop_last())
        }
    }

    pub open spec fn seq_max(s: Seq<i32>) -> int
        decreases s.len(),
    {
        if s.len() <= 0 { i32::MIN as int }
        else if s.len() == 1 { s[0] as int }
        else {
            let rest = Self::seq_max(s.drop_last());
            if s.last() as int >= rest { s.last() as int } else { rest }
        }
    }

    pub open spec fn seq_min(s: Seq<i32>) -> int
        decreases s.len(),
    {
        if s.len() <= 0 { i32::MAX as int }
        else if s.len() == 1 { s[0] as int }
        else {
            let rest = Self::seq_min(s.drop_last());
            if (s.last() as int) <= rest { s.last() as int } else { rest }
        }
    }

    pub open spec fn is_sorted(s: Seq<i32>) -> bool {
        forall |i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j]
    }

    pub open spec fn count_occ(s: Seq<i32>, val: i32) -> int
        decreases s.len(),
    {
        if s.len() == 0 { 0 }
        else {
            (if s.last() == val { 1int } else { 0int })
                + Self::count_occ(s.drop_last(), val)
        }
    }

    pub open spec fn is_permutation(a: Seq<i32>, b: Seq<i32>) -> bool {
        forall |v: i32| Self::count_occ(a, v) == Self::count_occ(b, v)
    }

    fn ms_merge(a: &Vec<i32>, b: &Vec<i32>) -> (result: Vec<i32>)
        requires Self::is_sorted(a@), Self::is_sorted(b@)
        ensures
            Self::is_sorted(result@),
            result@.len() == a@.len() + b@.len(),
            Self::is_permutation(result@, a@ + b@),
    {
        let mut result: Vec<i32> = Vec::new();
        let mut i: usize = 0;
        let mut j: usize = 0;
        proof {
            assert(a@.subrange(0, 0) + b@.subrange(0, 0) =~= Seq::<i32>::empty());
        }
        while i < a.len() || j < b.len()
            invariant
                Self::is_sorted(a@),
                Self::is_sorted(b@),
                0 <= i <= a.len(),
                0 <= j <= b.len(),
                result@.len() == i + j,
                Self::is_sorted(result@),
                forall |k: int| 0 <= k < result@.len() && i < a.len() ==> result@[k] <= a@[i as int],
                forall |k: int| 0 <= k < result@.len() && j < b.len() ==> result@[k] <= b@[j as int],
                Self::is_permutation(result@, a@.subrange(0, i as int) + b@.subrange(0, j as int)),
            decreases (a.len() - i) + (b.len() - j),
        {
            if i < a.len() && (j >= b.len() || a[i] <= b[j]) {
                let ghost old_res = result@;
                let ghost old_a = a@.subrange(0, i as int);
                let ghost old_b = b@.subrange(0, j as int);
                let ghost x = a@[i as int];
                result.push(a[i]);
                proof {
                    let new_a = a@.subrange(0, i as int + 1);
                    assert(new_a =~= old_a.push(x));
                    assert forall |v: i32| Self::count_occ(result@, v) == Self::count_occ(new_a + old_b, v) by {
                        lemma_count_occ_push(old_res, x, v);
                        lemma_count_occ_concat(old_a, old_b, v);
                        lemma_count_occ_concat(new_a, old_b, v);
                        lemma_count_occ_push(old_a, x, v);
                    }
                }
                i = i + 1;
            } else {
                let ghost old_res = result@;
                let ghost old_a = a@.subrange(0, i as int);
                let ghost old_b = b@.subrange(0, j as int);
                let ghost x = b@[j as int];
                result.push(b[j]);
                proof {
                    let new_b = b@.subrange(0, j as int + 1);
                    assert(new_b =~= old_b.push(x));
                    assert forall |v: i32| Self::count_occ(result@, v) == Self::count_occ(old_a + new_b, v) by {
                        lemma_count_occ_push(old_res, x, v);
                        lemma_count_occ_concat(old_a, old_b, v);
                        lemma_count_occ_concat(old_a, new_b, v);
                        lemma_count_occ_push(old_b, x, v);
                    }
                }
                j = j + 1;
            }
        }
        proof {
            assert(a@.subrange(0, a.len() as int) =~= a@);
            assert(b@.subrange(0, b.len() as int) =~= b@);
        }
        result
    }

    fn ms_sort(input: &Vec<i32>) -> (result: Vec<i32>)
        ensures
            Self::is_sorted(result@),
            result@.len() == input@.len(),
            Self::is_permutation(result@, input@),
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
                mid <= n,
                n == input.len(),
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
                n == input.len(),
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
            assert(left@ + right@ =~= input@);
            assert forall |v: i32| Self::count_occ(result@, v) == Self::count_occ(input@, v) by {
                lemma_count_occ_concat(sorted_left@, sorted_right@, v);
                lemma_count_occ_concat(left@, right@, v);
            }
        }
        result
    }

    pub fn min_difference(nums: Vec<i32>) -> (res: i32)
        requires
            1 <= nums.len() <= 100_000,
            forall |i: int| 0 <= i < nums.len() ==> -1_000_000_000 <= #[trigger] nums[i] <= 1_000_000_000,
        ensures
            nums.len() <= 4 ==> res == 0,
            nums.len() > 4 ==> (
                exists |m: Seq<i32>|
                    m.len() == nums.len()
                    && Self::num_changes(nums@, m) <= 3
                    && res as int == Self::seq_max(m) - Self::seq_min(m)
                    && forall |m2: Seq<i32>|
                        m2.len() == nums.len()
                        && Self::num_changes(nums@, m2) <= 3
                        ==> Self::seq_max(m2) - Self::seq_min(m2) >= res as int
            ),
    {
        let ghost orig = nums@;
        let n = nums.len();
        if n <= 4 { return 0; }

        let nums = Self::ms_sort(&nums);

        proof {
            assert forall |i: int| 0 <= i < nums@.len() implies -1_000_000_000 <= #[trigger] nums@[i] <= 1_000_000_000 by {
                let v = nums@[i];
                lemma_count_occ_pos_iff_exists(nums@, v);
                assert(Self::count_occ(nums@, v) > 0);
                assert(Self::count_occ(orig, v) > 0);
                lemma_count_occ_pos_iff_exists(orig, v);
                let j = choose |j: int| 0 <= j < orig.len() && #[trigger] orig[j] == v;
                assert(-1_000_000_000 <= orig[j] <= 1_000_000_000);
            }
        }

        let d1 = nums[n - 1] - nums[3];
        let d2 = nums[n - 2] - nums[2];
        let d3 = nums[n - 3] - nums[1];
        let d4 = nums[n - 4] - nums[0];
        let mut result = d1;
        if d2 < result {
            result = d2;
        }
        if d3 < result {
            result = d3;
        }
        if d4 < result {
            result = d4;
        }
        proof {
            let s = nums@;
            let k: int = if result == d1 { 3 } else if result == d2 { 2 } else if result == d3 { 1 } else { 0 };
            let lo = s[k];
            let hi = s[n - 4 + k];
            assert(lo <= hi);
            assert(result as int == hi as int - lo as int);
            let m = Seq::new(orig.len(), |i: int| if orig[i] < lo { lo } else if orig[i] > hi { hi } else { orig[i] });
            lemma_num_changes_clamped(orig, m, lo, hi);
            let p_out = |x: i32| x < lo || x > hi;
            lemma_perm_count_pred(s, orig, p_out);
            lemma_sorted_count_outside(s, k);
            assert(Self::num_changes(orig, m) <= 3);

            lemma_seq_max_min_props(m);
            lemma_count_occ_pos_iff_exists(s, lo);
            assert(s[k] == lo);
            assert(Self::count_occ(orig, lo) > 0);
            lemma_count_occ_pos_iff_exists(orig, lo);
            let ilo = choose |i: int| 0 <= i < orig.len() && #[trigger] orig[i] == lo;
            assert(m[ilo] == lo);
            assert(Self::seq_min(m) == lo as int);

            lemma_count_occ_pos_iff_exists(s, hi);
            assert(s[n - 4 + k] == hi);
            assert(Self::count_occ(orig, hi) > 0);
            lemma_count_occ_pos_iff_exists(orig, hi);
            let ihi = choose |i: int| 0 <= i < orig.len() && #[trigger] orig[i] == hi;
            assert(m[ihi] == hi);
            assert(Self::seq_max(m) == hi as int);
            assert(result as int == Self::seq_max(m) - Self::seq_min(m));

            assert forall |m2: Seq<i32>| m2.len() == orig.len() && Self::num_changes(orig, m2) <= 3
                implies Self::seq_max(m2) - Self::seq_min(m2) >= result as int by {
                lemma_seq_max_min_props(m2);
                let mn = Self::seq_min(m2);
                let mx = Self::seq_max(m2);
                assert(mn <= mx);
                lemma_num_changes_ge_outside(orig, m2, mn, mx);
                let p_lt = |x: i32| (x as int) < mn;
                let p_gt = |x: i32| (x as int) > mx;
                lemma_count_pred_bounds(orig, p_lt);
                lemma_count_pred_bounds(orig, p_gt);
                let c_low = count_pred(orig, p_lt);
                let c_high = count_pred(orig, p_gt);
                assert(0 <= c_low <= 3);
                assert(0 <= c_high <= 3 - c_low);
                lemma_perm_count_pred(s, orig, p_lt);
                lemma_perm_count_pred(s, orig, p_gt);
                lemma_sorted_lt_bound(s, mn, c_low);
                lemma_sorted_gt_bound(s, mx, c_high);
                assert(s[n - 4 + c_low] <= s[n - 1 - c_high]);
                assert(mx - mn >= s[n - 4 + c_low] as int - s[c_low] as int);
            }
        }
        result
    }
}

}
