use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn sorted_between(a: Seq<i32>, from: int, to: int) -> bool {
        forall |i: int, j: int| from <= i < j < to ==> a[i] <= a[j]
    }

    pub open spec fn is_reorder_of<T>(r: Seq<int>, p: Seq<T>, s: Seq<T>) -> bool {
        &&& r.len() == s.len()
        &&& p.len() == s.len()
        &&& forall|i: int| 0 <= i < r.len() ==> 0 <= #[trigger] r[i] < r.len()
        &&& forall|i: int, j: int| 0 <= i < j < r.len() ==> r[i] != r[j]
        &&& p =~= r.map_values(|i: int| s[i])
    }

    pub open spec fn op_cost_at(v: int, idx: int, mid: int, k: int) -> int {
        if idx < mid {
            if v > k { v - k } else { 0 }
        } else if idx == mid {
            if v >= k { v - k } else { k - v }
        } else {
            if v < k { k - v } else { 0 }
        }
    }

    pub open spec fn cost_prefix(s: Seq<i32>, k: int, mid: int, n: int) -> int
        decreases n,
    {
        if n <= 0 {
            0
        } else if n > s.len() {
            Self::cost_prefix(s, k, mid, s.len() as int)
        } else {
            Self::cost_prefix(s, k, mid, n - 1)
                + Self::op_cost_at(s[n - 1] as int, n - 1, mid, k)
        }
    }

    pub open spec fn cost_all(s: Seq<i32>, k: int) -> int {
        Self::cost_prefix(s, k, (s.len() / 2) as int, s.len() as int)
    }
}

pub open spec fn encode(v: int, i: int) -> int {
    v * 200000 + i
}

pub open spec fn decode_val(e: int) -> int {
    e / 200000
}

pub open spec fn sorted_asc(s: Seq<int>) -> bool {
    forall|a: int, b: int| 0 <= a <= b < s.len() ==> s[a] <= s[b]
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

pub open spec fn merge_sort_seq(s: Seq<int>) -> Seq<int>
    decreases s.len()
{
    if s.len() <= 1 {
        s
    } else {
        let mid = s.len() as int / 2;
        merge_seq(merge_sort_seq(s.subrange(0, mid)), merge_sort_seq(s.subrange(mid, s.len() as int)))
    }
}

pub open spec fn to_int_seq64(s: Seq<i64>) -> Seq<int> {
    s.map_values(|x: i64| x as int)
}

proof fn lemma_merge_props(a: Seq<int>, b: Seq<int>)
    ensures
        merge_seq(a, b).len() == a.len() + b.len(),
        merge_seq(a, b).to_multiset() =~= a.to_multiset().add(b.to_multiset()),
    decreases a.len() + b.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    if a.len() == 0 {
        assert(a.to_multiset() =~= vstd::multiset::Multiset::empty());
    } else if b.len() == 0 {
        assert(b.to_multiset() =~= vstd::multiset::Multiset::empty());
    } else if a[0] <= b[0] {
        lemma_merge_props(a.drop_first(), b);
        assert(a =~= seq![a[0]] + a.drop_first());
        vstd::seq_lib::lemma_multiset_commutative(seq![a[0]], a.drop_first());
        vstd::seq_lib::lemma_multiset_commutative(seq![a[0]], merge_seq(a.drop_first(), b));
    } else {
        lemma_merge_props(a, b.drop_first());
        assert(b =~= seq![b[0]] + b.drop_first());
        vstd::seq_lib::lemma_multiset_commutative(seq![b[0]], b.drop_first());
        vstd::seq_lib::lemma_multiset_commutative(seq![b[0]], merge_seq(a, b.drop_first()));
    }
}

proof fn lemma_merge_sorted(a: Seq<int>, b: Seq<int>)
    requires
        sorted_asc(a),
        sorted_asc(b),
    ensures
        sorted_asc(merge_seq(a, b)),
        forall |k: int| 0 <= k < merge_seq(a, b).len() ==>
            (a.len() > 0 && merge_seq(a, b)[k] >= a[0]) || (b.len() > 0 && merge_seq(a, b)[k] >= b[0]),
    decreases a.len() + b.len(),
{
    if a.len() == 0 || b.len() == 0 {
    } else if a[0] <= b[0] {
        lemma_merge_sorted(a.drop_first(), b);
        let tail = merge_seq(a.drop_first(), b);
        assert forall |k: int| 0 <= k < tail.len() implies a[0] <= tail[k] by {
            if a.drop_first().len() > 0 && tail[k] >= a.drop_first()[0] {
                assert(a[0] <= a[1]);
            }
        };
    } else {
        lemma_merge_sorted(a, b.drop_first());
        let tail = merge_seq(a, b.drop_first());
        assert forall |k: int| 0 <= k < tail.len() implies b[0] <= tail[k] by {
            if b.drop_first().len() > 0 && tail[k] >= b.drop_first()[0] {
                assert(b[0] <= b[1]);
            }
        };
    }
}

proof fn lemma_merge_sort_props(s: Seq<int>)
    ensures
        merge_sort_seq(s).len() == s.len(),
        merge_sort_seq(s).to_multiset() =~= s.to_multiset(),
        sorted_asc(merge_sort_seq(s)),
    decreases s.len(),
{
    if s.len() <= 1 {
    } else {
        let mid = s.len() as int / 2;
        let l = s.subrange(0, mid);
        let r = s.subrange(mid, s.len() as int);
        lemma_merge_sort_props(l);
        lemma_merge_sort_props(r);
        lemma_merge_props(merge_sort_seq(l), merge_sort_seq(r));
        lemma_merge_sorted(merge_sort_seq(l), merge_sort_seq(r));
        assert(s =~= l + r);
        vstd::seq_lib::lemma_multiset_commutative(l, r);
    }
}

proof fn lemma_distinct_multiset_count(s: Seq<int>, v: int)
    requires
        forall |i: int, j: int| 0 <= i < j < s.len() ==> s[i] != s[j],
    ensures
        s.to_multiset().count(v) <= 1,
        (exists |i: int| 0 <= i < s.len() && s[i] == v) <==> s.to_multiset().count(v) == 1,
    decreases s.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    if s.len() == 0 {
        assert(s.to_multiset() =~= vstd::multiset::Multiset::empty());
    } else {
        let pref = s.drop_last();
        lemma_distinct_multiset_count(pref, v);
        assert(s =~= pref.push(s.last()));
        assert(s.to_multiset() =~= pref.to_multiset().insert(s.last()));
        if s.last() == v {
            assert(!(exists |i: int| 0 <= i < pref.len() && pref[i] == v));
            assert(pref.to_multiset().count(v) == 0);
        }
    }
}

proof fn lemma_dup_implies_count_ge_2(s: Seq<int>, i: int, j: int)
    requires
        0 <= i < j < s.len(),
        s[i] == s[j],
    ensures
        s.to_multiset().count(s[i]) >= 2,
    decreases s.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let pref = s.drop_last();
    assert(s =~= pref.push(s.last()));
    assert(s.to_multiset() =~= pref.to_multiset().insert(s.last()));
    if j == s.len() - 1 {
        assert(pref[i] == s[i]);
        pref.to_multiset_ensures();
        assert(pref.to_multiset().count(s[i]) >= 1);
    } else {
        lemma_dup_implies_count_ge_2(pref, i, j);
    }
}

fn merge_exec(a: &Vec<i64>, b: &Vec<i64>) -> (result: Vec<i64>)
    requires
        sorted_asc(to_int_seq64(a@)),
        sorted_asc(to_int_seq64(b@)),
    ensures
        to_int_seq64(result@) == merge_seq(to_int_seq64(a@), to_int_seq64(b@)),
{
    let mut result: Vec<i64> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = 0;
    proof {
        assert(to_int_seq64(a@).subrange(0, a.len() as int) =~= to_int_seq64(a@));
        assert(to_int_seq64(b@).subrange(0, b.len() as int) =~= to_int_seq64(b@));
    }
    while i < a.len() || j < b.len()
        invariant
            0 <= i <= a.len(),
            0 <= j <= b.len(),
            to_int_seq64(result@) + merge_seq(
                to_int_seq64(a@).subrange(i as int, a.len() as int),
                to_int_seq64(b@).subrange(j as int, b.len() as int),
            ) =~= merge_seq(to_int_seq64(a@), to_int_seq64(b@)),
        decreases (a.len() - i) + (b.len() - j),
    {
        let ghost sa = to_int_seq64(a@).subrange(i as int, a.len() as int);
        let ghost sb = to_int_seq64(b@).subrange(j as int, b.len() as int);
        if j >= b.len() || (i < a.len() && a[i] <= b[j]) {
            result.push(a[i]);
            proof {
                assert(sa.drop_first() =~= to_int_seq64(a@).subrange((i + 1) as int, a.len() as int));
                if j >= b.len() {
                    assert(sb.len() == 0);
                    assert(merge_seq(sa, sb) =~= sa);
                    assert(merge_seq(sa.drop_first(), sb) =~= sa.drop_first());
                }
                assert(merge_seq(sa, sb) =~= seq![sa[0]] + merge_seq(sa.drop_first(), sb));
                assert(to_int_seq64(result@) =~= to_int_seq64(result@.drop_last()) + seq![sa[0]]);
            }
            i += 1;
        } else {
            result.push(b[j]);
            proof {
                assert(sb.drop_first() =~= to_int_seq64(b@).subrange((j + 1) as int, b.len() as int));
                if i >= a.len() {
                    assert(sa.len() == 0);
                    assert(merge_seq(sa, sb) =~= sb);
                    assert(merge_seq(sa, sb.drop_first()) =~= sb.drop_first());
                }
                assert(merge_seq(sa, sb) =~= seq![sb[0]] + merge_seq(sa, sb.drop_first()));
                assert(to_int_seq64(result@) =~= to_int_seq64(result@.drop_last()) + seq![sb[0]]);
            }
            j += 1;
        }
    }
    proof {
        assert(to_int_seq64(a@).subrange(a.len() as int, a.len() as int).len() == 0);
        assert(to_int_seq64(b@).subrange(b.len() as int, b.len() as int).len() == 0);
        assert(to_int_seq64(result@) =~= merge_seq(to_int_seq64(a@), to_int_seq64(b@)));
    }
    result
}

fn merge_sort_exec(v: &Vec<i64>) -> (result: Vec<i64>)
    requires v.len() <= 200_000,
    ensures to_int_seq64(result@) == merge_sort_seq(to_int_seq64(v@)),
    decreases v.len()
{
    if v.len() <= 1 {
        let mut result: Vec<i64> = Vec::new();
        let mut k: usize = 0;
        while k < v.len()
            invariant
                0 <= k <= v.len(),
                result@ =~= v@.subrange(0, k as int),
            decreases v.len() - k,
        {
            result.push(v[k]);
            k += 1;
        }
        proof {
            assert(result@ =~= v@);
            assert(to_int_seq64(result@) =~= to_int_seq64(v@));
        }
        result
    } else {
        let mid = v.len() / 2;
        let mut left: Vec<i64> = Vec::new();
        let mut i: usize = 0;
        while i < mid
            invariant
                0 <= i <= mid,
                mid == v.len() / 2,
                left@ =~= v@.subrange(0, i as int),
            decreases mid - i,
        {
            left.push(v[i]);
            i += 1;
        }
        let mut right: Vec<i64> = Vec::new();
        let mut i2: usize = mid;
        while i2 < v.len()
            invariant
                mid <= i2 <= v.len(),
                mid == v.len() / 2,
                right@ =~= v@.subrange(mid as int, i2 as int),
            decreases v.len() - i2,
        {
            right.push(v[i2]);
            i2 += 1;
        }
        let sorted_left = merge_sort_exec(&left);
        let sorted_right = merge_sort_exec(&right);
        proof {
            assert(to_int_seq64(left@) =~= to_int_seq64(v@).subrange(0, mid as int));
            assert(to_int_seq64(right@) =~= to_int_seq64(v@).subrange(mid as int, v.len() as int));
            lemma_merge_sort_props(to_int_seq64(left@));
            lemma_merge_sort_props(to_int_seq64(right@));
        }
        let result = merge_exec(&sorted_left, &sorted_right);
        result
    }
}

fn encode_exec(v: i32, i: usize) -> (result: i64)
    requires 1 <= v <= 1_000_000_000, i < 200000,
    ensures result as int == encode(v as int, i as int),
{
    (v as i64) * 200000 + (i as i64)
}

fn decode_val_exec(e: i64) -> (result: i64)
    requires 0 <= e <= 1_000_000_000i64 * 200000i64 + 199999i64,
    ensures result as int == decode_val(e as int),
{
    e / 200000
}

impl Solution {
    pub fn min_operations_to_make_median_k(nums: Vec<i32>, k: i32) -> (result: i64)
        requires
            1 <= nums.len() <= 200000,
            1 <= k <= 1000000000,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1000000000,
        ensures
            exists|s: Seq<i32>, r: Seq<int>|
                Self::sorted_between(s, 0, s.len() as int)
                && Self::is_reorder_of(r, s, nums@)
                && result as int == Self::cost_all(s, k as int),
    {
        let n = nums.len();

        let mut enc: Vec<i64> = Vec::new();
        let mut ii: usize = 0;
        while ii < n
            invariant
                0 <= ii <= n,
                n == nums.len(),
                1 <= n <= 200000,
                forall |j: int| 0 <= j < nums.len() ==> 1 <= #[trigger] nums[j] <= 1000000000,
                enc.len() == ii,
                forall |j: int| 0 <= j < ii ==> enc[j] as int == encode(nums[j] as int, j),
            decreases n - ii,
        {
            let e = encode_exec(nums[ii], ii);
            enc.push(e);
            ii += 1;
        }

        let sorted = merge_sort_exec(&enc);

        let ghost enc_int = to_int_seq64(enc@);
        let ghost sorted_int = to_int_seq64(sorted@);
        let ghost r_seq: Seq<int> = Seq::new(n as nat, |p: int| sorted_int[p] % 200000);

        proof {
            lemma_merge_sort_props(enc_int);
            assert forall |i: int, j: int| 0 <= i < j < enc_int.len() implies enc_int[i] != enc_int[j] by {
                assert(enc_int[i] == encode(nums[i] as int, i));
                assert(enc_int[j] == encode(nums[j] as int, j));
                assert(enc_int[i] % 200000 == i);
                assert(enc_int[j] % 200000 == j);
            };
            assert forall |p: int| 0 <= p < n implies
                0 <= #[trigger] sorted_int[p] <= 1_000_000_000 * 200000 + 199999
                && 0 <= sorted_int[p] % 200000 < n
                && sorted_int[p] == encode(nums[sorted_int[p] % 200000] as int, sorted_int[p] % 200000)
                && decode_val(sorted_int[p]) == nums[sorted_int[p] % 200000] as int
            by {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                sorted_int.to_multiset_ensures();
                assert(sorted_int.to_multiset().count(sorted_int[p]) >= 1);
                assert(enc_int.to_multiset().count(sorted_int[p]) >= 1);
                lemma_distinct_multiset_count(enc_int, sorted_int[p]);
                let idx = choose |idx: int| 0 <= idx < n && enc_int[idx] == sorted_int[p];
                assert(sorted_int[p] == nums[idx] as int * 200000 + idx);
                assert(sorted_int[p] % 200000 == idx);
                assert(sorted_int[p] / 200000 == nums[idx] as int);
            };
            assert forall |p: int, q: int| 0 <= p < q < n implies r_seq[p] != r_seq[q] by {
                if r_seq[p] == r_seq[q] {
                    assert(sorted_int[p] == sorted_int[q]);
                    lemma_dup_implies_count_ge_2(sorted_int, p, q);
                    lemma_distinct_multiset_count(enc_int, sorted_int[p]);
                    assert(false);
                }
            };
        }

        let mut a: Vec<i32> = Vec::new();
        let mut pp: usize = 0;
        while pp < n
            invariant
                0 <= pp <= n,
                n == nums.len(),
                n == sorted.len(),
                1 <= n <= 200000,
                sorted_int == to_int_seq64(sorted@),
                r_seq == Seq::new(n as nat, |p: int| sorted_int[p] % 200000),
                forall |j: int| 0 <= j < nums.len() ==> 1 <= #[trigger] nums[j] <= 1000000000,
                forall |p: int| 0 <= p < n ==>
                    0 <= #[trigger] sorted_int[p] <= 1_000_000_000 * 200000 + 199999
                    && 0 <= sorted_int[p] % 200000 < n
                    && decode_val(sorted_int[p]) == nums[sorted_int[p] % 200000] as int,
                a.len() == pp,
                forall |p: int| 0 <= p < pp ==> a[p] == nums[r_seq[p]],
            decreases n - pp,
        {
            assert(sorted[pp as int] as int == sorted_int[pp as int]);
            let dv = decode_val_exec(sorted[pp]);
            let v32 = dv as i32;
            a.push(v32);
            pp += 1;
        }

        proof {
            assert(Self::is_reorder_of(r_seq, a@, nums@));
            assert forall |p: int, q: int| 0 <= p < q < n implies a[p] <= a[q] by {
                assert(sorted_int[p] <= sorted_int[q]);
                assert(a[p] as int == sorted_int[p] / 200000);
                assert(a[q] as int == sorted_int[q] / 200000);
            };
            assert(Self::sorted_between(a@, 0, a@.len() as int));
        }

        let mid = n / 2;
        let mut ans: i128 = 0;
        let mut idx: usize = 0;
        while idx < n
            invariant
                0 <= idx <= n,
                n == a.len(),
                1 <= n <= 200000,
                mid == n / 2,
                1 <= k <= 1000000000,
                forall |p: int| 0 <= p < n ==> 1 <= #[trigger] a[p] <= 1000000000,
                0 <= ans <= (idx as int) * 1_000_000_000,
                ans as int == Self::cost_prefix(a@, k as int, mid as int, idx as int),
            decreases n - idx,
        {
            let v = a[idx];
            if idx < mid {
                if v > k {
                    let d = v - k;
                    ans = ans + d as i128;
                }
            } else if idx == mid {
                if v >= k {
                    let d = v - k;
                    ans = ans + d as i128;
                } else {
                    let d = k - v;
                    ans = ans + d as i128;
                }
            } else {
                if v < k {
                    let d = k - v;
                    ans = ans + d as i128;
                }
            }
            idx = idx + 1;
        }

        proof {
            assert(Self::sorted_between(a@, 0, a@.len() as int)
                && Self::is_reorder_of(r_seq, a@, nums@)
                && (ans as i64) as int == Self::cost_all(a@, k as int));
        }
        ans as i64
    }
}

}
