use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn count(s: Seq<i32>, v: i32) -> int
        decreases s.len()
    {
        if s.len() == 0 {
            0
        } else {
            (if s[0] == v { 1int } else { 0int }) + Self::count(s.subrange(1, s.len() as int), v)
        }
    }

    pub open spec fn index_of(v: i32, s: Seq<i32>) -> int
        decreases s.len()
    {
        if s.len() == 0 {
            -1int
        } else if s[0] == v {
            0int
        } else {
            let r = Self::index_of(v, s.subrange(1, s.len() as int));
            if r == -1 { -1int } else { 1 + r }
        }
    }

    pub open spec fn rank(v: i32, arr2: Seq<i32>) -> int {
        let idx = Self::index_of(v, arr2);
        if idx >= 0 {
            idx
        } else {
            arr2.len() + v as int
        }
    }

    spec fn sum_cnt(cnt: Seq<i32>, n: int) -> int
        decreases n
    {
        if n <= 0 { 0 } else { Self::sum_cnt(cnt, n - 1) + cnt[n - 1] as int }
    }

    proof fn lemma_sum_cnt_zero(cnt: Seq<i32>, n: int)
        requires
            0 <= n <= cnt.len(),
            forall |i: int| 0 <= i < n ==> cnt[i] == 0,
        ensures
            Self::sum_cnt(cnt, n) == 0,
        decreases n,
    {
        if n > 0 {
            Self::lemma_sum_cnt_zero(cnt, n - 1);
        }
    }

    proof fn lemma_sum_cnt_update(cnt: Seq<i32>, n: int, idx: int, val: i32)
        requires
            0 <= idx < n <= cnt.len(),
        ensures
            Self::sum_cnt(cnt.update(idx, val), n) == Self::sum_cnt(cnt, n) - cnt[idx] as int + val as int,
        decreases n,
    {
        if n - 1 == idx {
            assert(forall |i: int| 0 <= i < idx ==> cnt.update(idx, val)[i] == cnt[i]);
            Self::lemma_sum_cnt_eq(cnt.update(idx, val), cnt, idx);
        } else {
            Self::lemma_sum_cnt_update(cnt, n - 1, idx, val);
        }
    }

    proof fn lemma_sum_cnt_eq(a: Seq<i32>, b: Seq<i32>, n: int)
        requires
            0 <= n <= a.len(),
            0 <= n <= b.len(),
            forall |i: int| 0 <= i < n ==> a[i] == b[i],
        ensures
            Self::sum_cnt(a, n) == Self::sum_cnt(b, n),
        decreases n,
    {
        if n > 0 {
            Self::lemma_sum_cnt_eq(a, b, n - 1);
        }
    }

    proof fn lemma_count_push(s: Seq<i32>, x: i32, v: i32)
        ensures
            Self::count(s.push(x), v) == Self::count(s, v) + (if x == v { 1int } else { 0int }),
        decreases s.len(),
    {
        if s.len() == 0 {
            assert(s.push(x).subrange(1, 1) =~= Seq::<i32>::empty());
            assert(Self::count(Seq::<i32>::empty(), v) == 0);
        } else {
            assert(s.push(x).subrange(1, (s.len() + 1) as int) =~= s.subrange(1, s.len() as int).push(x));
            Self::lemma_count_push(s.subrange(1, s.len() as int), x, v);
        }
    }

    proof fn lemma_count_zero_outside(s: Seq<i32>, v: i32)
        requires
            forall |i: int| 0 <= i < s.len() ==> s[i] != v,
        ensures
            Self::count(s, v) == 0,
        decreases s.len(),
    {
        if s.len() > 0 {
            assert(forall |i: int| 0 <= i < s.subrange(1, s.len() as int).len() ==> s.subrange(1, s.len() as int)[i] == s[i + 1]);
            Self::lemma_count_zero_outside(s.subrange(1, s.len() as int), v);
        }
    }

    proof fn lemma_index_of_props(v: i32, s: Seq<i32>)
        ensures
            Self::index_of(v, s) >= -1,
            Self::index_of(v, s) == -1 <==> (forall |i: int| 0 <= i < s.len() ==> s[i] != v),
            Self::index_of(v, s) >= 0 ==> (0 <= Self::index_of(v, s) < s.len() && s[Self::index_of(v, s)] == v),
        decreases s.len(),
    {
        if s.len() > 0 && s[0] != v {
            let sub = s.subrange(1, s.len() as int);
            Self::lemma_index_of_props(v, sub);
            if Self::index_of(v, sub) == -1 {
                assert forall |i: int| 0 <= i < s.len() implies s[i] != v by {
                    if i > 0 {
                        assert(sub[i - 1] == s[i]);
                    }
                }
            } else {
                let r = Self::index_of(v, sub);
                assert(sub[r] == s[r + 1]);
            }
        }
    }

    proof fn lemma_index_of_distinct(s: Seq<i32>, k: int)
        requires
            0 <= k < s.len(),
            forall |i: int, j: int| 0 <= i < j < s.len() ==> s[i] != s[j],
        ensures
            Self::index_of(s[k], s) == k,
        decreases k,
    {
        if k > 0 {
            let sub = s.subrange(1, s.len() as int);
            assert(forall |i: int, j: int| 0 <= i < j < sub.len() ==> sub[i] == s[i + 1] && sub[j] == s[j + 1] && sub[i] != sub[j]);
            assert(sub[k - 1] == s[k]);
            Self::lemma_index_of_distinct(sub, k - 1);
        }
    }

    pub fn relative_sort_array(arr1: Vec<i32>, arr2: Vec<i32>) -> (result: Vec<i32>)
        requires
            1 <= arr1@.len() <= 1000,
            1 <= arr2@.len() <= 1000,
            forall |i: int| 0 <= i < arr1@.len() ==> 0 <= #[trigger] arr1@[i] <= 1000,
            forall |i: int| 0 <= i < arr2@.len() ==> 0 <= #[trigger] arr2@[i] <= 1000,
            forall |i: int, j: int| 0 <= i < j < arr2@.len() ==> arr2@[i] != arr2@[j],
            forall |i: int| 0 <= i < arr2@.len() ==>
                Self::count(arr1@, arr2@[i]) >= 1,
        ensures
            result@.len() == arr1@.len(),
            forall |v: i32| Self::count(result@, v) == Self::count(arr1@, v),
            
            forall |i: int, j: int| 0 <= i < j < result@.len()
                && Self::index_of(result@[i], arr2@) < 0
                && Self::index_of(result@[j], arr2@) >= 0
                ==> false,
            
            forall |i: int, j: int| 0 <= i < j < result@.len()
                && Self::index_of(result@[i], arr2@) >= 0
                && Self::index_of(result@[j], arr2@) >= 0
                ==> Self::index_of(result@[i], arr2@) <= Self::index_of(result@[j], arr2@),
            
            forall |i: int, j: int| 0 <= i < j < result@.len()
                && Self::index_of(result@[i], arr2@) < 0
                && Self::index_of(result@[j], arr2@) < 0
                ==> result@[i] <= result@[j],
    {
        let mut cnt: Vec<i32> = Vec::new();
        let mut i: usize = 0;
        while i < 1001
            invariant
                0 <= i <= 1001,
                cnt@.len() == i,
                forall |p: int| 0 <= p < i ==> cnt@[p] == 0,
            decreases 1001 - i,
        {
            cnt.push(0);
            i = i + 1;
        }
        proof {
            Self::lemma_sum_cnt_zero(cnt@, 1001);
        }

        let mut j: usize = 0;
        while j < arr1.len()
            invariant
                1 <= arr1@.len() <= 1000,
                forall |p: int| 0 <= p < arr1@.len() ==> 0 <= #[trigger] arr1@[p] <= 1000,
                0 <= j <= arr1@.len(),
                cnt@.len() == 1001,
                Self::sum_cnt(cnt@, 1001) == j as int,
                forall |v: int| 0 <= v <= 1000 ==> 0 <= #[trigger] cnt@[v] <= j as int,
                forall |v: int| 0 <= v <= 1000 ==> #[trigger] cnt@[v] as int == Self::count(arr1@.take(j as int), v as i32),
            decreases arr1.len() - j,
        {
            let v = arr1[j] as usize;
            let ghost old_cnt = cnt@;
            cnt.set(v, cnt[v] + 1);
            proof {
                Self::lemma_sum_cnt_update(old_cnt, 1001, v as int, (old_cnt[v as int] + 1) as i32);
                assert(arr1@.take((j + 1) as int) =~= arr1@.take(j as int).push(arr1@[j as int]));
                assert forall |w: int| 0 <= w <= 1000 implies #[trigger] cnt@[w] as int == Self::count(arr1@.take((j + 1) as int), w as i32) by {
                    Self::lemma_count_push(arr1@.take(j as int), arr1@[j as int], w as i32);
                }
            }
            j = j + 1;
        }
        proof {
            assert(arr1@.take(arr1@.len() as int) =~= arr1@);
        }

        let mut result: Vec<i32> = Vec::new();
        let mut k: usize = 0;
        while k < arr2.len()
            invariant
                1 <= arr1@.len() <= 1000,
                1 <= arr2@.len() <= 1000,
                forall |p: int| 0 <= p < arr1@.len() ==> 0 <= #[trigger] arr1@[p] <= 1000,
                forall |p: int| 0 <= p < arr2@.len() ==> 0 <= #[trigger] arr2@[p] <= 1000,
                forall |a: int, b: int| 0 <= a < b < arr2@.len() ==> arr2@[a] != arr2@[b],
                0 <= k <= arr2@.len(),
                cnt@.len() == 1001,
                result@.len() + Self::sum_cnt(cnt@, 1001) == arr1@.len(),
                forall |v: int| 0 <= v <= 1000 ==> 0 <= #[trigger] cnt@[v] <= arr1@.len(),
                forall |v: int| 0 <= v <= 1000 ==> Self::count(result@, v as i32) + #[trigger] cnt@[v] as int == Self::count(arr1@, v as i32),
                forall |v: i32| (v < 0 || v > 1000) ==> Self::count(result@, v) == 0,
                forall |idx: int| 0 <= idx < k ==> cnt@[#[trigger] arr2@[idx] as int] == 0,
                forall |p: int| 0 <= p < result@.len() ==> 0 <= Self::index_of(#[trigger] result@[p], arr2@) < k,
                forall |p: int, q: int| 0 <= p < q < result@.len() ==> Self::index_of(#[trigger] result@[p], arr2@) <= Self::index_of(#[trigger] result@[q], arr2@),
            decreases arr2.len() - k,
        {
            let v = arr2[k];
            proof {
                Self::lemma_index_of_distinct(arr2@, k as int);
            }
            while cnt[v as usize] > 0
                invariant
                    1 <= arr1@.len() <= 1000,
                    1 <= arr2@.len() <= 1000,
                    forall |p: int| 0 <= p < arr1@.len() ==> 0 <= #[trigger] arr1@[p] <= 1000,
                    forall |p: int| 0 <= p < arr2@.len() ==> 0 <= #[trigger] arr2@[p] <= 1000,
                    forall |a: int, b: int| 0 <= a < b < arr2@.len() ==> arr2@[a] != arr2@[b],
                    0 <= k < arr2@.len(),
                    v == arr2@[k as int],
                    Self::index_of(v, arr2@) == k as int,
                    cnt@.len() == 1001,
                    result@.len() + Self::sum_cnt(cnt@, 1001) == arr1@.len(),
                    forall |w: int| 0 <= w <= 1000 ==> 0 <= #[trigger] cnt@[w] <= arr1@.len(),
                    forall |w: int| 0 <= w <= 1000 ==> Self::count(result@, w as i32) + #[trigger] cnt@[w] as int == Self::count(arr1@, w as i32),
                    forall |w: i32| (w < 0 || w > 1000) ==> Self::count(result@, w) == 0,
                    forall |idx: int| 0 <= idx < k ==> cnt@[#[trigger] arr2@[idx] as int] == 0,
                    forall |p: int| 0 <= p < result@.len() ==> 0 <= Self::index_of(#[trigger] result@[p], arr2@) <= k,
                    forall |p: int, q: int| 0 <= p < q < result@.len() ==> Self::index_of(#[trigger] result@[p], arr2@) <= Self::index_of(#[trigger] result@[q], arr2@),
                decreases cnt@[v as int],
            {
                let ghost old_res = result@;
                let ghost old_cnt = cnt@;
                result.push(v);
                cnt.set(v as usize, cnt[v as usize] - 1);
                proof {
                    Self::lemma_sum_cnt_update(old_cnt, 1001, v as int, (old_cnt[v as int] - 1) as i32);
                    assert forall |w: int| 0 <= w <= 1000 implies Self::count(result@, w as i32) + #[trigger] cnt@[w] as int == Self::count(arr1@, w as i32) by {
                        Self::lemma_count_push(old_res, v, w as i32);
                    }
                    assert forall |w: i32| (w < 0 || w > 1000) implies Self::count(result@, w) == 0 by {
                        Self::lemma_count_push(old_res, v, w);
                    }
                }
            }
            k = k + 1;
        }

        let mut m: usize = 0;
        while m < 1001
            invariant
                1 <= arr1@.len() <= 1000,
                1 <= arr2@.len() <= 1000,
                forall |p: int| 0 <= p < arr1@.len() ==> 0 <= #[trigger] arr1@[p] <= 1000,
                forall |p: int| 0 <= p < arr2@.len() ==> 0 <= #[trigger] arr2@[p] <= 1000,
                0 <= m <= 1001,
                cnt@.len() == 1001,
                result@.len() + Self::sum_cnt(cnt@, 1001) == arr1@.len(),
                forall |w: int| 0 <= w <= 1000 ==> 0 <= #[trigger] cnt@[w] <= arr1@.len(),
                forall |w: int| 0 <= w <= 1000 ==> Self::count(result@, w as i32) + #[trigger] cnt@[w] as int == Self::count(arr1@, w as i32),
                forall |w: i32| (w < 0 || w > 1000) ==> Self::count(result@, w) == 0,
                forall |idx: int| 0 <= idx < arr2@.len() ==> cnt@[#[trigger] arr2@[idx] as int] == 0,
                forall |w: int| 0 <= w < m ==> cnt@[w] == 0,
                forall |p: int| 0 <= p < result@.len() && Self::index_of(#[trigger] result@[p], arr2@) < 0 ==> result@[p] < m,
                forall |p: int, q: int| 0 <= p < q < result@.len()
                    && Self::index_of(#[trigger] result@[p], arr2@) < 0
                    && Self::index_of(#[trigger] result@[q], arr2@) >= 0
                    ==> false,
                forall |p: int, q: int| 0 <= p < q < result@.len()
                    && Self::index_of(#[trigger] result@[p], arr2@) >= 0
                    && Self::index_of(#[trigger] result@[q], arr2@) >= 0
                    ==> Self::index_of(result@[p], arr2@) <= Self::index_of(result@[q], arr2@),
                forall |p: int, q: int| 0 <= p < q < result@.len()
                    && Self::index_of(#[trigger] result@[p], arr2@) < 0
                    && Self::index_of(#[trigger] result@[q], arr2@) < 0
                    ==> result@[p] <= result@[q],
            decreases 1001 - m,
        {
            while cnt[m] > 0
                invariant
                    1 <= arr1@.len() <= 1000,
                    1 <= arr2@.len() <= 1000,
                    forall |p: int| 0 <= p < arr1@.len() ==> 0 <= #[trigger] arr1@[p] <= 1000,
                    forall |p: int| 0 <= p < arr2@.len() ==> 0 <= #[trigger] arr2@[p] <= 1000,
                    0 <= m < 1001,
                    cnt@.len() == 1001,
                    result@.len() + Self::sum_cnt(cnt@, 1001) == arr1@.len(),
                    forall |w: int| 0 <= w <= 1000 ==> 0 <= #[trigger] cnt@[w] <= arr1@.len(),
                    forall |w: int| 0 <= w <= 1000 ==> Self::count(result@, w as i32) + #[trigger] cnt@[w] as int == Self::count(arr1@, w as i32),
                    forall |w: i32| (w < 0 || w > 1000) ==> Self::count(result@, w) == 0,
                    forall |idx: int| 0 <= idx < arr2@.len() ==> cnt@[#[trigger] arr2@[idx] as int] == 0,
                    forall |w: int| 0 <= w < m ==> cnt@[w] == 0,
                    forall |p: int| 0 <= p < result@.len() && Self::index_of(#[trigger] result@[p], arr2@) < 0 ==> result@[p] <= m,
                    forall |p: int, q: int| 0 <= p < q < result@.len()
                        && Self::index_of(#[trigger] result@[p], arr2@) < 0
                        && Self::index_of(#[trigger] result@[q], arr2@) >= 0
                        ==> false,
                    forall |p: int, q: int| 0 <= p < q < result@.len()
                        && Self::index_of(#[trigger] result@[p], arr2@) >= 0
                        && Self::index_of(#[trigger] result@[q], arr2@) >= 0
                        ==> Self::index_of(result@[p], arr2@) <= Self::index_of(result@[q], arr2@),
                    forall |p: int, q: int| 0 <= p < q < result@.len()
                        && Self::index_of(#[trigger] result@[p], arr2@) < 0
                        && Self::index_of(#[trigger] result@[q], arr2@) < 0
                        ==> result@[p] <= result@[q],
                decreases cnt@[m as int],
            {
                let ghost old_res = result@;
                let ghost old_cnt = cnt@;
                proof {
                    Self::lemma_index_of_props(m as i32, arr2@);
                    assert(Self::index_of(m as i32, arr2@) == -1);
                }
                result.push(m as i32);
                cnt.set(m, cnt[m] - 1);
                proof {
                    Self::lemma_sum_cnt_update(old_cnt, 1001, m as int, (old_cnt[m as int] - 1) as i32);
                    assert forall |w: int| 0 <= w <= 1000 implies Self::count(result@, w as i32) + #[trigger] cnt@[w] as int == Self::count(arr1@, w as i32) by {
                        Self::lemma_count_push(old_res, m as i32, w as i32);
                    }
                    assert forall |w: i32| (w < 0 || w > 1000) implies Self::count(result@, w) == 0 by {
                        Self::lemma_count_push(old_res, m as i32, w);
                    }
                }
            }
            m = m + 1;
        }

        proof {
            Self::lemma_sum_cnt_zero(cnt@, 1001);
            assert forall |v: i32| Self::count(result@, v) == Self::count(arr1@, v) by {
                if v < 0 || v > 1000 {
                    Self::lemma_count_zero_outside(arr1@, v);
                } else {
                    assert(cnt@[v as int] == 0);
                }
            }
        }
        result
    }
}

}
