use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn is_strictly_sorted(s: Seq<int>) -> bool {
    forall |k: int, l: int| 0 <= k < l < s.len() ==> s[k] < s[l]
}

pub open spec fn all_in_range(s: Seq<int>, hi: int) -> bool {
    forall |k: int| 0 <= k < s.len() ==> 0 <= #[trigger] s[k] < hi
}

pub open spec fn is_common_subseq(a: Seq<i32>, b: Seq<i32>, ia: Seq<int>, ib: Seq<int>) -> bool {
    ia.len() == ib.len()
    && is_strictly_sorted(ia)
    && is_strictly_sorted(ib)
    && all_in_range(ia, a.len() as int)
    && all_in_range(ib, b.len() as int)
    && (forall |k: int| 0 <= k < ia.len() ==> a[#[trigger] ia[k]] == b[#[trigger] ib[k]])
}

pub open spec fn lcs(s1: Seq<i32>, s2: Seq<i32>, i: int, j: int) -> int
    decreases i, j
{
    if i <= 0 || j <= 0 {
        0
    } else if s1[i - 1] == s2[j - 1] {
        lcs(s1, s2, i - 1, j - 1) + 1
    } else {
        let a = lcs(s1, s2, i - 1, j);
        let b = lcs(s1, s2, i, j - 1);
        if a >= b { a } else { b }
    }
}

proof fn lemma_lcs_bounds(s1: Seq<i32>, s2: Seq<i32>, i: int, j: int)
    requires
        0 <= i <= s1.len(),
        0 <= j <= s2.len(),
    ensures
        0 <= lcs(s1, s2, i, j) <= i,
        lcs(s1, s2, i, j) <= j,
    decreases i + j,
{
    if i > 0 && j > 0 {
        if s1[i - 1] == s2[j - 1] {
            lemma_lcs_bounds(s1, s2, i - 1, j - 1);
        } else {
            lemma_lcs_bounds(s1, s2, i - 1, j);
            lemma_lcs_bounds(s1, s2, i, j - 1);
        }
    }
}

proof fn lemma_lcs_achievable(s1: Seq<i32>, s2: Seq<i32>, i: int, j: int)
    requires
        0 <= i <= s1.len(),
        0 <= j <= s2.len(),
    ensures
        exists |ia: Seq<int>, ib: Seq<int>|
            #[trigger] is_common_subseq(s1, s2, ia, ib)
            && all_in_range(ia, i)
            && all_in_range(ib, j)
            && ia.len() == lcs(s1, s2, i, j),
    decreases i + j,
{
    if i == 0 || j == 0 {
        let e = Seq::<int>::empty();
        assert(is_common_subseq(s1, s2, e, e) && all_in_range(e, i) && all_in_range(e, j) && e.len() == 0);
    } else if s1[i - 1] == s2[j - 1] {
        lemma_lcs_achievable(s1, s2, i - 1, j - 1);
        let (ia, ib) = choose |ia: Seq<int>, ib: Seq<int>|
            #[trigger] is_common_subseq(s1, s2, ia, ib)
            && all_in_range(ia, i - 1)
            && all_in_range(ib, j - 1)
            && ia.len() == lcs(s1, s2, i - 1, j - 1);
        let ia2 = ia.push(i - 1);
        let ib2 = ib.push(j - 1);
        assert(is_common_subseq(s1, s2, ia2, ib2) && all_in_range(ia2, i) && all_in_range(ib2, j) && ia2.len() == lcs(s1, s2, i, j));
    } else {
        let a = lcs(s1, s2, i - 1, j);
        let b = lcs(s1, s2, i, j - 1);
        if a >= b {
            lemma_lcs_achievable(s1, s2, i - 1, j);
            let (ia, ib) = choose |ia: Seq<int>, ib: Seq<int>|
                #[trigger] is_common_subseq(s1, s2, ia, ib)
                && all_in_range(ia, i - 1)
                && all_in_range(ib, j)
                && ia.len() == a;
            assert(is_common_subseq(s1, s2, ia, ib) && all_in_range(ia, i) && all_in_range(ib, j) && ia.len() == lcs(s1, s2, i, j));
        } else {
            lemma_lcs_achievable(s1, s2, i, j - 1);
            let (ia, ib) = choose |ia: Seq<int>, ib: Seq<int>|
                #[trigger] is_common_subseq(s1, s2, ia, ib)
                && all_in_range(ia, i)
                && all_in_range(ib, j - 1)
                && ia.len() == b;
            assert(is_common_subseq(s1, s2, ia, ib) && all_in_range(ia, i) && all_in_range(ib, j) && ia.len() == lcs(s1, s2, i, j));
        }
    }
}

proof fn lemma_lcs_upper_bound(s1: Seq<i32>, s2: Seq<i32>, i: int, j: int, ia: Seq<int>, ib: Seq<int>)
    requires
        0 <= i <= s1.len(),
        0 <= j <= s2.len(),
        is_common_subseq(s1, s2, ia, ib),
        all_in_range(ia, i),
        all_in_range(ib, j),
    ensures
        ia.len() <= lcs(s1, s2, i, j),
    decreases i + j,
{
    lemma_lcs_bounds(s1, s2, i, j);
    if ia.len() == 0 {
    } else if i == 0 || j == 0 {
        assert(0 <= ia[0] < i && 0 <= ib[0] < j);
    } else {
        let last = ia.len() - 1;
        if s1[i - 1] == s2[j - 1] {
            let ia2 = ia.drop_last();
            let ib2 = ib.drop_last();
            assert forall |k: int| 0 <= k < ia2.len() implies 0 <= #[trigger] ia2[k] < i - 1 by {
                assert(ia[k] < ia[last]);
            }
            assert forall |k: int| 0 <= k < ib2.len() implies 0 <= #[trigger] ib2[k] < j - 1 by {
                assert(ib[k] < ib[last]);
            }
            assert(is_common_subseq(s1, s2, ia2, ib2));
            lemma_lcs_upper_bound(s1, s2, i - 1, j - 1, ia2, ib2);
        } else {
            if ia[last] < i - 1 {
                assert forall |k: int| 0 <= k < ia.len() implies 0 <= #[trigger] ia[k] < i - 1 by {
                    if k < last {
                        assert(ia[k] < ia[last]);
                    }
                }
                lemma_lcs_upper_bound(s1, s2, i - 1, j, ia, ib);
            } else {
                assert(ia[last] == i - 1);
                assert(s1[ia[last]] == s2[ib[last]]);
                assert(ib[last] < j - 1);
                assert forall |k: int| 0 <= k < ib.len() implies 0 <= #[trigger] ib[k] < j - 1 by {
                    if k < last {
                        assert(ib[k] < ib[last]);
                    }
                }
                lemma_lcs_upper_bound(s1, s2, i, j - 1, ia, ib);
            }
        }
    }
}

impl Solution {
    pub fn max_uncrossed_lines(nums1: Vec<i32>, nums2: Vec<i32>) -> (result: i32)
        requires
            1 <= nums1.len() <= 500,
            1 <= nums2.len() <= 500,
            forall |i: int| 0 <= i < nums1.len() ==> 1 <= #[trigger] nums1[i] <= 2000,
            forall |i: int| 0 <= i < nums2.len() ==> 1 <= #[trigger] nums2[i] <= 2000,
        ensures
            exists |ia: Seq<int>, ib: Seq<int>| #[trigger] is_common_subseq(nums1@, nums2@, ia, ib) && ia.len() == result as int,
            forall |ia: Seq<int>, ib: Seq<int>| #[trigger] is_common_subseq(nums1@, nums2@, ia, ib) ==> ia.len() <= result as int,
    {
        let m = nums1.len();
        let n = nums2.len();
        let mut dp: Vec<i32> = Vec::new();
        let mut k: usize = 0;
        while k <= n
            invariant
                n == nums2.len(),
                1 <= n <= 500,
                0 <= k <= n + 1,
                dp.len() == k,
                forall |t: int| 0 <= t < k ==> dp[t] as int == lcs(nums1@, nums2@, 0, t),
            decreases n + 1 - k,
        {
            dp.push(0);
            k = k + 1;
        }
        let mut i: usize = 1;
        while i <= m
            invariant
                m == nums1.len(),
                n == nums2.len(),
                1 <= m <= 500,
                1 <= n <= 500,
                1 <= i <= m + 1,
                dp.len() == n + 1,
                forall |t: int| 0 <= t <= n ==> dp[t] as int == lcs(nums1@, nums2@, (i - 1) as int, t),
            decreases m + 1 - i,
        {
            let mut prev: i32 = 0;
            let mut j: usize = 1;
            while j <= n
                invariant
                    m == nums1.len(),
                    n == nums2.len(),
                    1 <= m <= 500,
                    1 <= n <= 500,
                    1 <= i <= m,
                    1 <= j <= n + 1,
                    dp.len() == n + 1,
                    prev as int == lcs(nums1@, nums2@, (i - 1) as int, (j - 1) as int),
                    forall |t: int| 0 <= t < j ==> dp[t] as int == lcs(nums1@, nums2@, i as int, t),
                    forall |t: int| j <= t <= n ==> dp[t] as int == lcs(nums1@, nums2@, (i - 1) as int, t),
                decreases n + 1 - j,
            {
                let curr = dp[j];
                proof {
                    lemma_lcs_bounds(nums1@, nums2@, (i - 1) as int, (j - 1) as int);
                }
                if nums1[i - 1] == nums2[j - 1] {
                    dp.set(j, prev + 1);
                } else {
                    let a = curr;
                    let b = dp[j - 1];
                    if a >= b {
                        dp.set(j, a);
                    } else {
                        dp.set(j, b);
                    }
                }
                prev = curr;
                j = j + 1;
            }
            i = i + 1;
        }
        proof {
            lemma_lcs_achievable(nums1@, nums2@, m as int, n as int);
            assert forall |ia: Seq<int>, ib: Seq<int>| #[trigger] is_common_subseq(nums1@, nums2@, ia, ib)
                implies ia.len() <= dp[n as int] as int by {
                lemma_lcs_upper_bound(nums1@, nums2@, m as int, n as int, ia, ib);
            }
        }
        dp[n]
    }
}

}
