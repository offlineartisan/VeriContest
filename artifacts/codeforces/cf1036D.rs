use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn in_seq(s: Seq<int>, v: int) -> bool {
    exists|j: int| 0 <= j < s.len() && #[trigger] s[j] == v
}

pub open spec fn pair_in_seqs(pa: Seq<int>, pb: Seq<int>, x: int, y: int) -> bool {
    exists|t: int| 0 <= t < pa.len() && #[trigger] pa[t] == x && pb[t] == y
}

proof fn lemma_prefix_sum_strict_mono(nums: Seq<i64>, x: int, y: int)
    requires
        0 <= x < y <= nums.len(),
        forall|k: int| 0 <= k < nums.len() ==> 1 <= #[trigger] nums[k] as int,
    ensures
        Solution::prefix_sum(nums, x) < Solution::prefix_sum(nums, y),
    decreases y - x,
{
    if x + 1 == y {
    } else {
        lemma_prefix_sum_strict_mono(nums, x, y - 1);
    }
}

proof fn lemma_prefix_sum_mono(nums: Seq<i64>, x: int, y: int)
    requires
        0 <= x <= y <= nums.len(),
        forall|k: int| 0 <= k < nums.len() ==> 1 <= #[trigger] nums[k] as int,
    ensures
        Solution::prefix_sum(nums, x) <= Solution::prefix_sum(nums, y),
{
    if x < y {
        lemma_prefix_sum_strict_mono(nums, x, y);
    }
}

proof fn lemma_partition_prefix_equal(
    a: Seq<i64>, na: int, b: Seq<i64>, nb: int,
    k: int, pa: Seq<int>, pb: Seq<int>, t: int,
)
    requires
        Solution::valid_equal_partition(a, na, b, nb, k, pa, pb),
        0 <= t <= k,
    ensures
        Solution::prefix_sum(a, pa[t]) == Solution::prefix_sum(b, pb[t]),
    decreases t,
{
    if t == 0 {
    } else {
        lemma_partition_prefix_equal(a, na, b, nb, k, pa, pb, t - 1);
        let prev = t - 1;
        assert(pa[prev + 1] == pa[t]);
        assert(Solution::block_sum(a, pa[prev], pa[prev + 1]) == Solution::block_sum(b, pb[prev], pb[prev + 1]));
    }
}

proof fn lemma_partition_upper(s: Seq<int>, k: int, n: int, t: int)
    requires
        k >= 1,
        s.len() == k + 1,
        s[k] == n,
        forall|i: int| 0 <= i < k ==> s[i] < #[trigger] s[i + 1],
        0 <= t <= k,
    ensures
        s[t] <= n,
    decreases k - t,
{
    if t < k {
        lemma_partition_upper(s, k, n, t + 1);
        assert(s[t] < s[t + 1]);
    }
}

proof fn lemma_partition_bounds(s: Seq<int>, k: int, n: int, t: int)
    requires
        k >= 1,
        s.len() == k + 1,
        s[0] == 0,
        s[k] == n,
        forall|i: int| 0 <= i < k ==> s[i] < #[trigger] s[i + 1],
        0 <= t <= k,
    ensures
        0 <= s[t] <= n,
    decreases t,
{
    lemma_partition_upper(s, k, n, t);
    if t > 0 {
        lemma_partition_bounds(s, k, n, t - 1);
        let prev = t - 1;
        assert(s[prev] < s[prev + 1]);
    }
}

proof fn lemma_strict_inc_mono(s: Seq<int>, i: int, j: int)
    requires
        0 <= i < j < s.len(),
        forall|t: int| 0 <= t < s.len() - 1 ==> s[t] < #[trigger] s[t + 1],
    ensures
        s[i] < s[j],
    decreases j - i,
{
    if i + 1 == j {
        assert(s[i] < s[i + 1]);
    } else {
        lemma_strict_inc_mono(s, i, j - 1);
        let prev = j - 1;
        assert(s[prev] < s[prev + 1]);
    }
}

proof fn lemma_subseq_len_bound(qa: Seq<int>, pa: Seq<int>, r: int) -> (t: int)
    requires
        qa.len() >= 1,
        pa.len() >= 1,
        0 <= r < qa.len(),
        forall|i: int| 0 <= i < qa.len() - 1 ==> qa[i] < #[trigger] qa[i + 1],
        forall|i: int| 0 <= i < pa.len() - 1 ==> pa[i] < #[trigger] pa[i + 1],
        forall|i: int| 0 <= i < qa.len() ==> in_seq(pa, #[trigger] qa[i]),
    ensures
        0 <= t < pa.len(),
        pa[t] == qa[r],
        t >= r,
    decreases r,
{
    assert(in_seq(pa, qa[r]));
    let t = choose|j: int| 0 <= j < pa.len() && pa[j] == qa[r];
    if r == 0 {
        t
    } else {
        let t_prev = lemma_subseq_len_bound(qa, pa, r - 1);
        let prev = r - 1;
        assert(qa[prev] < qa[prev + 1]);
        if t <= t_prev {
            if t < t_prev {
                lemma_strict_inc_mono(pa, t, t_prev);
            }
            assert(pa[t] <= pa[t_prev]);
        }
        t
    }
}

impl Solution {
    pub open spec fn prefix_sum(nums: Seq<i64>, end: int) -> int
        recommends
            0 <= end <= nums.len(),
        decreases end,
    {
        if end <= 0 {
            0
        } else {
            Self::prefix_sum(nums, end - 1) + nums[end - 1] as int
        }
    }

    pub open spec fn total_sum(nums: Seq<i64>) -> int {
        Self::prefix_sum(nums, nums.len() as int)
    }

    pub open spec fn block_sum(nums: Seq<i64>, lo: int, hi: int) -> int {
        Self::prefix_sum(nums, hi) - Self::prefix_sum(nums, lo)
    }

    pub open spec fn exists_valid_partition(a: Seq<i64>, na: int, b: Seq<i64>, nb: int, k: int) -> bool {
        exists|pa: Seq<int>, pb: Seq<int>| Self::valid_equal_partition(a, na, b, nb, k, pa, pb)
    }

    pub open spec fn valid_equal_partition(
        a: Seq<i64>, na: int, b: Seq<i64>, nb: int,
        k: int, pa: Seq<int>, pb: Seq<int>,
    ) -> bool {
        &&& k >= 1
        &&& pa.len() == k + 1
        &&& pb.len() == k + 1
        &&& pa[0] == 0
        &&& pa[k] == na
        &&& pb[0] == 0
        &&& pb[k] == nb
        &&& forall|i: int| 0 <= i < k ==> pa[i] < #[trigger] pa[i + 1]
        &&& forall|i: int| 0 <= i < k ==> pb[i] < #[trigger] pb[i + 1]
        &&& forall|i: int| 0 <= i < k ==>
                Self::block_sum(a, pa[i], #[trigger] pa[i + 1])
                == Self::block_sum(b, pb[i], pb[i + 1])
    }

    pub fn max_equal_block_count(a: Vec<i64>, b: Vec<i64>) -> (result: i64)
        requires
            1 <= a.len() <= 300_000,
            1 <= b.len() <= 300_000,
            forall|x: int| 0 <= x < a.len() ==> 1 <= #[trigger] a[x] as int && (a[x] as int) <= 1_000_000_000,
            forall|x: int| 0 <= x < b.len() ==> 1 <= #[trigger] b[x] as int && (b[x] as int) <= 1_000_000_000,
            Self::total_sum(a@) <= i64::MAX,
            Self::total_sum(b@) <= i64::MAX,
        ensures
            result >= -1,
            (result == -1) == (Self::total_sum(a@) != Self::total_sum(b@)),
            result >= 0 ==> result >= 1,
            result >= 0 ==> exists|pa: Seq<int>, pb: Seq<int>|
                Self::valid_equal_partition(a@, a.len() as int, b@, b.len() as int, result as int, pa, pb),
            result >= 0 ==> forall|k: int| k > result as int ==>
                !(#[trigger] Self::exists_valid_partition(a@, a.len() as int, b@, b.len() as int, k)),
    {
        let n = a.len();
        let m = b.len();
        let mut ta: i64 = 0;
        let mut tb: i64 = 0;
        let mut u = 0usize;
        proof {
            lemma_prefix_sum_mono(a@, 0, n as int);
            lemma_prefix_sum_mono(b@, 0, m as int);
        }
        while u < n
            invariant
                n == a.len(),
                1 <= n <= 300_000,
                0 <= u <= n,
                forall|x: int| 0 <= x < a.len() ==> 1 <= #[trigger] a[x] as int && (a[x] as int) <= 1_000_000_000,
                Self::total_sum(a@) <= i64::MAX,
                ta as int == Self::prefix_sum(a@, u as int),
                0 <= ta as int <= Self::total_sum(a@),
            decreases n - u,
        {
            proof {
                lemma_prefix_sum_mono(a@, (u + 1) as int, n as int);
            }
            ta = ta + a[u];
            u = u + 1;
        }
        u = 0usize;
        while u < m
            invariant
                m == b.len(),
                1 <= m <= 300_000,
                0 <= u <= m,
                forall|x: int| 0 <= x < b.len() ==> 1 <= #[trigger] b[x] as int && (b[x] as int) <= 1_000_000_000,
                Self::total_sum(b@) <= i64::MAX,
                tb as int == Self::prefix_sum(b@, u as int),
                0 <= tb as int <= Self::total_sum(b@),
            decreases m - u,
        {
            proof {
                lemma_prefix_sum_mono(b@, (u + 1) as int, m as int);
            }
            tb = tb + b[u];
            u = u + 1;
        }
        if ta != tb {
            return -1;
        }
        let mut i = 0usize;
        let mut j = 0usize;
        let mut sa: i64 = 0;
        let mut sb: i64 = 0;
        let mut ans: i64 = 0;
        let ghost mut pa: Seq<int> = seq![0int];
        let ghost mut pb: Seq<int> = seq![0int];
        proof {
            assert(pair_in_seqs(pa, pb, 0, 0)) by {
                assert(pa[0] == 0 && pb[0] == 0);
            }
        }
        while i < n || j < m
            invariant
                n == a.len(),
                m == b.len(),
                1 <= n <= 300_000,
                1 <= m <= 300_000,
                forall|x: int| 0 <= x < a.len() ==> 1 <= #[trigger] a[x] as int && (a[x] as int) <= 1_000_000_000,
                forall|x: int| 0 <= x < b.len() ==> 1 <= #[trigger] b[x] as int && (b[x] as int) <= 1_000_000_000,
                Self::total_sum(a@) <= i64::MAX,
                Self::total_sum(b@) <= i64::MAX,
                Self::total_sum(a@) == Self::total_sum(b@),
                0 <= i <= n,
                0 <= j <= m,
                0 <= ans as int <= pa[ans as int],
                pa.len() == ans as int + 1,
                pb.len() == ans as int + 1,
                pa[0] == 0,
                pb[0] == 0,
                0 <= pa[ans as int] <= i as int,
                0 <= pb[ans as int] <= j as int,
                forall|t: int| 0 <= t < ans as int ==> pa[t] < #[trigger] pa[t + 1],
                forall|t: int| 0 <= t < ans as int ==> pb[t] < #[trigger] pb[t + 1],
                forall|t: int| 0 <= t < ans as int ==>
                    Self::block_sum(a@, pa[t], #[trigger] pa[t + 1])
                    == Self::block_sum(b@, pb[t], pb[t + 1]),
                Self::prefix_sum(a@, pa[ans as int]) == Self::prefix_sum(b@, pb[ans as int]),
                sa as int == Self::prefix_sum(a@, i as int) - Self::prefix_sum(a@, pa[ans as int]),
                sb as int == Self::prefix_sum(b@, j as int) - Self::prefix_sum(b@, pb[ans as int]),
                0 <= sa as int <= Self::prefix_sum(a@, i as int),
                0 <= sb as int <= Self::prefix_sum(b@, j as int),
                Self::prefix_sum(a@, i as int) == Self::prefix_sum(b@, j as int)
                    ==> i as int == pa[ans as int] && j as int == pb[ans as int] && sa == 0 && sb == 0,
                Self::prefix_sum(a@, i as int) > Self::prefix_sum(b@, j as int)
                    ==> i as int > pa[ans as int] && Self::prefix_sum(a@, i as int - 1) <= Self::prefix_sum(b@, j as int),
                Self::prefix_sum(b@, j as int) > Self::prefix_sum(a@, i as int)
                    ==> j as int > pb[ans as int] && Self::prefix_sum(b@, j as int - 1) <= Self::prefix_sum(a@, i as int),
                forall|x: int, y: int|
                    0 <= x <= i as int && 0 <= y <= j as int
                    && #[trigger] Self::prefix_sum(a@, x) == #[trigger] Self::prefix_sum(b@, y)
                    ==> pair_in_seqs(pa, pb, x, y),
            decreases (n - i) + (m - j),
        {
            let ghost old_i = i;
            let ghost old_j = j;
            let ghost old_sa = sa;
            let ghost old_sb = sb;
            let ghost old_pa = pa;
            let ghost old_pb = pb;
            let ghost old_ans = ans;
            if sa <= sb {
                proof {
                    if i == n {
                        lemma_prefix_sum_mono(b@, j as int, m as int);
                        assert(Self::prefix_sum(a@, i as int) == Self::prefix_sum(b@, j as int));
                        if j < m {
                            lemma_prefix_sum_strict_mono(b@, j as int, m as int);
                        }
                        assert(false);
                    }
                    lemma_prefix_sum_mono(a@, (i + 1) as int, n as int);
                    lemma_prefix_sum_mono(a@, 0, pa[ans as int]);
                }
                if i < n {
                    sa = sa + a[i];
                    i = i + 1;
                } else {
                    sb = sb + b[j];
                    j = j + 1;
                }
            } else {
                proof {
                    if j == m {
                        lemma_prefix_sum_mono(a@, i as int, n as int);
                        assert(false);
                    }
                    lemma_prefix_sum_mono(b@, (j + 1) as int, m as int);
                    lemma_prefix_sum_mono(b@, 0, pb[ans as int]);
                }
                if j < m {
                    sb = sb + b[j];
                    j = j + 1;
                } else {
                    sa = sa + a[i];
                    i = i + 1;
                }
            }
            if sa == sb && sa > 0 {
                proof {
                    if pa[ans as int] == i as int {
                        assert(sa == 0);
                    }
                    if pb[ans as int] == j as int {
                        assert(sb == 0);
                    }
                    pa = pa.push(i as int);
                    pb = pb.push(j as int);
                }
                ans = ans + 1;
                sa = 0;
                sb = 0;
            }
            proof {
                assert forall|x: int, y: int|
                    0 <= x <= i as int && 0 <= y <= j as int
                    && #[trigger] Self::prefix_sum(a@, x) == #[trigger] Self::prefix_sum(b@, y)
                    implies pair_in_seqs(pa, pb, x, y) by {
                    if x <= old_i as int && y <= old_j as int {
                        assert(pair_in_seqs(old_pa, old_pb, x, y));
                        let t = choose|t: int| 0 <= t < old_pa.len() && old_pa[t] == x && old_pb[t] == y;
                        assert(pa[t] == x && pb[t] == y);
                    } else if old_sa <= old_sb {
                        assert(x == i as int);
                        if y == j as int {
                            assert(Self::prefix_sum(a@, i as int) == Self::prefix_sum(b@, j as int));
                            assert(pa[ans as int] == x && pb[ans as int] == y);
                        } else {
                            assert(y <= old_j as int - 1);
                            lemma_prefix_sum_mono(b@, y, old_j as int - 1);
                            lemma_prefix_sum_strict_mono(a@, old_i as int, i as int);
                            if Self::prefix_sum(b@, old_j as int) > Self::prefix_sum(a@, old_i as int) {
                                assert(Self::prefix_sum(b@, old_j as int - 1) <= Self::prefix_sum(a@, old_i as int));
                            } else {
                                lemma_prefix_sum_strict_mono(b@, y, old_j as int);
                            }
                            assert(false);
                        }
                    } else {
                        assert(y == j as int);
                        if x == i as int {
                            assert(Self::prefix_sum(a@, i as int) == Self::prefix_sum(b@, j as int));
                            assert(pa[ans as int] == x && pb[ans as int] == y);
                        } else {
                            assert(x <= old_i as int - 1);
                            lemma_prefix_sum_mono(a@, x, old_i as int - 1);
                            lemma_prefix_sum_strict_mono(b@, old_j as int, j as int);
                            assert(Self::prefix_sum(a@, old_i as int - 1) <= Self::prefix_sum(b@, old_j as int));
                            assert(false);
                        }
                    }
                }
            }
        }
        proof {
            assert(i == n && j == m);
            assert(pa[ans as int] == n as int && pb[ans as int] == m as int);
            assert(ans >= 1);
            assert(Self::valid_equal_partition(a@, n as int, b@, m as int, ans as int, pa, pb));
            assert forall|k: int| k > ans as int implies
                !(#[trigger] Self::exists_valid_partition(a@, n as int, b@, m as int, k)) by {
                if Self::exists_valid_partition(a@, n as int, b@, m as int, k) {
                    let (qa, qb) = choose|qa: Seq<int>, qb: Seq<int>|
                        Self::valid_equal_partition(a@, n as int, b@, m as int, k, qa, qb);
                    assert forall|r: int| 0 <= r < qa.len() implies
                        in_seq(pa, #[trigger] qa[r]) by {
                        lemma_partition_bounds(qa, k, n as int, r);
                        lemma_partition_bounds(qb, k, m as int, r);
                        lemma_partition_prefix_equal(a@, n as int, b@, m as int, k, qa, qb, r);
                        assert(pair_in_seqs(pa, pb, qa[r], qb[r]));
                        let t = choose|t: int| 0 <= t < pa.len() && pa[t] == qa[r] && pb[t] == qb[r];
                        assert(pa[t] == qa[r]);
                    }
                    let tk = lemma_subseq_len_bound(qa, pa, k);
                    assert(k <= tk && tk < pa.len());
                }
            }
        }
        ans
    }
}

}
