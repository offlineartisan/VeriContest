use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn seq_i64_to_int(s: Seq<i64>) -> Seq<int> {
    Seq::new(s.len(), |i: int| s[i] as int)
}

proof fn lemma_insert_desc_at(s: Seq<int>, v: int, p: int)
    requires
        Solution::is_desc(s),
        0 <= p <= s.len(),
        forall|i: int| 0 <= i < p ==> s[i] > v,
        p < s.len() ==> s[p] <= v,
    ensures
        Solution::insert_desc(s, v) =~= s.subrange(0, p).push(v).add(s.subrange(p, s.len() as int)),
        Solution::is_desc(Solution::insert_desc(s, v)),
        Solution::insert_desc(s, v).len() == s.len() + 1,
    decreases p,
{
    if p == 0 {
        if s.len() == 0 {
            assert(Solution::insert_desc(s, v) =~= seq![v]);
            assert(s.subrange(0, 0).push(v).add(s.subrange(0, 0)) =~= seq![v]);
        } else {
            assert(v >= s[0]);
            assert(Solution::insert_desc(s, v) =~= seq![v].add(s));
            assert(s.subrange(0, 0).push(v).add(s.subrange(0, s.len() as int)) =~= seq![v].add(s));
        }
    } else {
        assert(s.len() > 0);
        assert(s[0] > v);
        let s1 = s.subrange(1, s.len() as int);
        assert(Solution::is_desc(s1)) by {
            assert forall|i: int, j: int| 0 <= i <= j < s1.len() implies s1[i] >= s1[j] by {
                assert(s[i + 1] >= s[j + 1]);
            }
        }
        assert forall|i: int| 0 <= i < p - 1 implies s1[i] > v by {
            assert(s[i + 1] > v);
        }
        if p - 1 < s1.len() {
            assert(s1[p - 1] == s[p]);
        }
        lemma_insert_desc_at(s1, v, p - 1);
        let res = Solution::insert_desc(s, v);
        assert(res =~= seq![s[0]].add(Solution::insert_desc(s1, v)));
        assert(res =~= s.subrange(0, p).push(v).add(s.subrange(p, s.len() as int)));
        assert(Solution::is_desc(res)) by {
            let r1 = Solution::insert_desc(s1, v);
            assert forall|i: int, j: int| 0 <= i <= j < res.len() implies res[i] >= res[j] by {
                if i == 0 && j > 0 {
                    if j < p {
                        assert(res[j] == s[j]);
                    } else if j == p {
                        assert(res[j] == v);
                    } else {
                        assert(res[j] == s[j - 1]);
                    }
                } else if i > 0 {
                    assert(res[i] == r1[i - 1]);
                    assert(res[j] == r1[j - 1]);
                }
            }
        }
    }
}

impl Solution {

pub open spec fn is_desc(s: Seq<int>) -> bool {
    forall|i: int, j: int| 0 <= i <= j < s.len() ==> s[i] >= s[j]
}

pub open spec fn to_int_seq(s: Seq<i32>) -> Seq<int>
    decreases s.len()
{
    if s.len() == 0 { Seq::empty() }
    else { Self::to_int_seq(s.drop_last()).push(s.last() as int) }
}

pub open spec fn insert_desc(s: Seq<int>, v: int) -> Seq<int>
    decreases s.len()
{
    if s.len() == 0 { seq![v] }
    else if v >= s[0] { seq![v].add(s) }
    else { seq![s[0]].add(Self::insert_desc(s.subrange(1, s.len() as int), v)) }
}

pub open spec fn ssort(s: Seq<int>) -> Seq<int>
    decreases s.len()
{
    if s.len() == 0 { Seq::empty() }
    else { Self::insert_desc(Self::ssort(s.drop_last()), s.last()) }
}

pub open spec fn merge_ops_n(s: Seq<int>, k: int, n: nat) -> int
    decreases n
{
    if n == 0 { 0 }
    else if s.len() < 2 { 0 }
    else if s[s.len() - 1] >= k { 0 }
    else {
        1 + Self::merge_ops_n(Self::insert_desc(s.subrange(0, s.len() - 2), 2 * s[s.len() - 1] + s[s.len() - 2]), k, (n - 1) as nat)
    }
}

pub open spec fn merge_ops(s: Seq<int>, k: int) -> int {
    Self::merge_ops_n(s, k, s.len())
}

pub fn min_operations(nums: Vec<i32>, k: i32) -> (res: i32)
    requires
        2 <= nums.len() <= 200_000,
        1 <= k <= 1_000_000_000,
        forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1_000_000_000,
    ensures
        res as int == Self::merge_ops(Self::ssort(Self::to_int_seq(nums@)), k as int),
{
    let mut h: Vec<i64> = Vec::new();
    let mut t: usize = 0;
    proof {
        assert(nums@.subrange(0, 0) =~= Seq::empty());
        assert(seq_i64_to_int(h@) =~= Seq::empty());
    }
    while t < nums.len()
        invariant
            2 <= nums.len() <= 200_000,
            1 <= k <= 1_000_000_000,
            forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1_000_000_000,
            0 <= t <= nums.len(),
            h.len() == t,
            Self::is_desc(seq_i64_to_int(h@)),
            seq_i64_to_int(h@) == Self::ssort(Self::to_int_seq(nums@.subrange(0, t as int))),
            forall|i: int| 0 <= i < h.len() ==> 1 <= #[trigger] h[i] <= 1_000_000_000,
        decreases nums.len() - t,
    {
        let v = nums[t];
        let vi = v as i64;
        let mut p: usize = 0;
        while p < h.len() && h[p] > vi
            invariant
                0 <= p <= h.len(),
                forall|i: int| 0 <= i < p ==> h[i] > vi,
            decreases h.len() - p,
        {
            p += 1;
        }
        let ghost old_h = seq_i64_to_int(h@);
        h.insert(p, vi);
        proof {
            lemma_insert_desc_at(old_h, vi as int, p as int);
            assert(seq_i64_to_int(h@) =~= old_h.subrange(0, p as int).push(vi as int).add(old_h.subrange(p as int, old_h.len() as int)));
            let pref_next = nums@.subrange(0, t as int + 1);
            assert(pref_next.drop_last() =~= nums@.subrange(0, t as int));
            assert(pref_next.last() == v);
            let int_next = Self::to_int_seq(pref_next);
            assert(int_next.drop_last() =~= Self::to_int_seq(nums@.subrange(0, t as int)));
            assert(int_next.last() == vi as int);
            assert(Self::ssort(int_next) == Self::insert_desc(Self::ssort(int_next.drop_last()), int_next.last()));
            assert(seq_i64_to_int(h@) =~= Self::ssort(int_next));
        }
        t += 1;
    }
    proof {
        assert(nums@.subrange(0, nums@.len() as int) =~= nums@);
    }
    let mut ops: i32 = 0;
    while h.len() >= 2 && h[h.len() - 1] < k as i64
        invariant
            2 <= nums.len() <= 200_000,
            1 <= k <= 1_000_000_000,
            1 <= h.len(),
            0 <= ops,
            h.len() + ops as usize == nums.len(),
            Self::is_desc(seq_i64_to_int(h@)),
            forall|i: int| 0 <= i < h.len() ==> 1 <= #[trigger] h[i] <= 1_000_000_000 + (ops as int) * 2_000_000_000,
            ops as int + Self::merge_ops_n(seq_i64_to_int(h@), k as int, h.len() as nat)
                == Self::merge_ops(Self::ssort(Self::to_int_seq(nums@)), k as int),
        decreases h.len(),
    {
        let ghost before_s = seq_i64_to_int(h@);
        let nh = h.len();
        let x = h[nh - 1];
        let y = h[nh - 2];
        let merged = 2 * x + y;
        let _ = h.pop();
        let _ = h.pop();
        let ghost after_pop = seq_i64_to_int(h@);
        proof {
            assert(after_pop =~= before_s.subrange(0, before_s.len() - 2));
            assert(Self::is_desc(after_pop)) by {
                assert forall|i: int, j: int| 0 <= i <= j < after_pop.len() implies after_pop[i] >= after_pop[j] by {
                    assert(before_s[i] >= before_s[j]);
                }
            }
        }
        let mut p: usize = 0;
        while p < h.len() && h[p] > merged
            invariant
                0 <= p <= h.len(),
                forall|i: int| 0 <= i < p ==> h[i] > merged,
            decreases h.len() - p,
        {
            p += 1;
        }
        h.insert(p, merged);
        proof {
            lemma_insert_desc_at(after_pop, merged as int, p as int);
            assert(seq_i64_to_int(h@) =~= after_pop.subrange(0, p as int).push(merged as int).add(after_pop.subrange(p as int, after_pop.len() as int)));
            assert(seq_i64_to_int(h@) =~= Self::insert_desc(before_s.subrange(0, before_s.len() - 2), 2 * before_s[before_s.len() - 1] + before_s[before_s.len() - 2]));
            assert(Self::merge_ops_n(before_s, k as int, nh as nat) == 1 + Self::merge_ops_n(seq_i64_to_int(h@), k as int, (nh - 1) as nat));
        }
        ops = ops + 1;
    }
    ops
}

}

}
