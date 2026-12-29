use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

proof fn lemma_count_occ_push(s: Seq<i32>, x: i32, v: i32)
    ensures
        Solution::count_occ(s.push(x), v) == Solution::count_occ(s, v) + (if x == v { 1int } else { 0int }),
{
    assert(s.push(x).drop_last() =~= s);
    assert(s.push(x).last() == x);
}

proof fn lemma_count_occ_append(a: Seq<i32>, b: Seq<i32>, v: i32)
    ensures
        Solution::count_occ(a + b, v) == Solution::count_occ(a, v) + Solution::count_occ(b, v),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_count_occ_append(a, b.drop_last(), v);
    }
}

proof fn lemma_count_occ_pos(s: Seq<i32>, idx: int)
    requires
        0 <= idx < s.len(),
    ensures
        Solution::count_occ(s, s[idx]) >= 1,
    decreases s.len(),
{
    if idx < s.len() - 1 {
        assert(s.drop_last()[idx] == s[idx]);
        lemma_count_occ_pos(s.drop_last(), idx);
    } else {
        lemma_count_occ_nonneg(s.drop_last(), s[idx]);
    }
}

proof fn lemma_count_occ_nonneg(s: Seq<i32>, v: i32)
    ensures
        Solution::count_occ(s, v) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_occ_nonneg(s.drop_last(), v);
    }
}

proof fn lemma_count_occ_mem(s: Seq<i32>, v: i32)
    requires
        Solution::count_occ(s, v) > 0,
    ensures
        exists|idx: int| 0 <= idx < s.len() && s[idx] == v,
    decreases s.len(),
{
    if s.last() == v {
        assert(s[s.len() - 1] == v);
    } else {
        lemma_count_occ_mem(s.drop_last(), v);
        let idx = choose|idx: int| 0 <= idx < s.drop_last().len() && s.drop_last()[idx] == v;
        assert(s[idx] == v);
    }
}

impl Solution {
    pub open spec fn sorted(s: Seq<i32>) -> bool {
        forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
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

    pub open spec fn is_perm(a: Seq<i32>, b: Seq<i32>) -> bool {
        a.len() == b.len() && forall|v: i32| Self::count_occ(a, v) == Self::count_occ(b, v)
    }

    pub open spec fn even_index_sum(s: Seq<i32>) -> int
        decreases s.len(),
    {
        if s.len() < 1 {
            0int
        } else if s.len() < 2 {
            s[0] as int
        } else {
            s[0] as int + Self::even_index_sum(s.subrange(2, s.len() as int))
        }
    }

    fn ms_merge(a: &Vec<i32>, b: &Vec<i32>) -> (result: Vec<i32>)
        requires Self::sorted(a@), Self::sorted(b@)
        ensures
            Self::sorted(result@),
            result@.len() == a@.len() + b@.len(),
            Self::is_perm(result@, a@ + b@),
    {
        let mut result: Vec<i32> = Vec::new();
        let mut i: usize = 0;
        let mut j: usize = 0;
        while i < a.len() || j < b.len()
            invariant
                Self::sorted(a@),
                Self::sorted(b@),
                0 <= i <= a.len(),
                0 <= j <= b.len(),
                Self::sorted(result@),
                result@.len() == i + j,
                forall|k: int| 0 <= k < result.len() && i < a.len() ==> result[k] <= a[i as int],
                forall|k: int| 0 <= k < result.len() && j < b.len() ==> result[k] <= b[j as int],
                forall|v: i32| Self::count_occ(result@, v)
                    == Self::count_occ(a@.subrange(0, i as int), v) + Self::count_occ(b@.subrange(0, j as int), v),
            decreases (a.len() - i) + (b.len() - j),
        {
            if i < a.len() && (j >= b.len() || a[i] <= b[j]) {
                let ghost old_res = result@;
                result.push(a[i]);
                proof {
                    assert(a@.subrange(0, (i + 1) as int) =~= a@.subrange(0, i as int).push(a[i as int]));
                    assert forall|v: i32| Self::count_occ(result@, v)
                        == Self::count_occ(a@.subrange(0, (i + 1) as int), v) + Self::count_occ(b@.subrange(0, j as int), v) by {
                        lemma_count_occ_push(old_res, a[i as int], v);
                        lemma_count_occ_push(a@.subrange(0, i as int), a[i as int], v);
                    }
                }
                i = i + 1;
            } else {
                let ghost old_res = result@;
                result.push(b[j]);
                proof {
                    assert(b@.subrange(0, (j + 1) as int) =~= b@.subrange(0, j as int).push(b[j as int]));
                    assert forall|v: i32| Self::count_occ(result@, v)
                        == Self::count_occ(a@.subrange(0, i as int), v) + Self::count_occ(b@.subrange(0, (j + 1) as int), v) by {
                        lemma_count_occ_push(old_res, b[j as int], v);
                        lemma_count_occ_push(b@.subrange(0, j as int), b[j as int], v);
                    }
                }
                j = j + 1;
            }
        }
        proof {
            assert(a@.subrange(0, a.len() as int) =~= a@);
            assert(b@.subrange(0, b.len() as int) =~= b@);
            assert forall|v: i32| Self::count_occ(result@, v) == Self::count_occ(a@ + b@, v) by {
                lemma_count_occ_append(a@, b@, v);
            }
        }
        result
    }

    fn ms_sort(nums: &Vec<i32>) -> (result: Vec<i32>)
        ensures
            Self::sorted(result@),
            Self::is_perm(result@, nums@),
        decreases nums.len(),
    {
        let n = nums.len();
        if n <= 1 {
            let mut result = Vec::new();
            if n == 1 {
                result.push(nums[0]);
            }
            proof {
                assert(result@ =~= nums@);
            }
            return result;
        }
        let mid = n / 2;
        let mut left: Vec<i32> = Vec::new();
        let mut i: usize = 0;
        while i < mid
            invariant
                n == nums.len(),
                mid == n / 2,
                0 <= i <= mid <= n,
                left@ =~= nums@.subrange(0, i as int),
            decreases mid - i,
        {
            left.push(nums[i]);
            i = i + 1;
        }
        let mut right: Vec<i32> = Vec::new();
        let mut j: usize = mid;
        while j < n
            invariant
                n == nums.len(),
                mid == n / 2,
                mid <= j <= n,
                right@ =~= nums@.subrange(mid as int, j as int),
            decreases n - j,
        {
            right.push(nums[j]);
            j = j + 1;
        }
        let sorted_left = Self::ms_sort(&left);
        let sorted_right = Self::ms_sort(&right);
        let result = Self::ms_merge(&sorted_left, &sorted_right);
        proof {
            assert(left@ + right@ =~= nums@);
            assert forall|v: i32| Self::count_occ(result@, v) == Self::count_occ(nums@, v) by {
                lemma_count_occ_append(sorted_left@, sorted_right@, v);
                lemma_count_occ_append(left@, right@, v);
            }
        }
        result
    }

    pub fn max_coins(piles: Vec<i32>) -> (result: i32)
        requires
            3 <= piles.len() <= 100000,
            piles.len() % 3 == 0,
            forall|i: int| 0 <= i < piles.len() ==> 1 <= #[trigger] piles[i] <= 10000,
        ensures
            exists|sorted_piles: Seq<i32>|
                Self::sorted(sorted_piles)
                && sorted_piles.len() == piles.len()
                && Self::is_perm(sorted_piles, piles@)
                && result as int == Self::even_index_sum(
                    sorted_piles.subrange(
                        (sorted_piles.len() / 3) as int,
                        sorted_piles.len() as int,
                    ),
                ),
    {
        let sorted = Self::ms_sort(&piles);
        let n = sorted.len();

        proof {
            assert forall|idx: int| 0 <= idx < n implies 1 <= #[trigger] sorted[idx] <= 10000 by {
                lemma_count_occ_pos(sorted@, idx);
                assert(Self::count_occ(piles@, sorted[idx]) == Self::count_occ(sorted@, sorted[idx]));
                lemma_count_occ_mem(piles@, sorted[idx]);
            }
        }

        let mut sum: i32 = 0;
        let third = n / 3;
        let mut k = third;
        while k < n
            invariant
                n == sorted.len(),
                n == piles.len(),
                3 <= n <= 100000,
                n % 3 == 0,
                third == n / 3,
                third <= k <= n,
                (k - third) % 2 == 0,
                forall|idx: int| 0 <= idx < n ==> 1 <= #[trigger] sorted[idx] <= 10000,
                sum as int + Self::even_index_sum(sorted@.subrange(k as int, n as int))
                    == Self::even_index_sum(sorted@.subrange(third as int, n as int)),
                0 <= sum <= 10000 * ((k - third) / 2),
            decreases n - k,
        {
            proof {
                assert(k + 2 <= n);
                let s = sorted@.subrange(k as int, n as int);
                assert(s.len() >= 2);
                assert(s[0] == sorted[k as int]);
                assert(s.subrange(2, s.len() as int) =~= sorted@.subrange((k + 2) as int, n as int));
            }
            sum = sum + sorted[k];
            k = k + 2;
        }

        proof {
            assert(sorted@.subrange(n as int, n as int).len() == 0);
            assert(Self::sorted(sorted@)
                && sorted@.len() == piles.len()
                && Self::is_perm(sorted@, piles@)
                && sum as int == Self::even_index_sum(
                    sorted@.subrange(
                        (sorted@.len() / 3) as int,
                        sorted@.len() as int,
                    ),
                ));
        }

        sum
    }
}

}
