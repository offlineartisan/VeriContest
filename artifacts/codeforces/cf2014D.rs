use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn diff_prefix_sum(diff: Seq<i32>, s: int) -> int
    decreases s,
{
    if s <= 0 {
        0
    } else {
        diff_prefix_sum(diff, s - 1) + diff[s] as int
    }
}

proof fn lemma_diff_prefix_sum_zero(diff: Seq<i32>, s: int)
    requires
        0 <= s < diff.len(),
        forall|p: int| 0 <= p < diff.len() ==> diff[p] == 0,
    ensures
        diff_prefix_sum(diff, s) == 0,
    decreases s,
{
    if s > 0 {
        lemma_diff_prefix_sum_zero(diff, s - 1);
    }
}

proof fn lemma_diff_update(old_diff: Seq<i32>, new_diff: Seq<i32>, li: int, hi1: int, s: int)
    requires
        1 <= li < hi1 < old_diff.len(),
        new_diff.len() == old_diff.len(),
        0 <= s < old_diff.len(),
        forall|p: int| 0 <= p < old_diff.len() ==>
            new_diff[p] as int == old_diff[p] as int
                + (if p == li { 1int } else { 0int })
                - (if p == hi1 { 1int } else { 0int }),
    ensures
        diff_prefix_sum(new_diff, s) == diff_prefix_sum(old_diff, s)
            + (if li <= s && s < hi1 { 1int } else { 0int }),
    decreases s,
{
    if s > 0 {
        lemma_diff_update(old_diff, new_diff, li, hi1, s - 1);
    }
}

proof fn lemma_overlap_count_prefix_bound(start: int, d: int, left: Seq<i32>, right: Seq<i32>, upto: int)
    requires
        0 <= upto <= left.len(),
        left.len() == right.len(),
    ensures
        0 <= Solution::spec_overlap_count_prefix(start, d, left, right, upto) <= upto,
    decreases upto,
{
    if upto > 0 {
        lemma_overlap_count_prefix_bound(start, d, left, right, upto - 1);
    }
}

impl Solution {
    pub open spec fn spec_overlaps_window(start: int, d: int, l: int, r: int) -> bool {
        start <= r && l <= start + d - 1
    }

    pub open spec fn spec_overlap_count_prefix(start: int, d: int, left: Seq<i32>, right: Seq<i32>, upto: int) -> int
        recommends
            0 <= upto <= left.len(),
            left.len() == right.len(),
        decreases upto,
    {
        if upto <= 0 {
            0
        } else {
            Self::spec_overlap_count_prefix(start, d, left, right, upto - 1)
                + if Self::spec_overlaps_window(start, d, left[upto - 1] as int, right[upto - 1] as int) {
                    1int
                } else {
                    0int
                }
        }
    }

    pub open spec fn spec_overlap_count(start: int, d: int, left: Seq<i32>, right: Seq<i32>) -> int
        recommends
            left.len() == right.len(),
    {
        Self::spec_overlap_count_prefix(start, d, left, right, left.len() as int)
    }

    pub fn overlaps_window(start: i32, d: i32, l: i32, r: i32) -> (res: bool)
        requires
            1 <= d,
        ensures
            res == Self::spec_overlaps_window(start as int, d as int, l as int, r as int),
    {
        (start as i64) <= (r as i64) && (l as i64) <= (start as i64) + (d as i64) - 1
    }

    pub fn overlap_count(start: i32, d: i32, left: &Vec<i32>, right: &Vec<i32>) -> (res: i32)
        requires
            1 <= d,
            left.len() == right.len(),
            left.len() <= i32::MAX,
            forall|j: int| 0 <= j < left.len() as int ==> 1 <= #[trigger] left[j] <= right[j],
        ensures
            res as int == Self::spec_overlap_count(start as int, d as int, left@, right@),
            0 <= res <= left.len() as i32,
    {
        let mut cnt: i32 = 0;
        let mut j: usize = 0;
        while j < left.len()
            invariant
                1 <= d,
                0 <= j <= left.len(),
                left.len() == right.len(),
                left.len() <= i32::MAX,
                0 <= cnt <= j as i32,
                cnt as int == Self::spec_overlap_count_prefix(start as int, d as int, left@, right@, j as int),
                forall|k: int| 0 <= k < left.len() as int ==> 1 <= #[trigger] left[k] <= right[k],
            decreases left.len() - j,
        {
            if Self::overlaps_window(start, d, left[j], right[j]) {
                cnt = cnt + 1;
            }
            j = j + 1;
        }
        cnt
    }

    pub fn best_start_days(n: i32, d: i32, left: Vec<i32>, right: Vec<i32>) -> (res: (i32, i32))
        requires
            1 <= n,
            n <= 100000,
            1 <= d <= n,
            1 <= left.len() <= n as nat,
            left.len() == right.len(),
            forall|j: int| 0 <= j < left.len() as int ==> 1 <= #[trigger] left[j] <= right[j] <= n,
        ensures
            1 <= res.0 <= n - d + 1,
            1 <= res.1 <= n - d + 1,
            forall|s: int|
                1 <= s <= n as int - d as int + 1
                    ==> Self::spec_overlap_count(res.0 as int, d as int, left@, right@)
                        >= #[trigger] Self::spec_overlap_count(s, d as int, left@, right@),
            forall|s: int|
                1 <= s <= n as int - d as int + 1
                    ==> Self::spec_overlap_count(res.1 as int, d as int, left@, right@)
                        <= #[trigger] Self::spec_overlap_count(s, d as int, left@, right@),
            forall|s: int|
                1 <= s <= n as int - d as int + 1
                    && #[trigger] Self::spec_overlap_count(s, d as int, left@, right@)
                        == Self::spec_overlap_count(res.0 as int, d as int, left@, right@)
                    ==> res.0 as int <= s,
            forall|s: int|
                1 <= s <= n as int - d as int + 1
                    && #[trigger] Self::spec_overlap_count(s, d as int, left@, right@)
                        == Self::spec_overlap_count(res.1 as int, d as int, left@, right@)
                    ==> res.1 as int <= s,
    {
        let m = n - d + 1;
        let mm = m as usize;

        let mut diff: Vec<i32> = Vec::with_capacity(mm + 2);
        let mut p: usize = 0;
        while p < mm + 2
            invariant
                1 <= mm <= 100000,
                0 <= p <= mm + 2,
                diff.len() == p,
                forall|k: int| 0 <= k < p as int ==> diff@[k] == 0,
            decreases mm + 2 - p,
        {
            diff.push(0);
            p += 1;
        }

        proof {
            assert forall|s: int| 1 <= s <= m as int
                implies diff_prefix_sum(diff@, s) == Self::spec_overlap_count_prefix(s, d as int, left@, right@, 0)
            by {
                lemma_diff_prefix_sum_zero(diff@, s);
            };
        }

        let mut j: usize = 0;
        while j < left.len()
            invariant
                1 <= n <= 100000,
                1 <= d <= n,
                m == n - d + 1,
                mm == m as usize,
                1 <= left.len() <= n as nat,
                left.len() == right.len(),
                0 <= j <= left.len(),
                diff.len() == mm + 2,
                forall|k: int| 0 <= k < left.len() as int ==> 1 <= #[trigger] left[k] <= right[k] <= n,
                forall|k: int| 0 <= k < diff.len() as int ==> -(j as int) <= #[trigger] diff@[k] as int <= j as int,
                forall|s: int| 1 <= s <= m as int ==>
                    #[trigger] diff_prefix_sum(diff@, s) == Self::spec_overlap_count_prefix(s, d as int, left@, right@, j as int),
            decreases left.len() - j,
        {
            let l = left[j];
            let r = right[j];
            let lo = if l - d + 1 > 1 { l - d + 1 } else { 1 };
            let hi = if r < m { r } else { m };
            let ghost old_diff = diff@;
            if lo <= hi {
                let li = lo as usize;
                let hi1 = (hi + 1) as usize;
                diff[li] = diff[li] + 1;
                diff[hi1] = diff[hi1] - 1;
                proof {
                    assert forall|s: int| 1 <= s <= m as int
                        implies diff_prefix_sum(diff@, s) == Self::spec_overlap_count_prefix(s, d as int, left@, right@, j as int + 1)
                    by {
                        lemma_diff_update(old_diff, diff@, li as int, hi1 as int, s);
                        assert(Self::spec_overlaps_window(s, d as int, l as int, r as int) <==> (li as int <= s && s < hi1 as int));
                    };
                }
            } else {
                proof {
                    assert forall|s: int| 1 <= s <= m as int
                        implies diff_prefix_sum(diff@, s) == Self::spec_overlap_count_prefix(s, d as int, left@, right@, j as int + 1)
                    by {
                        assert(!Self::spec_overlaps_window(s, d as int, l as int, r as int));
                    };
                }
            }
            j += 1;
        }

        let mut best_bro: i32 = 1;
        let mut best_mom: i32 = 1;
        let mut best_bro_count: i32 = i32::MIN;
        let mut best_mom_count: i32 = i32::MAX;

        let mut cur: i32 = 0;
        let mut start: usize = 1;
        while start <= mm
            invariant
                1 <= n <= 100000,
                1 <= d <= n,
                m == n - d + 1,
                mm == m as usize,
                1 <= left.len() <= n as nat,
                left.len() == right.len(),
                diff.len() == mm + 2,
                1 <= start <= mm + 1,
                forall|k: int| 0 <= k < diff.len() as int ==> -(left.len() as int) <= #[trigger] diff@[k] as int <= left.len() as int,
                forall|s: int| 1 <= s <= m as int ==>
                    #[trigger] diff_prefix_sum(diff@, s) == Self::spec_overlap_count(s, d as int, left@, right@),
                cur as int == diff_prefix_sum(diff@, start as int - 1),
                0 <= cur as int <= left.len() as int,
                start == 1 ==> best_bro_count == i32::MIN && best_mom_count == i32::MAX,
                start > 1 ==> 1 <= best_bro < start as i32
                    && best_bro_count as int == Self::spec_overlap_count(best_bro as int, d as int, left@, right@),
                start > 1 ==> 1 <= best_mom < start as i32
                    && best_mom_count as int == Self::spec_overlap_count(best_mom as int, d as int, left@, right@),
                forall|s: int|
                    1 <= s < start as int
                        ==> best_bro_count as int >= #[trigger] Self::spec_overlap_count(s, d as int, left@, right@),
                forall|s: int|
                    1 <= s < start as int
                        ==> best_mom_count as int <= #[trigger] Self::spec_overlap_count(s, d as int, left@, right@),
                forall|s: int|
                    1 <= s < start as int
                        && #[trigger] Self::spec_overlap_count(s, d as int, left@, right@) == best_bro_count as int
                        ==> best_bro as int <= s,
                forall|s: int|
                    1 <= s < start as int
                        && #[trigger] Self::spec_overlap_count(s, d as int, left@, right@) == best_mom_count as int
                        ==> best_mom as int <= s,
            decreases mm + 1 - start,
        {
            proof {
                lemma_overlap_count_prefix_bound(start as int, d as int, left@, right@, left.len() as int);
                assert(diff_prefix_sum(diff@, start as int) == diff_prefix_sum(diff@, start as int - 1) + diff@[start as int] as int);
            }
            cur += diff[start];

            let old_best_bro = best_bro;
            let old_best_mom = best_mom;
            let old_best_bro_count = best_bro_count;
            let old_best_mom_count = best_mom_count;

            if cur > best_bro_count {
                best_bro_count = cur;
                best_bro = start as i32;
            }
            if cur < best_mom_count {
                best_mom_count = cur;
                best_mom = start as i32;
            }

            start += 1;
        }

        (best_bro, best_mom)
    }
}

}
