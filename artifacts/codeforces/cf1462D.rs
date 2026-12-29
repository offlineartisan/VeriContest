use vstd::prelude::*;

fn main() {}

verus! {

pub open spec fn sum_range(a: Seq<i64>, start: int, end: int) -> int
    decreases end - start
{
    if end <= start {
        0
    } else {
        a[end - 1] as int + sum_range(a, start, end - 1)
    }
}

pub open spec fn can_partition_k(a: Seq<i64>, n: usize, k: int) -> bool {
    k >= 1 && k <= n &&
    sum_range(a, 0, n as int) % k == 0 &&
    {
        let target = sum_range(a, 0, n as int) / k;
        exists|splits: Seq<int>|
            splits.len() == k + 1 &&
            splits[0] == 0 && splits[k] == n &&
            (forall|j: int| 0 <= j && j < k ==>
                splits[j] < splits[j + 1] &&
                sum_range(a, splits[j], #[trigger] splits[j + 1]) == target)
    }
}

proof fn lemma_sum_range_split(a: Seq<i64>, s: int, m: int, e: int)
    requires
        0 <= s <= m <= e <= a.len(),
    ensures
        sum_range(a, s, e) == sum_range(a, s, m) + sum_range(a, m, e),
    decreases e - m,
{
    if m < e {
        lemma_sum_range_split(a, s, m, e - 1);
    }
}

proof fn lemma_sum_range_bounds(a: Seq<i64>, s: int, e: int)
    requires
        0 <= s <= e <= a.len(),
        forall|i: int| 0 <= i < a.len() ==> 1 <= a[i] && a[i] <= 100000,
    ensures
        e - s <= sum_range(a, s, e) <= (e - s) * 100000,
    decreases e - s,
{
    if s < e {
        lemma_sum_range_bounds(a, s, e - 1);
    }
}

proof fn lemma_splits_prefix_sum(a: Seq<i64>, n: usize, k: int, target: int, splits: Seq<int>, c: int)
    requires
        k >= 1,
        splits.len() == k + 1,
        splits[0] == 0,
        splits[k] == n as int,
        n == a.len(),
        0 <= c <= k,
        forall|j: int| 0 <= j < k ==> splits[j] < splits[j + 1] && sum_range(a, splits[j], #[trigger] splits[j + 1]) == target,
    ensures
        0 <= splits[c] <= n as int,
        sum_range(a, 0, splits[c]) == c * target,
    decreases c,
{
    if c == 0 {
    } else {
        lemma_splits_prefix_sum(a, n, k, target, splits, c - 1);
        lemma_splits_monotone(splits, c, k);
        assert(splits[c] <= splits[k]);
        assert(splits[(c - 1) + 1] == splits[c]);
        assert(splits[c - 1] < splits[c]);
        assert(sum_range(a, splits[c - 1], splits[c]) == target);
        lemma_sum_range_split(a, 0, splits[c - 1], splits[c]);
        assert((c - 1) * target + target == c * target) by (nonlinear_arith);
    }
}

proof fn lemma_splits_monotone(splits: Seq<int>, a: int, b: int)
    requires
        0 <= a <= b < splits.len(),
        forall|j: int| 0 <= j < splits.len() - 1 ==> splits[j] < #[trigger] splits[j + 1],
    ensures
        splits[a] <= splits[b],
    decreases b - a,
{
    if a < b {
        lemma_splits_monotone(splits, a, b - 1);
        assert(splits[(b - 1) + 1] == splits[b]);
    }
}

pub struct Solution;

impl Solution {
    fn compute_sum(n: usize, a: &Vec<i64>) -> (total: i64)
        requires
            1 <= n && n <= 3000,
            a.len() == n,
            forall|i: int| 0 <= i && i < n ==> 1 <= a@[i] && a@[i] <= 100000,
        ensures
            total as int == sum_range(a@, 0, n as int),
            1 <= total && total <= 300000000,
    {
        let mut total: i64 = 0;
        let mut i: usize = 0;
        while i < n
            invariant
                1 <= n <= 3000,
                a.len() == n,
                forall|k: int| 0 <= k && k < n ==> 1 <= a@[k] && a@[k] <= 100000,
                0 <= i <= n,
                i as int <= total as int <= (i as int) * 100000,
                total as int == sum_range(a@, 0, i as int),
            decreases n - i,
        {
            total += a[i];
            i += 1;
        }
        total
    }

    fn check_partition(n: usize, a: &Vec<i64>, g: usize, total: i64) -> (ok: bool)
        requires
            1 <= g && g <= n && n <= 3000,
            a.len() == n,
            forall|i: int| 0 <= i && i < n ==> 1 <= a@[i] && a@[i] <= 100000,
            total as int == sum_range(a@, 0, n as int),
            1 <= total && total <= 300000000,
            total % (g as i64) == 0,
            total >= g as i64,
        ensures
            ok == can_partition_k(a@, n, g as int),
    {
        let target = total / (g as i64);
        proof {
            assert((total as int) == (g as int) * (target as int)) by (nonlinear_arith)
                requires
                    total >= 1,
                    g >= 1,
                    (total as int) % (g as int) == 0,
                    (target as int) == (total as int) / (g as int);
            assert(1 <= target <= 300000000) by (nonlinear_arith)
                requires
                    1 <= g <= total <= 300000000,
                    (total as int) == (g as int) * (target as int);
        }
        let mut seg_sum: i64 = 0;
        let mut count: usize = 0;
        let mut j: usize = 0;
        let mut ok = true;
        let ghost mut splits: Seq<int> = seq![0int];
        while j < n
            invariant
                1 <= g <= n <= 3000,
                a.len() == n,
                forall|i: int| 0 <= i && i < n ==> 1 <= a@[i] && a@[i] <= 100000,
                total as int == sum_range(a@, 0, n as int),
                1 <= total <= 300000000,
                total % (g as i64) == 0,
                target as int == (total as int) / (g as int),
                (total as int) == (g as int) * (target as int),
                1 <= target <= 300000000,
                0 <= j <= n,
                ok ==> (
                    count <= g &&
                    splits.len() == count + 1 &&
                    splits[0] == 0 &&
                    0 <= splits[count as int] <= j as int &&
                    (forall|c: int| 0 <= c < count ==> splits[c] < splits[c + 1] && sum_range(a@, splits[c], #[trigger] splits[c + 1]) == target as int) &&
                    sum_range(a@, 0, splits[count as int]) == (count as int) * (target as int) &&
                    seg_sum as int == sum_range(a@, splits[count as int], j as int) &&
                    0 <= seg_sum < target &&
                    (seg_sum == 0 <==> splits[count as int] == j as int)
                ),
                !ok ==> !can_partition_k(a@, n, g as int),
            decreases n - j,
        {
            if ok {
                proof {
                    lemma_sum_range_split(a@, 0, splits[count as int], j as int);
                    lemma_sum_range_split(a@, 0, j as int, n as int);
                    lemma_sum_range_bounds(a@, j as int, n as int);
                    assert(sum_range(a@, 0, j as int) < total as int);
                    assert(count < g) by (nonlinear_arith)
                        requires
                            (count as int) * (target as int) + (seg_sum as int) < (g as int) * (target as int),
                            0 <= seg_sum,
                            1 <= target;
                }
                seg_sum += a[j];
            }
            j += 1;
            if ok && seg_sum == target {
                proof {
                    let old_splits = splits;
                    splits = splits.push(j as int);
                    assert(splits[count as int] == old_splits[count as int]);
                    assert(splits[count as int + 1] == j as int);
                    lemma_sum_range_split(a@, 0, old_splits[count as int], j as int);
                    assert(sum_range(a@, 0, j as int) == ((count as int) + 1) * (target as int)) by (nonlinear_arith)
                        requires
                            sum_range(a@, 0, old_splits[count as int]) == (count as int) * (target as int),
                            sum_range(a@, old_splits[count as int], j as int) == target as int,
                            sum_range(a@, 0, j as int) == sum_range(a@, 0, old_splits[count as int]) + sum_range(a@, old_splits[count as int], j as int);
                }
                count += 1;
                seg_sum = 0;
            } else if ok && seg_sum > target {
                proof {
                    let old_j = j - 1;
                    lemma_sum_range_split(a@, 0, splits[count as int], old_j as int);
                    lemma_sum_range_split(a@, 0, splits[count as int], j as int);
                    assert(sum_range(a@, 0, old_j as int) < ((count as int) + 1) * (target as int)) by (nonlinear_arith)
                        requires
                            sum_range(a@, 0, splits[count as int]) == (count as int) * (target as int),
                            sum_range(a@, splits[count as int], old_j as int) < target as int,
                            sum_range(a@, 0, old_j as int) == sum_range(a@, 0, splits[count as int]) + sum_range(a@, splits[count as int], old_j as int);
                    assert(sum_range(a@, 0, j as int) > ((count as int) + 1) * (target as int)) by (nonlinear_arith)
                        requires
                            sum_range(a@, 0, splits[count as int]) == (count as int) * (target as int),
                            sum_range(a@, splits[count as int], j as int) > target as int,
                            sum_range(a@, 0, j as int) == sum_range(a@, 0, splits[count as int]) + sum_range(a@, splits[count as int], j as int);
                    if can_partition_k(a@, n, g as int) {
                        let sp = choose|sp: Seq<int>|
                            sp.len() == g + 1 &&
                            sp[0] == 0 && sp[g as int] == n as int &&
                            (forall|idx: int| 0 <= idx && idx < g ==>
                                sp[idx] < sp[idx + 1] &&
                                sum_range(a@, sp[idx], #[trigger] sp[idx + 1]) == target as int);
                        lemma_splits_prefix_sum(a@, n, g as int, target as int, sp, (count as int) + 1);
                        let p = sp[(count as int) + 1];
                        if p <= old_j as int {
                            lemma_sum_range_split(a@, 0, p, old_j as int);
                            lemma_sum_range_bounds(a@, p, old_j as int);
                            assert(false);
                        } else {
                            lemma_sum_range_split(a@, 0, j as int, p);
                            lemma_sum_range_bounds(a@, j as int, p);
                            assert(false);
                        }
                    }
                }
                ok = false;
            }
        }
        proof {
            if ok {
                lemma_sum_range_split(a@, 0, splits[count as int], n as int);
                assert(count == g && seg_sum == 0) by (nonlinear_arith)
                    requires
                        (count as int) * (target as int) + (seg_sum as int) == (g as int) * (target as int),
                        0 <= seg_sum < target,
                        1 <= target;
                assert(splits.len() == g + 1 && splits[0] == 0 && splits[g as int] == n as int);
            }
        }
        if ok && count == g && seg_sum == 0 {
            true
        } else {
            false
        }
    }

    pub fn min_operations(n: usize, a: Vec<i64>) -> (ans: i64)
        requires
            1 <= n && n <= 3000,
            a.len() == n,
            forall|i: int| 0 <= i && i < n ==> 1 <= a@[i] && a@[i] <= 100000,
        ensures
            ans >= 0 && ans < n,
            can_partition_k(a@, n, (n as int - ans as int)),
            forall|k2: int| (n as int - ans as int) < k2 && k2 <= n as int ==> !can_partition_k(a@, n, k2),
    {
        let total = Solution::compute_sum(n, &a);
        proof {
            lemma_sum_range_bounds(a@, 0, n as int);
            let sp1: Seq<int> = seq![0int, n as int];
            assert(sp1.len() == 2 && sp1[0] == 0 && sp1[1] == n as int && sum_range(a@, sp1[0], sp1[1]) == total as int / 1);
            assert(can_partition_k(a@, n, 1));
        }
        let mut best_k: usize = 1;
        let mut g: usize = n;
        while g >= 1
            invariant
                1 <= n <= 3000,
                a.len() == n,
                forall|i: int| 0 <= i && i < n ==> 1 <= a@[i] && a@[i] <= 100000,
                total as int == sum_range(a@, 0, n as int),
                n as int <= total as int <= 300000000,
                0 <= g <= n,
                best_k == 1,
                can_partition_k(a@, n, 1),
                forall|k2: int| (g as int) < k2 && k2 <= n as int ==> !can_partition_k(a@, n, k2),
            decreases g,
        {
            if total % (g as i64) == 0 && total >= g as i64 {
                let ok = Solution::check_partition(n, &a, g, total);
                if ok {
                    best_k = g;
                    return (n as i64) - (best_k as i64);
                }
            }
            g -= 1;
        }
        (n as i64) - (best_k as i64)
    }
}

}
