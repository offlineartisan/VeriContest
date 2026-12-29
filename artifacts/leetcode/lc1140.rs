use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

proof fn lemma_suffix_sum_bounds(piles: Seq<i32>, i: int)
    requires
        1 <= piles.len() <= 100,
        forall |j: int| 0 <= j < piles.len() ==> 1 <= #[trigger] piles[j] <= 10000,
        0 <= i <= piles.len(),
    ensures
        0 <= Solution::suffix_sum(piles, i) <= (piles.len() - i) * 10000,
    decreases piles.len() - i,
{
    if i < piles.len() {
        lemma_suffix_sum_bounds(piles, i + 1);
    }
}

proof fn lemma_suffix_sum_mono(piles: Seq<i32>, i: int, j: int)
    requires
        1 <= piles.len() <= 100,
        forall |k: int| 0 <= k < piles.len() ==> 1 <= #[trigger] piles[k] <= 10000,
        0 <= i <= j <= piles.len(),
    ensures
        Solution::suffix_sum(piles, i) >= Solution::suffix_sum(piles, j),
    decreases j - i,
{
    if i < j {
        lemma_suffix_sum_mono(piles, i + 1, j);
    }
}

proof fn lemma_game_bounds(piles: Seq<i32>, i: int, m: int, k: int)
    requires
        1 <= piles.len() <= 100,
        forall |j: int| 0 <= j < piles.len() ==> 1 <= #[trigger] piles[j] <= 10000,
        0 <= i <= piles.len(),
        m >= 1,
        k >= 0,
        1 <= k && k <= 2 * m ==> i + 2 * m < piles.len(),
    ensures
        0 <= Solution::game(piles, i, m, k) <= Solution::suffix_sum(piles, i),
    decreases piles.len() - i, k,
{
    lemma_suffix_sum_bounds(piles, i);
    if k > 2 * m {
        if i >= piles.len() {
        } else if i + 2 * m >= piles.len() {
        } else {
            lemma_game_bounds(piles, i, m, 2 * m);
        }
    } else if k == 0 {
    } else {
        let new_m = if k > m { k } else { m };
        lemma_game_bounds(piles, i + k, new_m, 2 * new_m + 1);
        lemma_suffix_sum_mono(piles, i, i + k);
        if k > 1 {
            lemma_game_bounds(piles, i, m, k - 1);
        }
    }
}

impl Solution {
    pub open spec fn suffix_sum(piles: Seq<i32>, i: int) -> int
        decreases piles.len() - i
    {
        if i >= piles.len() {
            0
        } else {
            piles[i] as int + Self::suffix_sum(piles, i + 1)
        }
    }

    pub open spec fn game(piles: Seq<i32>, i: int, m: int, k: int) -> int
        decreases piles.len() - i, k
        when m >= 1 && k >= 0 && i >= 0
            && (1 <= k && k <= 2 * m ==> i + 2 * m < piles.len())
    {
        if k > 2 * m {
            if i >= piles.len() {
                0
            } else if i + 2 * m >= piles.len() {
                Self::suffix_sum(piles, i)
            } else {
                Self::game(piles, i, m, 2 * m)
            }
        } else if k == 0 {
            0
        } else {
            let new_m = if k > m { k } else { m };
            let score_k = Self::suffix_sum(piles, i)
                - Self::game(piles, i + k, new_m, 2 * new_m + 1);
            if k == 1 {
                score_k
            } else {
                let prev = Self::game(piles, i, m, k - 1);
                if score_k >= prev { score_k } else { prev }
            }
        }
    }

    pub open spec fn optimal(piles: Seq<i32>, i: int, m: int) -> int
    {
        Self::game(piles, i, m, 2 * m + 1)
    }

    pub open spec fn max_score(piles: Seq<i32>, i: int, m: int, k: int) -> int
    {
        Self::game(piles, i, m, k)
    }

    pub fn stone_game_ii(piles: Vec<i32>) -> (result: i32)
        requires
            1 <= piles.len() <= 100,
            forall |i: int| 0 <= i < piles.len() ==> 1 <= #[trigger] piles[i] <= 10000,
        ensures
            result as int == Self::optimal(piles@, 0, 1),
    {
        let n = piles.len();
        let stride = n + 1;
        let mut suffix_sums: Vec<i32> = Vec::new();
        let mut k: usize = 0;
        while k < stride
            invariant
                n == piles.len(),
                1 <= n <= 100,
                stride == n + 1,
                0 <= k <= stride,
                suffix_sums.len() == k,
                forall |j: int| 0 <= j < k ==> suffix_sums[j] == 0i32,
            decreases stride - k,
        {
            suffix_sums.push(0i32);
            k += 1;
        }
        let mut si = n;
        while si > 0
            invariant
                n == piles.len(),
                1 <= n <= 100,
                stride == n + 1,
                forall |j: int| 0 <= j < piles.len() ==> 1 <= #[trigger] piles[j] <= 10000,
                0 <= si <= n,
                suffix_sums.len() == stride,
                forall |j: int| si <= j <= n ==> #[trigger] suffix_sums[j] as int == Self::suffix_sum(piles@, j),
                forall |j: int| si <= j <= n ==> 0 <= #[trigger] suffix_sums[j] <= (n - j) * 10000,
            decreases si,
        {
            si -= 1;
            proof {
                lemma_suffix_sum_bounds(piles@, si as int + 1);
            }
            suffix_sums.set(si, suffix_sums[si + 1] + piles[si]);
        }
        proof {
            assert(4 <= (stride as int) * (stride as int) <= 10201) by (nonlinear_arith)
                requires 2 <= stride <= 101;
        }
        let total = stride * stride;
        let mut dp: Vec<i32> = Vec::new();
        let mut k2: usize = 0;
        while k2 < total
            invariant
                total == stride * stride,
                0 <= k2 <= total,
                dp.len() == k2,
            decreases total - k2,
        {
            dp.push(0i32);
            k2 += 1;
        }
        let mut i: usize = n;
        while i > 0
            invariant
                n == piles.len(),
                1 <= n <= 100,
                stride == n + 1,
                total == stride * stride,
                4 <= total <= 10201,
                forall |j: int| 0 <= j < piles.len() ==> 1 <= #[trigger] piles[j] <= 10000,
                suffix_sums.len() == stride,
                forall |j: int| 0 <= j <= n ==> #[trigger] suffix_sums[j] as int == Self::suffix_sum(piles@, j),
                forall |j: int| 0 <= j <= n ==> 0 <= #[trigger] suffix_sums[j] <= (n - j) * 10000,
                0 <= i <= n,
                dp.len() == total,
                forall |r: int, cm: int| i <= r < n && 1 <= cm <= n ==>
                    #[trigger] dp[r * (stride as int) + cm] as int == Self::optimal(piles@, r, cm),
            decreases i,
        {
            i -= 1;
            let mut m: usize = 1;
            while m <= n
                invariant
                    n == piles.len(),
                    1 <= n <= 100,
                    stride == n + 1,
                    total == stride * stride,
                    4 <= total <= 10201,
                    forall |j: int| 0 <= j < piles.len() ==> 1 <= #[trigger] piles[j] <= 10000,
                    suffix_sums.len() == stride,
                    forall |j: int| 0 <= j <= n ==> #[trigger] suffix_sums[j] as int == Self::suffix_sum(piles@, j),
                    forall |j: int| 0 <= j <= n ==> 0 <= #[trigger] suffix_sums[j] <= (n - j) * 10000,
                    0 <= i < n,
                    1 <= m <= n + 1,
                    dp.len() == total,
                    forall |r: int, cm: int| i < r < n && 1 <= cm <= n ==>
                        #[trigger] dp[r * (stride as int) + cm] as int == Self::optimal(piles@, r, cm),
                    forall |cm: int| 1 <= cm < m ==>
                        #[trigger] dp[(i as int) * (stride as int) + cm] as int == Self::optimal(piles@, i as int, cm),
                decreases n + 1 - m,
            {
                proof {
                    assert(0 <= (i as int) * (stride as int) + (m as int) < total as int) by (nonlinear_arith)
                        requires 0 <= i < n, 1 <= m <= n, stride == n + 1, total == stride * stride;
                }
                if i + 2 * m >= n {
                    let ghost old_dp = dp@;
                    dp.set(i * stride + m, suffix_sums[i]);
                    proof {
                        assert forall |r: int, cm: int| i < r < n && 1 <= cm <= n implies
                            #[trigger] dp[r * (stride as int) + cm] as int == Self::optimal(piles@, r, cm) by {
                            assert(0 <= r * (stride as int) + cm < total as int && r * (stride as int) + cm > (i as int) * (stride as int) + (m as int)) by (nonlinear_arith)
                                requires 0 <= i < r < n, 1 <= cm <= n, 1 <= m <= n, stride == n + 1, total == stride * stride;
                            assert(dp[r * (stride as int) + cm] == old_dp[r * (stride as int) + cm]);
                        }
                        assert forall |cm: int| 1 <= cm < m + 1 implies
                            #[trigger] dp[(i as int) * (stride as int) + cm] as int == Self::optimal(piles@, i as int, cm) by {
                            if cm < m {
                                assert(0 <= (i as int) * (stride as int) + cm < total as int) by (nonlinear_arith)
                                    requires 0 <= i < n, 1 <= cm < m <= n, stride == n + 1, total == stride * stride;
                                assert(dp[(i as int) * (stride as int) + cm] == old_dp[(i as int) * (stride as int) + cm]);
                            }
                        }
                    }
                } else {
                    proof {
                        assert(0 <= ((i + 1) as int) * (stride as int) + (m as int) < total as int) by (nonlinear_arith)
                            requires 0 <= i, i + 2 * m < n, 1 <= m <= n, stride == n + 1, total == stride * stride;
                        lemma_game_bounds(piles@, i as int + 1, m as int, 2 * (m as int) + 1);
                        lemma_suffix_sum_mono(piles@, i as int, i as int + 1);
                    }
                    let mut best: i32 = suffix_sums[i] - dp[(i + 1) * stride + m];
                    let mut x: usize = 2;
                    while x <= 2 * m
                        invariant
                            n == piles.len(),
                            1 <= n <= 100,
                            stride == n + 1,
                            total == stride * stride,
                            4 <= total <= 10201,
                            forall |j: int| 0 <= j < piles.len() ==> 1 <= #[trigger] piles[j] <= 10000,
                            suffix_sums.len() == stride,
                            forall |j: int| 0 <= j <= n ==> #[trigger] suffix_sums[j] as int == Self::suffix_sum(piles@, j),
                            forall |j: int| 0 <= j <= n ==> 0 <= #[trigger] suffix_sums[j] <= (n - j) * 10000,
                            0 <= i < n,
                            1 <= m <= n,
                            i + 2 * m < n,
                            2 <= x <= 2 * m + 1,
                            dp.len() == total,
                            forall |r: int, cm: int| i < r < n && 1 <= cm <= n ==>
                                #[trigger] dp[r * (stride as int) + cm] as int == Self::optimal(piles@, r, cm),
                            best as int == Self::game(piles@, i as int, m as int, x as int - 1),
                        decreases 2 * m + 1 - x,
                    {
                        let new_m: usize = if x > m { x } else { m };
                        proof {
                            assert(0 <= ((i + x) as int) * (stride as int) + (new_m as int) < total as int) by (nonlinear_arith)
                                requires 0 <= i, i + 2 * m < n, 2 <= x <= 2 * m, 1 <= new_m <= n, stride == n + 1, total == stride * stride;
                            lemma_game_bounds(piles@, i as int + x as int, new_m as int, 2 * (new_m as int) + 1);
                            lemma_suffix_sum_mono(piles@, i as int, i as int + x as int);
                        }
                        let score: i32 = suffix_sums[i] - dp[(i + x) * stride + new_m];
                        if score > best {
                            best = score;
                        }
                        x += 1;
                    }
                    let ghost old_dp = dp@;
                    dp.set(i * stride + m, best);
                    proof {
                        assert forall |r: int, cm: int| i < r < n && 1 <= cm <= n implies
                            #[trigger] dp[r * (stride as int) + cm] as int == Self::optimal(piles@, r, cm) by {
                            assert(0 <= r * (stride as int) + cm < total as int && r * (stride as int) + cm > (i as int) * (stride as int) + (m as int)) by (nonlinear_arith)
                                requires 0 <= i < r < n, 1 <= cm <= n, 1 <= m <= n, stride == n + 1, total == stride * stride;
                            assert(dp[r * (stride as int) + cm] == old_dp[r * (stride as int) + cm]);
                        }
                        assert forall |cm: int| 1 <= cm < m + 1 implies
                            #[trigger] dp[(i as int) * (stride as int) + cm] as int == Self::optimal(piles@, i as int, cm) by {
                            if cm < m {
                                assert(0 <= (i as int) * (stride as int) + cm < total as int) by (nonlinear_arith)
                                    requires 0 <= i < n, 1 <= cm < m <= n, stride == n + 1, total == stride * stride;
                                assert(dp[(i as int) * (stride as int) + cm] == old_dp[(i as int) * (stride as int) + cm]);
                            }
                        }
                    }
                }
                m += 1;
            }
        }
        proof {
            assert(0 * (stride as int) + 1 == 1);
        }
        dp[1]
    }
}

}
