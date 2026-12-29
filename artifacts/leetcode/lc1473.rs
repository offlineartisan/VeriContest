use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn valid_coloring(houses: Seq<i32>, colors: Seq<int>, n: int) -> bool {
    houses.len() == colors.len() &&
    forall|i: int| 0 <= i < houses.len() as int ==> (
        1 <= #[trigger] colors[i] <= n &&
        (houses[i] != 0 ==> colors[i] == houses[i] as int)
    )
}

pub open spec fn count_neighborhoods(colors: Seq<int>) -> int
    decreases colors.len(),
{
    if colors.len() <= 0 {
        0
    } else if colors.len() == 1 {
        1
    } else {
        count_neighborhoods(colors.drop_last()) +
        if colors.last() != colors[colors.len() - 2] { 1int } else { 0int }
    }
}

pub open spec fn total_paint_cost(
    houses: Seq<i32>,
    cost: Seq<Vec<i32>>,
    colors: Seq<int>,
    len: int,
) -> int
    decreases len,
{
    if len <= 0 {
        0int
    } else {
        total_paint_cost(houses, cost, colors, len - 1) +
        if houses[len - 1] != 0i32 { 0int } else { cost[len - 1]@[colors[len - 1] - 1] as int }
    }
}

pub open spec fn spec_min(a: int, b: int) -> int {
    if a <= b { a } else { b }
}

pub open spec fn dp_spec(
    houses: Seq<i32>,
    cost: Seq<Vec<i32>>,
    n: int,
    i: int,
    j: int,
    k: int,
) -> int
    decreases i, 0int,
{
    if j < 1 || j > n || k < 1 || k > i + 1 {
        1_000_001int
    } else if i == 0 {
        if k != 1 {
            1_000_001int
        } else if houses[0] as int != 0 && houses[0] as int != j {
            1_000_001int
        } else if houses[0] as int != 0 {
            0int
        } else {
            cost[0]@[j - 1] as int
        }
    } else if houses[i] as int != 0 && houses[i] as int != j {
        1_000_001int
    } else {
        let paint_cost: int = if houses[i] as int != 0 {
            0int
        } else {
            cost[i]@[j - 1] as int
        };
        let same = dp_spec(houses, cost, n, i - 1, j, k);
        let diff = min_excluding(houses, cost, n, i - 1, j, k - 1, 1);
        let best = spec_min(same, diff);
        if best >= 1_000_001int || paint_cost + best >= 1_000_001int {
            1_000_001int
        } else {
            paint_cost + best
        }
    }
}

pub open spec fn min_excluding(
    houses: Seq<i32>,
    cost: Seq<Vec<i32>>,
    n: int,
    i: int,
    exclude: int,
    k: int,
    from_c: int,
) -> int
    decreases i, n - from_c + 1,
{
    if from_c > n {
        1_000_001int
    } else if from_c == exclude {
        min_excluding(houses, cost, n, i, exclude, k, from_c + 1)
    } else {
        spec_min(
            dp_spec(houses, cost, n, i, from_c, k),
            min_excluding(houses, cost, n, i, exclude, k, from_c + 1),
        )
    }
}

pub open spec fn min_final(
    houses: Seq<i32>,
    cost: Seq<Vec<i32>>,
    n: int,
    m: int,
    target: int,
    from_c: int,
) -> int
    decreases n - from_c + 1,
{
    if from_c > n {
        1_000_001int
    } else {
        spec_min(
            dp_spec(houses, cost, n, m - 1, from_c, target),
            min_final(houses, cost, n, m, target, from_c + 1),
        )
    }
}

pub open spec fn answer_spec(
    houses: Seq<i32>,
    cost: Seq<Vec<i32>>,
    n: int,
    m: int,
    target: int,
) -> int {
    let min_val = min_final(houses, cost, n, m, target, 1);
    if min_val >= 1_000_001int {
        -1int
    } else {
        min_val
    }
}

proof fn lemma_dp_spec_bounds(
    houses: Seq<i32>,
    cost: Seq<Vec<i32>>,
    n: int,
    m: int,
    i: int,
    j: int,
    k: int,
)
    requires
        m == houses.len(),
        m == cost.len(),
        1 <= m <= 100,
        1 <= n <= 20,
        0 <= i < m,
        forall|r: int| 0 <= r < m ==> (#[trigger] cost[r])@.len() == n,
        forall|r: int, c: int| 0 <= r < m && 0 <= c < n ==> 1 <= #[trigger] cost[r]@[c] <= 10_000,
    ensures
        0 <= dp_spec(houses, cost, n, i, j, k) <= 1_000_001int,
    decreases i, 0int,
{
    if !(j < 1 || j > n || k < 1 || k > i + 1) && i > 0 && !(houses[i] as int != 0 && houses[i] as int != j) {
        lemma_dp_spec_bounds(houses, cost, n, m, i - 1, j, k);
        lemma_min_excluding_bounds(houses, cost, n, m, i - 1, j, k - 1, 1);
    }
}

proof fn lemma_min_excluding_bounds(
    houses: Seq<i32>,
    cost: Seq<Vec<i32>>,
    n: int,
    m: int,
    i: int,
    exclude: int,
    k: int,
    from_c: int,
)
    requires
        m == houses.len(),
        m == cost.len(),
        1 <= m <= 100,
        1 <= n <= 20,
        0 <= i < m,
        1 <= from_c,
        forall|r: int| 0 <= r < m ==> (#[trigger] cost[r])@.len() == n,
        forall|r: int, c: int| 0 <= r < m && 0 <= c < n ==> 1 <= #[trigger] cost[r]@[c] <= 10_000,
    ensures
        0 <= min_excluding(houses, cost, n, i, exclude, k, from_c) <= 1_000_001int,
    decreases i, n - from_c + 1,
{
    if from_c <= n {
        if from_c == exclude {
            lemma_min_excluding_bounds(houses, cost, n, m, i, exclude, k, from_c + 1);
        } else {
            lemma_dp_spec_bounds(houses, cost, n, m, i, from_c, k);
            lemma_min_excluding_bounds(houses, cost, n, m, i, exclude, k, from_c + 1);
        }
    }
}

proof fn lemma_min_excluding_inf(
    houses: Seq<i32>,
    cost: Seq<Vec<i32>>,
    n: int,
    i: int,
    exclude: int,
    k: int,
    from_c: int,
)
    requires
        k > i + 1 || k < 1,
        1 <= from_c,
    ensures
        min_excluding(houses, cost, n, i, exclude, k, from_c) == 1_000_001int,
    decreases n - from_c + 1,
{
    if from_c <= n {
        lemma_min_excluding_inf(houses, cost, n, i, exclude, k, from_c + 1);
        if from_c != exclude {
            assert(dp_spec(houses, cost, n, i, from_c, k) == 1_000_001int);
        }
    }
}

proof fn lemma_min_final_bounds(
    houses: Seq<i32>,
    cost: Seq<Vec<i32>>,
    n: int,
    m: int,
    target: int,
    from_c: int,
)
    requires
        m == houses.len(),
        m == cost.len(),
        1 <= m <= 100,
        1 <= n <= 20,
        1 <= from_c,
        forall|r: int| 0 <= r < m ==> (#[trigger] cost[r])@.len() == n,
        forall|r: int, c: int| 0 <= r < m && 0 <= c < n ==> 1 <= #[trigger] cost[r]@[c] <= 10_000,
    ensures
        0 <= min_final(houses, cost, n, m, target, from_c) <= 1_000_001int,
    decreases n - from_c + 1,
{
    if from_c <= n {
        lemma_dp_spec_bounds(houses, cost, n, m, m - 1, from_c, target);
        lemma_min_final_bounds(houses, cost, n, m, target, from_c + 1);
    }
}

proof fn lemma_idx_bounds(j: int, k: int, n: int, stride: int)
    requires
        0 <= j <= n,
        0 <= k < stride,
        1 <= n <= 20,
        2 <= stride <= 101,
    ensures
        0 <= j * stride + k < (n + 1) * stride,
        (n + 1) * stride <= 2121,
{
    assert(0 <= j * stride + k < (n + 1) * stride && (n + 1) * stride <= 2121) by(nonlinear_arith)
        requires 0 <= j <= n, 0 <= k < stride, 1 <= n <= 20, 2 <= stride <= 101;
}

proof fn lemma_idx_inj(j1: int, k1: int, j2: int, k2: int, stride: int)
    requires
        0 <= k1 < stride,
        0 <= k2 < stride,
        j1 * stride + k1 == j2 * stride + k2,
    ensures
        j1 == j2 && k1 == k2,
{
    assert(j1 == j2 && k1 == k2) by(nonlinear_arith)
        requires 0 <= k1 < stride, 0 <= k2 < stride, j1 * stride + k1 == j2 * stride + k2;
}

impl Solution {
    pub fn min_cost(
        houses: Vec<i32>,
        cost: Vec<Vec<i32>>,
        m: i32,
        n: i32,
        target: i32,
    ) -> (result: i32)
        requires
            m as int == houses@.len(),
            m as int == cost@.len(),
            1 <= m <= 100,
            1 <= n <= 20,
            1 <= target <= m,
            forall|i: int| 0 <= i < m as int ==> 0 <= #[trigger] houses@[i] <= n,
            forall|i: int|
                0 <= i < m as int ==> (#[trigger] cost@[i])@.len() == n as int,
            forall|i: int, j: int|
                0 <= i < m as int && 0 <= j < n as int ==> 1 <= #[trigger] cost@[i]@[j]
                    <= 10_000,
        ensures
            result as int == answer_spec(houses@, cost@, n as int, m as int, target as int),
    {
        let m_us = m as usize;
        let n_us = n as usize;
        let target_us = target as usize;
        let stride: usize = target_us + 1;
        proof {
            lemma_idx_bounds(0, 0, n as int, stride as int);
        }
        let dp_size: usize = (n_us + 1) * stride;

        let mut prev_dp: Vec<i32> = Vec::new();
        let mut idx: usize = 0;
        while idx < dp_size
            invariant
                0 <= idx <= dp_size,
                prev_dp.len() == idx,
                forall|p: int| 0 <= p < idx ==> prev_dp@[p] == 1_000_001i32,
            decreases dp_size - idx,
        {
            prev_dp.push(1_000_001i32);
            idx += 1;
        }

        proof {
            assert forall|jj: int, kk: int| 1 <= jj <= n_us && 0 <= kk <= target_us implies
                #[trigger] prev_dp@[jj * (stride as int) + kk] == 1_000_001i32 by {
                lemma_idx_bounds(jj, kk, n as int, stride as int);
            };
        }

        let mut j: usize = 1;
        while j <= n_us
            invariant
                m_us == m as usize,
                n_us == n as usize,
                target_us == target as usize,
                stride == target_us + 1,
                dp_size == (n_us + 1) * stride,
                dp_size <= 2121,
                m as int == houses@.len(),
                m as int == cost@.len(),
                1 <= m <= 100,
                1 <= n <= 20,
                1 <= target <= m,
                forall|r: int| 0 <= r < m as int ==> 0 <= #[trigger] houses@[r] <= n,
                forall|r: int| 0 <= r < m as int ==> (#[trigger] cost@[r])@.len() == n as int,
                forall|r: int, c: int| 0 <= r < m as int && 0 <= c < n as int ==> 1 <= #[trigger] cost@[r]@[c] <= 10_000,
                prev_dp.len() == dp_size,
                1 <= j <= n_us + 1,
                forall|jj: int, kk: int| 1 <= jj < j && 0 <= kk <= target_us ==>
                    #[trigger] prev_dp@[jj * (stride as int) + kk] as int == dp_spec(houses@, cost@, n as int, 0, jj, kk),
                forall|jj: int, kk: int| j <= jj <= n_us && 0 <= kk <= target_us ==>
                    #[trigger] prev_dp@[jj * (stride as int) + kk] == 1_000_001i32,
            decreases n_us + 1 - j,
        {
            let ghost prev_vec = prev_dp@;
            proof {
                lemma_idx_bounds(j as int, 1, n as int, stride as int);
            }
            if houses[0] != 0 {
                if houses[0] as usize == j {
                    prev_dp.set(j * stride + 1, 0i32);
                }
            } else {
                prev_dp.set(j * stride + 1, cost[0][j - 1]);
            }
            proof {
                assert forall|jj: int, kk: int| 1 <= jj < j + 1 && 0 <= kk <= target_us implies
                    #[trigger] prev_dp@[jj * (stride as int) + kk] as int == dp_spec(houses@, cost@, n as int, 0, jj, kk) by {
                    lemma_idx_bounds(jj, kk, n as int, stride as int);
                    if jj == j as int && kk == 1 {
                    } else {
                        if jj * (stride as int) + kk == (j as int) * (stride as int) + 1 {
                            lemma_idx_inj(jj, kk, j as int, 1, stride as int);
                        }
                        assert(prev_dp@[jj * (stride as int) + kk] == prev_vec[jj * (stride as int) + kk]);
                    }
                };
                assert forall|jj: int, kk: int| j + 1 <= jj <= n_us && 0 <= kk <= target_us implies
                    #[trigger] prev_dp@[jj * (stride as int) + kk] == 1_000_001i32 by {
                    lemma_idx_bounds(jj, kk, n as int, stride as int);
                    if jj * (stride as int) + kk == (j as int) * (stride as int) + 1 {
                        lemma_idx_inj(jj, kk, j as int, 1, stride as int);
                    }
                    assert(prev_dp@[jj * (stride as int) + kk] == prev_vec[jj * (stride as int) + kk]);
                };
            }
            j += 1;
        }

        let mut i: usize = 1;
        while i < m_us
            invariant
                m_us == m as usize,
                n_us == n as usize,
                target_us == target as usize,
                stride == target_us + 1,
                dp_size == (n_us + 1) * stride,
                dp_size <= 2121,
                m as int == houses@.len(),
                m as int == cost@.len(),
                1 <= m <= 100,
                1 <= n <= 20,
                1 <= target <= m,
                forall|r: int| 0 <= r < m as int ==> 0 <= #[trigger] houses@[r] <= n,
                forall|r: int| 0 <= r < m as int ==> (#[trigger] cost@[r])@.len() == n as int,
                forall|r: int, c: int| 0 <= r < m as int && 0 <= c < n as int ==> 1 <= #[trigger] cost@[r]@[c] <= 10_000,
                1 <= i <= m_us,
                prev_dp.len() == dp_size,
                forall|jj: int, kk: int| 1 <= jj <= n_us && 0 <= kk <= target_us ==>
                    #[trigger] prev_dp@[jj * (stride as int) + kk] as int == dp_spec(houses@, cost@, n as int, (i - 1) as int, jj, kk),
            decreases m_us - i,
        {
            let mut curr_dp: Vec<i32> = Vec::new();
            let mut idx: usize = 0;
            while idx < dp_size
                invariant
                    0 <= idx <= dp_size,
                    curr_dp.len() == idx,
                    forall|p: int| 0 <= p < idx ==> curr_dp@[p] == 1_000_001i32,
                decreases dp_size - idx,
            {
                curr_dp.push(1_000_001i32);
                idx += 1;
            }

            proof {
                assert forall|jj: int, kk: int| 1 <= jj <= n_us && 0 <= kk <= target_us implies
                    #[trigger] curr_dp@[jj * (stride as int) + kk] == 1_000_001i32 by {
                    lemma_idx_bounds(jj, kk, n as int, stride as int);
                };
            }

            let mut j: usize = 1;
            while j <= n_us
                invariant
                    m_us == m as usize,
                    n_us == n as usize,
                    target_us == target as usize,
                    stride == target_us + 1,
                    dp_size == (n_us + 1) * stride,
                    dp_size <= 2121,
                    m as int == houses@.len(),
                    m as int == cost@.len(),
                    1 <= m <= 100,
                    1 <= n <= 20,
                    1 <= target <= m,
                    forall|r: int| 0 <= r < m as int ==> 0 <= #[trigger] houses@[r] <= n,
                    forall|r: int| 0 <= r < m as int ==> (#[trigger] cost@[r])@.len() == n as int,
                    forall|r: int, c: int| 0 <= r < m as int && 0 <= c < n as int ==> 1 <= #[trigger] cost@[r]@[c] <= 10_000,
                    1 <= i < m_us,
                    prev_dp.len() == dp_size,
                    forall|jj: int, kk: int| 1 <= jj <= n_us && 0 <= kk <= target_us ==>
                        #[trigger] prev_dp@[jj * (stride as int) + kk] as int == dp_spec(houses@, cost@, n as int, (i - 1) as int, jj, kk),
                    curr_dp.len() == dp_size,
                    1 <= j <= n_us + 1,
                    forall|jj: int, kk: int| 1 <= jj < j && 0 <= kk <= target_us ==>
                        #[trigger] curr_dp@[jj * (stride as int) + kk] as int == dp_spec(houses@, cost@, n as int, i as int, jj, kk),
                    forall|jj: int, kk: int| j <= jj <= n_us && 0 <= kk <= target_us ==>
                        #[trigger] curr_dp@[jj * (stride as int) + kk] == 1_000_001i32,
                decreases n_us + 1 - j,
            {
                if houses[i] == 0 || houses[i] as usize == j {
                    let paint_cost: i32 =
                        if houses[i] != 0 { 0i32 } else { cost[i][j - 1] };

                    let mut k: usize = 1;
                    while k <= target_us
                        invariant
                            m_us == m as usize,
                            n_us == n as usize,
                            target_us == target as usize,
                            stride == target_us + 1,
                            dp_size == (n_us + 1) * stride,
                            dp_size <= 2121,
                            m as int == houses@.len(),
                            m as int == cost@.len(),
                            1 <= m <= 100,
                            1 <= n <= 20,
                            1 <= target <= m,
                            forall|r: int| 0 <= r < m as int ==> 0 <= #[trigger] houses@[r] <= n,
                            forall|r: int| 0 <= r < m as int ==> (#[trigger] cost@[r])@.len() == n as int,
                            forall|r: int, c: int| 0 <= r < m as int && 0 <= c < n as int ==> 1 <= #[trigger] cost@[r]@[c] <= 10_000,
                            1 <= i < m_us,
                            1 <= j <= n_us,
                            houses@[i as int] == 0 || houses@[i as int] as usize == j,
                            paint_cost as int == (if houses@[i as int] as int != 0 { 0int } else { cost@[i as int]@[j as int - 1] as int }),
                            0 <= paint_cost <= 10_000,
                            prev_dp.len() == dp_size,
                            forall|jj: int, kk: int| 1 <= jj <= n_us && 0 <= kk <= target_us ==>
                                #[trigger] prev_dp@[jj * (stride as int) + kk] as int == dp_spec(houses@, cost@, n as int, (i - 1) as int, jj, kk),
                            curr_dp.len() == dp_size,
                            1 <= k <= target_us + 1,
                            forall|jj: int, kk: int| 1 <= jj < j && 0 <= kk <= target_us ==>
                                #[trigger] curr_dp@[jj * (stride as int) + kk] as int == dp_spec(houses@, cost@, n as int, i as int, jj, kk),
                            forall|kk: int| 0 <= kk < k ==>
                                #[trigger] curr_dp@[(j as int) * (stride as int) + kk] as int == dp_spec(houses@, cost@, n as int, i as int, j as int, kk),
                            forall|kk: int| k <= kk <= target_us ==>
                                #[trigger] curr_dp@[(j as int) * (stride as int) + kk] == 1_000_001i32,
                            forall|jj: int, kk: int| j < jj <= n_us && 0 <= kk <= target_us ==>
                                #[trigger] curr_dp@[jj * (stride as int) + kk] == 1_000_001i32,
                        decreases target_us + 1 - k,
                    {
                        proof {
                            lemma_idx_bounds(j as int, k as int, n as int, stride as int);
                            lemma_dp_spec_bounds(houses@, cost@, n as int, m as int, (i - 1) as int, j as int, k as int);
                            lemma_min_excluding_bounds(houses@, cost@, n as int, m as int, (i - 1) as int, j as int, (k - 1) as int, 1);
                        }
                        let same: i32 = prev_dp[j * stride + k];

                        let mut diff: i32 = 1_000_001i32;
                        let mut c: usize = 1;
                        while c <= n_us
                            invariant
                                m_us == m as usize,
                                n_us == n as usize,
                                target_us == target as usize,
                                stride == target_us + 1,
                                dp_size == (n_us + 1) * stride,
                                dp_size <= 2121,
                                m as int == houses@.len(),
                                m as int == cost@.len(),
                                1 <= m <= 100,
                                1 <= n <= 20,
                                1 <= target <= m,
                                forall|r: int| 0 <= r < m as int ==> (#[trigger] cost@[r])@.len() == n as int,
                                forall|r: int, cc: int| 0 <= r < m as int && 0 <= cc < n as int ==> 1 <= #[trigger] cost@[r]@[cc] <= 10_000,
                                1 <= i < m_us,
                                1 <= j <= n_us,
                                1 <= k <= target_us,
                                prev_dp.len() == dp_size,
                                forall|jj: int, kk: int| 1 <= jj <= n_us && 0 <= kk <= target_us ==>
                                    #[trigger] prev_dp@[jj * (stride as int) + kk] as int == dp_spec(houses@, cost@, n as int, (i - 1) as int, jj, kk),
                                1 <= c <= n_us + 1,
                                0 <= diff <= 1_000_001i32,
                                spec_min(diff as int, min_excluding(houses@, cost@, n as int, (i - 1) as int, j as int, (k - 1) as int, c as int))
                                    == min_excluding(houses@, cost@, n as int, (i - 1) as int, j as int, (k - 1) as int, 1),
                            decreases n_us + 1 - c,
                        {
                            if c != j {
                                proof {
                                    lemma_idx_bounds(c as int, (k - 1) as int, n as int, stride as int);
                                    lemma_dp_spec_bounds(houses@, cost@, n as int, m as int, (i - 1) as int, c as int, (k - 1) as int);
                                }
                                let val: i32 = prev_dp[c * stride + (k - 1)];
                                if val < diff {
                                    diff = val;
                                }
                            }
                            c += 1;
                        }

                        let best: i32 = if same <= diff { same } else { diff };
                        let ghost prev_curr = curr_dp@;
                        if best < 1_000_001i32 {
                            let total: i32 = paint_cost + best;
                            if total < 1_000_001i32 {
                                curr_dp.set(j * stride + k, total);
                            }
                        }
                        proof {
                            if k as int > i as int + 1 {
                                lemma_min_excluding_inf(houses@, cost@, n as int, (i - 1) as int, j as int, (k - 1) as int, 1);
                            }
                            assert(curr_dp@[(j as int) * (stride as int) + (k as int)] as int == dp_spec(houses@, cost@, n as int, i as int, j as int, k as int));
                            assert forall|jj: int, kk: int| 1 <= jj < j && 0 <= kk <= target_us implies
                                #[trigger] curr_dp@[jj * (stride as int) + kk] as int == dp_spec(houses@, cost@, n as int, i as int, jj, kk) by {
                                lemma_idx_bounds(jj, kk, n as int, stride as int);
                                if jj * (stride as int) + kk == (j as int) * (stride as int) + (k as int) {
                                    lemma_idx_inj(jj, kk, j as int, k as int, stride as int);
                                }
                                assert(curr_dp@[jj * (stride as int) + kk] == prev_curr[jj * (stride as int) + kk]);
                            };
                            assert forall|kk: int| 0 <= kk < k + 1 implies
                                #[trigger] curr_dp@[(j as int) * (stride as int) + kk] as int == dp_spec(houses@, cost@, n as int, i as int, j as int, kk) by {
                                lemma_idx_bounds(j as int, kk, n as int, stride as int);
                                if kk < k {
                                    assert(curr_dp@[(j as int) * (stride as int) + kk] == prev_curr[(j as int) * (stride as int) + kk]);
                                }
                            };
                            assert forall|kk: int| k + 1 <= kk <= target_us implies
                                #[trigger] curr_dp@[(j as int) * (stride as int) + kk] == 1_000_001i32 by {
                                lemma_idx_bounds(j as int, kk, n as int, stride as int);
                                assert(curr_dp@[(j as int) * (stride as int) + kk] == prev_curr[(j as int) * (stride as int) + kk]);
                            };
                            assert forall|jj: int, kk: int| j < jj <= n_us && 0 <= kk <= target_us implies
                                #[trigger] curr_dp@[jj * (stride as int) + kk] == 1_000_001i32 by {
                                lemma_idx_bounds(jj, kk, n as int, stride as int);
                                if jj * (stride as int) + kk == (j as int) * (stride as int) + (k as int) {
                                    lemma_idx_inj(jj, kk, j as int, k as int, stride as int);
                                }
                                assert(curr_dp@[jj * (stride as int) + kk] == prev_curr[jj * (stride as int) + kk]);
                            };
                        }

                        k += 1;
                    }
                }
                j += 1;
            }

            prev_dp = curr_dp;
            i += 1;
        }

        proof {
            lemma_min_final_bounds(houses@, cost@, n as int, m as int, target as int, 1);
        }
        let mut ans: i32 = 1_000_001i32;
        let mut j: usize = 1;
        while j <= n_us
            invariant
                m_us == m as usize,
                n_us == n as usize,
                target_us == target as usize,
                stride == target_us + 1,
                dp_size == (n_us + 1) * stride,
                dp_size <= 2121,
                m as int == houses@.len(),
                m as int == cost@.len(),
                1 <= m <= 100,
                1 <= n <= 20,
                1 <= target <= m,
                forall|r: int| 0 <= r < m as int ==> (#[trigger] cost@[r])@.len() == n as int,
                forall|r: int, cc: int| 0 <= r < m as int && 0 <= cc < n as int ==> 1 <= #[trigger] cost@[r]@[cc] <= 10_000,
                prev_dp.len() == dp_size,
                forall|jj: int, kk: int| 1 <= jj <= n_us && 0 <= kk <= target_us ==>
                    #[trigger] prev_dp@[jj * (stride as int) + kk] as int == dp_spec(houses@, cost@, n as int, (m - 1) as int, jj, kk),
                1 <= j <= n_us + 1,
                0 <= ans <= 1_000_001i32,
                spec_min(ans as int, min_final(houses@, cost@, n as int, m as int, target as int, j as int))
                    == min_final(houses@, cost@, n as int, m as int, target as int, 1),
            decreases n_us + 1 - j,
        {
            proof {
                lemma_idx_bounds(j as int, target as int, n as int, stride as int);
                lemma_dp_spec_bounds(houses@, cost@, n as int, m as int, (m - 1) as int, j as int, target as int);
            }
            let val: i32 = prev_dp[j * stride + target_us];
            if val < ans {
                ans = val;
            }
            j += 1;
        }

        if ans >= 1_000_001i32 { -1i32 } else { ans }
    }
}

}
