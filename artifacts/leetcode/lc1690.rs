use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn spec_sum(stones: Seq<i32>, i: int, j: int) -> int
    decreases (if j >= i { j - i + 1 } else { 0 }),
{
    if i > j {
        0
    } else {
        stones[i] as int + spec_sum(stones, i + 1, j)
    }
}

pub open spec fn spec_optimal_diff(stones: Seq<i32>, i: int, j: int) -> int
    decreases (if j > i { j - i } else { 0 }),
{
    if i >= j {
        0
    } else {
        let left = spec_sum(stones, i + 1, j) - spec_optimal_diff(stones, i + 1, j);
        let right = spec_sum(stones, i, j - 1) - spec_optimal_diff(stones, i, j - 1);
        if left >= right { left } else { right }
    }
}

proof fn lemma_spec_sum_snoc(stones: Seq<i32>, i: int, j: int)
    requires
        0 <= i <= j < stones.len(),
    ensures
        spec_sum(stones, i, j) == spec_sum(stones, i, j - 1) + stones[j] as int,
    decreases j - i,
{
    if i < j {
        lemma_spec_sum_snoc(stones, i + 1, j);
    } else {
        assert(spec_sum(stones, i + 1, j) == 0);
        assert(spec_sum(stones, i, j - 1) == 0);
    }
}

proof fn lemma_spec_sum_bounds(stones: Seq<i32>, i: int, j: int)
    requires
        0 <= i,
        j < stones.len(),
        forall |k: int| 0 <= k < stones.len() ==> 1 <= #[trigger] stones[k] <= 1000,
    ensures
        0 <= spec_sum(stones, i, j),
        i <= j ==> spec_sum(stones, i, j) <= (j - i + 1) * 1000,
    decreases (if j >= i { j - i + 1 } else { 0 }),
{
    if i <= j {
        lemma_spec_sum_bounds(stones, i + 1, j);
    }
}

proof fn lemma_spec_optimal_diff_bounds(stones: Seq<i32>, i: int, j: int)
    requires
        0 <= i,
        j < stones.len(),
        forall |k: int| 0 <= k < stones.len() ==> 1 <= #[trigger] stones[k] <= 1000,
    ensures
        0 <= spec_optimal_diff(stones, i, j) <= spec_sum(stones, i, j),
    decreases (if j > i { j - i } else { 0 }),
{
    lemma_spec_sum_bounds(stones, i, j);
    if i < j {
        lemma_spec_optimal_diff_bounds(stones, i + 1, j);
        lemma_spec_optimal_diff_bounds(stones, i, j - 1);
        lemma_spec_sum_snoc(stones, i, j);
    }
}

impl Solution {
    pub fn stone_game_vii(stones: Vec<i32>) -> (res: i32)
        requires
            2 <= stones.len() <= 1000,
            forall |i: int| 0 <= i < stones.len() ==> 1 <= #[trigger] stones[i] <= 1000,
        ensures
            res as int == spec_optimal_diff(stones@, 0, stones@.len() - 1),
    {
        let n = stones.len();
        let mut dp: Vec<i32> = Vec::new();
        let mut k: usize = 0;
        while k < n
            invariant
                0 <= k <= n,
                n == stones.len(),
                dp.len() == k,
                forall |idx: int| 0 <= idx < k ==> dp[idx] == 0,
            decreases n - k,
        {
            dp.push(0i32);
            k = k + 1;
        }
        let mut i: i32 = n as i32 - 2;
        while i >= 0
            invariant
                n == stones.len(),
                2 <= n <= 1000,
                forall |idx: int| 0 <= idx < n ==> 1 <= #[trigger] stones[idx] <= 1000,
                dp.len() == n,
                -1 <= i <= n as i32 - 2,
                forall |idx: int| 0 <= idx <= i ==> dp[idx] == 0,
                forall |idx: int| i + 1 <= idx < n ==> dp[idx] as int == spec_optimal_diff(stones@, i + 1, idx),
            decreases i + 1,
        {
            let mut total: i32 = stones[i as usize];
            let mut j: usize = (i + 1) as usize;
            proof {
                assert(spec_sum(stones@, i as int + 1, i as int) == 0);
            }
            while j < n
                invariant
                    n == stones.len(),
                    2 <= n <= 1000,
                    forall |idx: int| 0 <= idx < n ==> 1 <= #[trigger] stones[idx] <= 1000,
                    dp.len() == n,
                    0 <= i <= n as i32 - 2,
                    i + 1 <= j <= n,
                    total as int == spec_sum(stones@, i as int, j as int - 1),
                    0 <= total as int <= (j as int - i as int) * 1000,
                    forall |idx: int| 0 <= idx < i ==> dp[idx] == 0,
                    dp[i as int] == 0,
                    forall |idx: int| i <= idx < j ==> dp[idx] as int == spec_optimal_diff(stones@, i as int, idx),
                    forall |idx: int| j <= idx < n ==> dp[idx] as int == spec_optimal_diff(stones@, i + 1, idx),
                decreases n - j,
            {
                proof {
                    lemma_spec_sum_snoc(stones@, i as int, j as int);
                    lemma_spec_sum_bounds(stones@, i as int, j as int);
                    lemma_spec_sum_bounds(stones@, i + 1, j as int);
                    lemma_spec_sum_bounds(stones@, i as int, j as int - 1);
                    lemma_spec_optimal_diff_bounds(stones@, i + 1, j as int);
                    lemma_spec_optimal_diff_bounds(stones@, i as int, j as int - 1);
                }
                total = total + stones[j];
                let left = total - stones[i as usize] - dp[j];
                let right = total - stones[j] - dp[j - 1];
                if left >= right {
                    dp.set(j, left);
                } else {
                    dp.set(j, right);
                }
                j = j + 1;
            }
            i = i - 1;
        }
        dp[n - 1]
    }
}

}
