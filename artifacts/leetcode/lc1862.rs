use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn inner_sum(nums: Seq<i32>, i: int, end_j: int) -> int
    decreases end_j,
{
    if end_j <= 0 {
        0
    } else {
        inner_sum(nums, i, end_j - 1) + (nums[i] as int) / (nums[end_j - 1] as int)
    }
}

pub open spec fn outer_sum(nums: Seq<i32>, end_i: int) -> int
    decreases end_i,
{
    if end_i <= 0 {
        0
    } else {
        outer_sum(nums, end_i - 1) + inner_sum(nums, end_i - 1, nums.len() as int)
    }
}

spec fn freq(nums: Seq<i32>, val: int, end: int) -> int
    decreases end,
{
    if end <= 0 {
        0
    } else {
        freq(nums, val, end - 1) + if nums[end - 1] as int == val { 1int } else { 0int }
    }
}

spec fn freq_le(nums: Seq<i32>, hi: int, end: int) -> int
    decreases end,
{
    if end <= 0 {
        0
    } else {
        freq_le(nums, hi, end - 1) + if nums[end - 1] as int <= hi { 1int } else { 0int }
    }
}

spec fn count_in_range(nums: Seq<i32>, lo: int, hi: int, end: int) -> int
    decreases end,
{
    if end <= 0 {
        0
    } else {
        count_in_range(nums, lo, hi, end - 1)
            + if lo <= nums[end - 1] as int && nums[end - 1] as int <= hi { 1int } else { 0int }
    }
}

spec fn col_sum(nums: Seq<i32>, d: int, end_i: int) -> int
    decreases end_i,
{
    if end_i <= 0 {
        0
    } else {
        col_sum(nums, d, end_i - 1) + (nums[end_i - 1] as int) / d
    }
}

spec fn col_sum_bounded(nums: Seq<i32>, d: int, max_k: int, end_i: int) -> int
    decreases end_i,
{
    if end_i <= 0 {
        0
    } else {
        let q = (nums[end_i - 1] as int) / d;
        col_sum_bounded(nums, d, max_k, end_i - 1)
            + if 1 <= q && q <= max_k { q } else { 0int }
    }
}

spec fn outer_row_sum(nums: Seq<i32>, end_i: int, end_j: int) -> int
    decreases end_i,
{
    if end_i <= 0 {
        0
    } else {
        outer_row_sum(nums, end_i - 1, end_j) + inner_sum(nums, end_i - 1, end_j)
    }
}

spec fn outer_col_sum(nums: Seq<i32>, end_i: int, end_j: int) -> int
    decreases end_j,
{
    if end_j <= 0 {
        0
    } else {
        outer_col_sum(nums, end_i, end_j - 1) + col_sum(nums, nums[end_j - 1] as int, end_i)
    }
}

proof fn lemma_freq_bounds(nums: Seq<i32>, val: int, end: int)
    requires
        0 <= end <= nums.len(),
    ensures
        0 <= freq(nums, val, end) <= end,
    decreases end,
{
    if end > 0 {
        lemma_freq_bounds(nums, val, end - 1);
    }
}

proof fn lemma_freq_le_bounds(nums: Seq<i32>, hi: int, end: int)
    requires
        0 <= end <= nums.len(),
    ensures
        0 <= freq_le(nums, hi, end) <= end,
    decreases end,
{
    if end > 0 {
        lemma_freq_le_bounds(nums, hi, end - 1);
    }
}

proof fn lemma_freq_le_zero(nums: Seq<i32>, end: int)
    requires
        0 <= end <= nums.len(),
        forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100_000,
    ensures
        freq_le(nums, 0, end) == freq(nums, 0, end),
    decreases end,
{
    if end > 0 {
        lemma_freq_le_zero(nums, end - 1);
        assert(nums[end - 1] >= 1);
    }
}

proof fn lemma_freq_le_step(nums: Seq<i32>, v: int, end: int)
    requires
        0 <= end <= nums.len(),
    ensures
        freq_le(nums, v, end) == freq_le(nums, v - 1, end) + freq(nums, v, end),
    decreases end,
{
    if end > 0 {
        lemma_freq_le_step(nums, v, end - 1);
    }
}

proof fn lemma_count_in_range(nums: Seq<i32>, lo: int, hi: int, end: int)
    requires
        0 <= end <= nums.len(),
        lo <= hi,
    ensures
        count_in_range(nums, lo, hi, end) == freq_le(nums, hi, end) - freq_le(nums, lo - 1, end),
        0 <= count_in_range(nums, lo, hi, end) <= end,
    decreases end,
{
    if end > 0 {
        lemma_count_in_range(nums, lo, hi, end - 1);
    }
}

proof fn lemma_div_bounds(x: int, d: int)
    requires
        1 <= x <= 100_000,
        1 <= d <= 100_000,
    ensures
        0 <= x / d <= 100_000int / d,
        0 <= x / d <= 100_000,
{
    vstd::arithmetic::div_mod::lemma_div_is_ordered(x, 100_000, d);
    vstd::arithmetic::div_mod::lemma_div_is_ordered(0, x, d);
    vstd::arithmetic::div_mod::lemma_div_by_self(d);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, d);
    let q = x / d;
    let r = x % d;
    assert(0 <= q <= 100_000) by(nonlinear_arith)
        requires x == d * q + r, 0 <= r < d, 1 <= x <= 100_000, 1 <= d <= 100_000;
}

proof fn lemma_k_mul_d_bounds(k: int, d: int)
    requires
        1 <= d <= 100_000,
        1 <= k <= 100_000int / d,
    ensures
        1 <= k * d <= 100_000,
        1 <= (k + 1) * d <= 200_000,
        k * d <= (k + 1) * d - 1,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(100_000, d);
    let q = 100_000int / d;
    let r = 100_000int % d;
    assert(1 <= k * d <= 100_000 && 1 <= (k + 1) * d <= 200_000 && k * d <= (k + 1) * d - 1) by(nonlinear_arith)
        requires 100_000 == d * q + r, 0 <= r < d, 1 <= d <= 100_000, 1 <= k <= q;
}

proof fn lemma_div_range_equiv(x: int, d: int, k: int, hi: int)
    requires
        1 <= x <= 100_000,
        1 <= d <= 100_000,
        1 <= k <= 100_000int / d,
        hi == if (k + 1) * d - 1 > 100_000 { 100_000 } else { (k + 1) * d - 1 },
    ensures
        (k * d <= x && x <= hi) <==> (x / d == k),
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, d);
    let q = x / d;
    let r = x % d;
    if q == k {
        assert(k * d <= x && x <= (k + 1) * d - 1) by(nonlinear_arith)
            requires x == d * q + r, 0 <= r < d, q == k, 1 <= d;
    }
    if k * d <= x && x <= hi {
        assert(x <= (k + 1) * d - 1);
        assert(q == k) by(nonlinear_arith)
            requires x == d * q + r, 0 <= r < d, k * d <= x, x <= (k + 1) * d - 1, 1 <= d;
    }
}

proof fn lemma_col_sum_bounded_zero(nums: Seq<i32>, d: int, end: int)
    requires
        0 <= end <= nums.len(),
    ensures
        col_sum_bounded(nums, d, 0, end) == 0,
    decreases end,
{
    if end > 0 {
        lemma_col_sum_bounded_zero(nums, d, end - 1);
    }
}

proof fn lemma_col_sum_bounded_step(nums: Seq<i32>, d: int, k: int, hi: int, end: int)
    requires
        0 <= end <= nums.len(),
        forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100_000,
        1 <= d <= 100_000,
        1 <= k <= 100_000int / d,
        hi == if (k + 1) * d - 1 > 100_000 { 100_000 } else { (k + 1) * d - 1 },
    ensures
        col_sum_bounded(nums, d, k, end) ==
            col_sum_bounded(nums, d, k - 1, end) + k * count_in_range(nums, k * d, hi, end),
    decreases end,
{
    if end > 0 {
        lemma_col_sum_bounded_step(nums, d, k, hi, end - 1);
        lemma_div_range_equiv(nums[end - 1] as int, d, k, hi);
        let q = (nums[end - 1] as int) / d;
        let prev_cnt = count_in_range(nums, k * d, hi, end - 1);
        if q == k {
            assert(k * (prev_cnt + 1) == k * prev_cnt + k) by(nonlinear_arith);
        }
    }
}

proof fn lemma_col_sum_bounded_eq_full(nums: Seq<i32>, d: int, kmax: int, end: int)
    requires
        0 <= end <= nums.len(),
        forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100_000,
        1 <= d <= 100_000,
        kmax == 100_000int / d,
    ensures
        col_sum_bounded(nums, d, kmax, end) == col_sum(nums, d, end),
    decreases end,
{
    if end > 0 {
        lemma_col_sum_bounded_eq_full(nums, d, kmax, end - 1);
        lemma_div_bounds(nums[end - 1] as int, d);
    }
}

proof fn lemma_col_sum_bounded_bounds(nums: Seq<i32>, d: int, max_k: int, end: int)
    requires
        0 <= end <= nums.len(),
        forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100_000,
        1 <= d <= 100_000,
        0 <= max_k <= 100_000,
    ensures
        0 <= col_sum_bounded(nums, d, max_k, end) <= end * 100_000,
    decreases end,
{
    if end > 0 {
        lemma_col_sum_bounded_bounds(nums, d, max_k, end - 1);
        lemma_div_bounds(nums[end - 1] as int, d);
    }
}

proof fn lemma_col_sum_bounds(nums: Seq<i32>, d: int, end: int)
    requires
        0 <= end <= nums.len(),
        forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100_000,
        1 <= d <= 100_000,
    ensures
        0 <= col_sum(nums, d, end) <= end * 100_000,
    decreases end,
{
    if end > 0 {
        lemma_col_sum_bounds(nums, d, end - 1);
        lemma_div_bounds(nums[end - 1] as int, d);
    }
}

proof fn lemma_outer_col_sum_step_i(nums: Seq<i32>, end_i: int, end_j: int)
    requires
        1 <= end_i <= nums.len(),
        0 <= end_j <= nums.len(),
    ensures
        outer_col_sum(nums, end_i, end_j) ==
            outer_col_sum(nums, end_i - 1, end_j) + inner_sum(nums, end_i - 1, end_j),
    decreases end_j,
{
    if end_j > 0 {
        lemma_outer_col_sum_step_i(nums, end_i, end_j - 1);
    }
}

proof fn lemma_outer_col_sum_zero_i(nums: Seq<i32>, end_j: int)
    requires
        0 <= end_j <= nums.len(),
    ensures
        outer_col_sum(nums, 0, end_j) == 0,
    decreases end_j,
{
    if end_j > 0 {
        lemma_outer_col_sum_zero_i(nums, end_j - 1);
    }
}

proof fn lemma_transpose(nums: Seq<i32>, end_i: int, end_j: int)
    requires
        0 <= end_i <= nums.len(),
        0 <= end_j <= nums.len(),
    ensures
        outer_row_sum(nums, end_i, end_j) == outer_col_sum(nums, end_i, end_j),
    decreases end_i,
{
    if end_i == 0 {
        lemma_outer_col_sum_zero_i(nums, end_j);
    } else {
        lemma_transpose(nums, end_i - 1, end_j);
        lemma_outer_col_sum_step_i(nums, end_i, end_j);
    }
}

proof fn lemma_outer_row_eq_outer(nums: Seq<i32>, end_i: int)
    requires
        0 <= end_i <= nums.len(),
    ensures
        outer_row_sum(nums, end_i, nums.len() as int) == outer_sum(nums, end_i),
    decreases end_i,
{
    if end_i > 0 {
        lemma_outer_row_eq_outer(nums, end_i - 1);
    }
}

proof fn lemma_add_mod(a: int, b: int, m: int)
    requires
        a >= 0,
        b >= 0,
        m > 0,
    ensures
        ((a % m) + b) % m == (a + b) % m,
{
    vstd::arithmetic::div_mod::lemma_add_mod_noop(a, b, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(a % m, b, m);
    vstd::arithmetic::div_mod::lemma_mod_twice(a, m);
}

proof fn lemma_outer_col_sum_nonneg(nums: Seq<i32>, end_i: int, end_j: int)
    requires
        0 <= end_i <= nums.len(),
        0 <= end_j <= nums.len(),
        forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100_000,
    ensures
        outer_col_sum(nums, end_i, end_j) >= 0,
    decreases end_j,
{
    if end_j > 0 {
        lemma_outer_col_sum_nonneg(nums, end_i, end_j - 1);
        lemma_col_sum_bounds(nums, nums[end_j - 1] as int, end_i);
    }
}

impl Solution {
    pub fn sum_of_floored_pairs(nums: Vec<i32>) -> (result: i32)
        requires
            1 <= nums.len() <= 100_000,
            forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100_000,
        ensures
            result as int == outer_sum(nums@, nums.len() as int) % 1_000_000_007,
    {
        let n = nums.len();
        let modulo: i64 = 1_000_000_007;

        let mut count: Vec<i64> = Vec::new();
        let mut vi: usize = 0;
        while vi <= 100_000
            invariant
                0 <= vi <= 100_001,
                count.len() == vi,
                forall|u: int| 0 <= u < vi ==> count@[u] == 0,
            decreases 100_001 - vi,
        {
            count.push(0);
            vi = vi + 1;
        }

        let mut i: usize = 0;
        while i < n
            invariant
                n == nums.len(),
                1 <= n <= 100_000,
                forall|t: int| 0 <= t < n ==> 1 <= #[trigger] nums@[t] <= 100_000,
                count.len() == 100_001,
                0 <= i <= n,
                forall|u: int| 0 <= u <= 100_000 ==> count@[u] as int == freq(nums@, u, i as int),
            decreases n - i,
        {
            let val = nums[i] as usize;
            proof {
                lemma_freq_bounds(nums@, val as int, i as int);
            }
            count.set(val, count[val] + 1);
            i = i + 1;
        }

        let mut prefix: Vec<i64> = Vec::new();
        prefix.push(count[0]);
        proof {
            lemma_freq_le_zero(nums@, n as int);
        }
        let mut v1: usize = 1;
        while v1 <= 100_000
            invariant
                n == nums.len(),
                1 <= n <= 100_000,
                count.len() == 100_001,
                forall|u: int| 0 <= u <= 100_000 ==> count@[u] as int == freq(nums@, u, n as int),
                1 <= v1 <= 100_001,
                prefix.len() == v1,
                forall|u: int| 0 <= u < v1 ==> prefix@[u] as int == freq_le(nums@, u, n as int),
            decreases 100_001 - v1,
        {
            proof {
                lemma_freq_le_bounds(nums@, (v1 - 1) as int, n as int);
                lemma_freq_bounds(nums@, v1 as int, n as int);
                lemma_freq_le_step(nums@, v1 as int, n as int);
            }
            let next = prefix[v1 - 1] + count[v1];
            prefix.push(next);
            v1 = v1 + 1;
        }

        let mut gval: Vec<i64> = Vec::new();
        gval.push(0);
        let mut v2: usize = 1;
        while v2 <= 100_000
            invariant
                n == nums.len(),
                1 <= n <= 100_000,
                forall|t: int| 0 <= t < n ==> 1 <= #[trigger] nums@[t] <= 100_000,
                prefix.len() == 100_001,
                forall|u: int| 0 <= u <= 100_000 ==> prefix@[u] as int == freq_le(nums@, u, n as int),
                1 <= v2 <= 100_001,
                gval.len() == v2,
                forall|u: int| 1 <= u < v2 ==> gval@[u] as int == col_sum(nums@, u, n as int),
            decreases 100_001 - v2,
        {
            let kmax_bound: usize = 100_000 / v2;
            let mut g: i64 = 0;
            let mut k: usize = 1;
            proof {
                lemma_col_sum_bounded_zero(nums@, v2 as int, n as int);
            }
            while k <= kmax_bound
                invariant
                    n == nums.len(),
                    1 <= n <= 100_000,
                    forall|t: int| 0 <= t < n ==> 1 <= #[trigger] nums@[t] <= 100_000,
                    prefix.len() == 100_001,
                    forall|u: int| 0 <= u <= 100_000 ==> prefix@[u] as int == freq_le(nums@, u, n as int),
                    1 <= v2 <= 100_000,
                    kmax_bound as int == 100_000int / (v2 as int),
                    1 <= k <= kmax_bound + 1,
                    g as int == col_sum_bounded(nums@, v2 as int, (k - 1) as int, n as int),
                decreases kmax_bound + 1 - k,
            {
                proof {
                    lemma_k_mul_d_bounds(k as int, v2 as int);
                }
                let lo = k * v2;
                let k1 = k + 1;
                let hi_raw = k1 * v2 - 1;
                let hi: usize = if hi_raw > 100_000 { 100_000 } else { hi_raw };
                proof {
                    lemma_freq_le_bounds(nums@, hi as int, n as int);
                    lemma_freq_le_bounds(nums@, (lo - 1) as int, n as int);
                    lemma_count_in_range(nums@, lo as int, hi as int, n as int);
                    lemma_col_sum_bounded_step(nums@, v2 as int, k as int, hi as int, n as int);
                    lemma_col_sum_bounded_bounds(nums@, v2 as int, (k - 1) as int, n as int);
                    lemma_col_sum_bounded_bounds(nums@, v2 as int, k as int, n as int);
                    assert(0 <= (k as int) * count_in_range(nums@, lo as int, hi as int, n as int) <= 10_000_000_000) by(nonlinear_arith)
                        requires 1 <= k <= 100_000, 0 <= count_in_range(nums@, lo as int, hi as int, n as int) <= 100_000;
                }
                let range_count = prefix[hi] - prefix[lo - 1];
                g = g + (k as i64) * range_count;
                k = k + 1;
            }
            proof {
                lemma_col_sum_bounded_eq_full(nums@, v2 as int, kmax_bound as int, n as int);
            }
            gval.push(g);
            v2 = v2 + 1;
        }

        let mut total: i64 = 0;
        let mut j: usize = 0;
        while j < n
            invariant
                n == nums.len(),
                1 <= n <= 100_000,
                modulo == 1_000_000_007,
                forall|t: int| 0 <= t < n ==> 1 <= #[trigger] nums@[t] <= 100_000,
                gval.len() == 100_001,
                forall|u: int| 1 <= u <= 100_000 ==> gval@[u] as int == col_sum(nums@, u, n as int),
                0 <= j <= n,
                0 <= total < modulo,
                total as int == outer_col_sum(nums@, n as int, j as int) % (modulo as int),
            decreases n - j,
        {
            let val = nums[j] as usize;
            proof {
                lemma_col_sum_bounds(nums@, val as int, n as int);
                lemma_outer_col_sum_nonneg(nums@, n as int, j as int);
                lemma_add_mod(outer_col_sum(nums@, n as int, j as int), col_sum(nums@, val as int, n as int), modulo as int);
            }
            total = (total + gval[val]) % modulo;
            j = j + 1;
        }
        proof {
            lemma_transpose(nums@, n as int, n as int);
            lemma_outer_row_eq_outer(nums@, n as int);
        }
        (total % modulo) as i32
    }
}

}
