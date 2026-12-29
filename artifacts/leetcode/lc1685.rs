use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn spec_abs(x: int) -> int {
    if x >= 0 { x } else { -x }
}

pub open spec fn sum_abs_diffs(nums: Seq<i32>, i: int, j: int) -> int
    decreases nums.len() - j,
{
    if j >= nums.len() {
        0
    } else {
        spec_abs(nums[i] as int - nums[j] as int) + sum_abs_diffs(nums, i, j + 1)
    }
}

spec fn prefix_sum(nums: Seq<i32>, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else {
        prefix_sum(nums, k - 1) + nums[k - 1] as int
    }
}

proof fn lemma_prefix_sum_bounds(nums: Seq<i32>, k: int, lo: int, hi: int)
    requires
        0 <= k <= nums.len(),
        forall |idx: int| 0 <= idx < k ==> lo <= #[trigger] nums[idx] as int <= hi,
    ensures
        k * lo <= prefix_sum(nums, k) <= k * hi,
    decreases k,
{
    if k > 0 {
        lemma_prefix_sum_bounds(nums, k - 1, lo, hi);
        assert((k - 1) * lo + lo == k * lo) by (nonlinear_arith);
        assert((k - 1) * hi + hi == k * hi) by (nonlinear_arith);
    } else {
        assert(k * lo == 0 && k * hi == 0) by (nonlinear_arith)
            requires k == 0;
    }
}

proof fn lemma_suffix_sum_bounds(nums: Seq<i32>, l: int, r: int, lo: int, hi: int)
    requires
        0 <= l <= r <= nums.len(),
        forall |idx: int| l <= idx < r ==> lo <= #[trigger] nums[idx] as int <= hi,
    ensures
        (r - l) * lo <= prefix_sum(nums, r) - prefix_sum(nums, l) <= (r - l) * hi,
    decreases r - l,
{
    if r > l {
        lemma_suffix_sum_bounds(nums, l, r - 1, lo, hi);
        assert((r - 1 - l) * lo + lo == (r - l) * lo) by (nonlinear_arith);
        assert((r - 1 - l) * hi + hi == (r - l) * hi) by (nonlinear_arith);
    } else {
        assert((r - l) * lo == 0 && (r - l) * hi == 0) by (nonlinear_arith)
            requires r == l;
    }
}

proof fn lemma_sum_abs_diffs_right(nums: Seq<i32>, i: int, j: int)
    requires
        0 <= i <= j <= nums.len(),
        i < nums.len(),
        forall |a: int, b: int| 0 <= a <= b < nums.len() ==> nums[a] <= nums[b],
    ensures
        sum_abs_diffs(nums, i, j)
            == (prefix_sum(nums, nums.len() as int) - prefix_sum(nums, j))
                - (nums.len() - j) * (nums[i] as int),
    decreases nums.len() - j,
{
    if j < nums.len() {
        lemma_sum_abs_diffs_right(nums, i, j + 1);
        assert(nums[i] <= nums[j]);
        assert(spec_abs(nums[i] as int - nums[j] as int) == nums[j] as int - nums[i] as int);
        assert(prefix_sum(nums, j + 1) == prefix_sum(nums, j) + nums[j] as int);
        assert((nums.len() - j) * (nums[i] as int) == (nums.len() - (j + 1)) * (nums[i] as int) + nums[i] as int) by (nonlinear_arith);
    } else {
        assert((nums.len() - j) * (nums[i] as int) == 0) by (nonlinear_arith)
            requires j == nums.len();
    }
}

proof fn lemma_sum_abs_diffs_left(nums: Seq<i32>, i: int, j: int)
    requires
        0 <= j <= i < nums.len(),
        forall |a: int, b: int| 0 <= a <= b < nums.len() ==> nums[a] <= nums[b],
    ensures
        sum_abs_diffs(nums, i, j)
            == (i - j) * (nums[i] as int) - (prefix_sum(nums, i) - prefix_sum(nums, j))
                + sum_abs_diffs(nums, i, i),
    decreases i - j,
{
    if j < i {
        lemma_sum_abs_diffs_left(nums, i, j + 1);
        assert(nums[j] <= nums[i]);
        assert(spec_abs(nums[i] as int - nums[j] as int) == nums[i] as int - nums[j] as int);
        assert(prefix_sum(nums, j + 1) == prefix_sum(nums, j) + nums[j] as int);
        assert((i - j) * (nums[i] as int) == (i - (j + 1)) * (nums[i] as int) + nums[i] as int) by (nonlinear_arith);
    } else {
        assert((i - j) * (nums[i] as int) == 0) by (nonlinear_arith)
            requires i == j;
    }
}

proof fn lemma_sum_abs_diffs_full(nums: Seq<i32>, i: int)
    requires
        0 <= i < nums.len(),
        forall |a: int, b: int| 0 <= a <= b < nums.len() ==> nums[a] <= nums[b],
    ensures
        sum_abs_diffs(nums, i, 0)
            == i * (nums[i] as int) - prefix_sum(nums, i)
                + (prefix_sum(nums, nums.len() as int) - prefix_sum(nums, i) - nums[i] as int)
                - (nums.len() - 1 - i) * (nums[i] as int),
{
    lemma_sum_abs_diffs_left(nums, i, 0);
    lemma_sum_abs_diffs_right(nums, i, i + 1);
    assert(sum_abs_diffs(nums, i, i) == sum_abs_diffs(nums, i, i + 1));
    assert(prefix_sum(nums, i + 1) == prefix_sum(nums, i) + nums[i] as int);
}

impl Solution {
    pub fn get_sum_absolute_differences(nums: Vec<i32>) -> (result: Vec<i32>)
        requires
            2 <= nums@.len() <= 100_000,
            forall |i: int| 0 <= i < nums@.len() ==> 1 <= #[trigger] nums@[i] <= 10_000,
            forall |i: int, j: int| 0 <= i <= j < nums@.len() ==> nums@[i] <= nums@[j],
        ensures
            result@.len() == nums@.len(),
            forall |i: int| 0 <= i < result@.len() ==> #[trigger] result@[i] as int == sum_abs_diffs(nums@, i, 0),
    {
        let n = nums.len() as i32;
        let mut total_sum: i32 = 0;
        let mut i: i32 = 0;

        while i < n
            invariant
                0 <= i <= n,
                n == nums@.len(),
                2 <= n <= 100_000,
                forall |k: int| 0 <= k < n ==> 1 <= #[trigger] nums@[k] <= 10_000,
                total_sum as int == prefix_sum(nums@, i as int),
                0 <= total_sum as int <= (i as int) * 10_000,
            decreases n - i,
        {
            total_sum = total_sum + nums[i as usize];
            i = i + 1;
        }

        let mut result: Vec<i32> = Vec::new();
        let mut prefix: i32 = 0;
        i = 0;

        while i < n
            invariant
                0 <= i <= n,
                n == nums@.len(),
                2 <= n <= 100_000,
                forall |k: int| 0 <= k < n ==> 1 <= #[trigger] nums@[k] <= 10_000,
                forall |a: int, b: int| 0 <= a <= b < n ==> nums@[a] <= nums@[b],
                total_sum as int == prefix_sum(nums@, n as int),
                0 <= total_sum as int <= (n as int) * 10_000,
                prefix as int == prefix_sum(nums@, i as int),
                0 <= prefix as int <= (i as int) * 10_000,
                result@.len() == i,
                forall |k: int| 0 <= k < i ==> #[trigger] result@[k] as int == sum_abs_diffs(nums@, k, 0),
            decreases n - i,
        {
            proof {
                lemma_prefix_sum_bounds(nums@, i as int, 1, nums@[i as int] as int);
                lemma_suffix_sum_bounds(nums@, (i + 1) as int, n as int, nums@[i as int] as int, 10_000);
                lemma_sum_abs_diffs_full(nums@, i as int);
                assert(prefix_sum(nums@, (i + 1) as int) == prefix_sum(nums@, i as int) + nums@[i as int] as int);
                assert((i as int) * (nums@[i as int] as int) <= (i as int) * 10_000) by (nonlinear_arith)
                    requires 0 <= i <= 100_000, 1 <= nums@[i as int] <= 10_000;
                assert(((n - 1 - i) as int) * (nums@[i as int] as int) <= ((n - 1 - i) as int) * 10_000) by (nonlinear_arith)
                    requires 0 <= n - 1 - i <= 100_000, 1 <= nums@[i as int] <= 10_000;
            }
            let left = i * nums[i as usize] - prefix;
            let suffix = total_sum - prefix - nums[i as usize];
            let right = suffix - (n - 1 - i) * nums[i as usize];
            result.push(left + right);
            prefix = prefix + nums[i as usize];
            i = i + 1;
        }

        result
    }
}

}
