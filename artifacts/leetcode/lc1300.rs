use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn min_spec(a: int, b: int) -> int {
    if a <= b { a } else { b }
}

pub open spec fn mutated_sum(arr: Seq<i32>, value: int) -> int
    decreases arr.len()
{
    if arr.len() == 0 {
        0
    } else {
        min_spec(arr[arr.len() - 1] as int, value) + mutated_sum(arr.drop_last(), value)
    }
}

pub open spec fn abs_diff(a: int, b: int) -> int {
    if a >= b { a - b } else { b - a }
}

proof fn lemma_mutated_sum_mono(arr: Seq<i32>, v1: int, v2: int)
    requires
        v1 <= v2,
    ensures
        mutated_sum(arr, v1) <= mutated_sum(arr, v2),
    decreases arr.len(),
{
    if arr.len() > 0 {
        lemma_mutated_sum_mono(arr.drop_last(), v1, v2);
    }
}

proof fn lemma_mutated_sum_zero(arr: Seq<i32>)
    requires
        forall |i: int| 0 <= i < arr.len() ==> arr[i] >= 0,
    ensures
        mutated_sum(arr, 0) == 0,
    decreases arr.len(),
{
    if arr.len() > 0 {
        assert(forall |i: int| 0 <= i < arr.drop_last().len() ==> arr.drop_last()[i] == arr[i]);
        lemma_mutated_sum_zero(arr.drop_last());
    }
}

proof fn lemma_mutated_sum_above_max(arr: Seq<i32>, max_val: int, v: int)
    requires
        forall |i: int| 0 <= i < arr.len() ==> arr[i] <= max_val,
        v >= max_val,
    ensures
        mutated_sum(arr, v) == mutated_sum(arr, max_val),
    decreases arr.len(),
{
    if arr.len() > 0 {
        assert(forall |i: int| 0 <= i < arr.drop_last().len() ==> arr.drop_last()[i] == arr[i]);
        lemma_mutated_sum_above_max(arr.drop_last(), max_val, v);
    }
}

proof fn lemma_mutated_sum_bounds(arr: Seq<i32>, value: int)
    requires
        0 <= value <= 100_000,
        forall |i: int| 0 <= i < arr.len() ==> 1 <= #[trigger] arr[i] <= 100_000,
    ensures
        0 <= mutated_sum(arr, value) <= arr.len() * 100_000,
    decreases arr.len(),
{
    if arr.len() > 0 {
        assert(forall |i: int| 0 <= i < arr.drop_last().len() ==> #[trigger] arr.drop_last()[i] == arr[i]);
        lemma_mutated_sum_bounds(arr.drop_last(), value);
    }
}

proof fn lemma_mutated_sum_strict(arr: Seq<i32>, idx: int, v1: int, v2: int)
    requires
        0 <= idx < arr.len(),
        v1 < v2 <= arr[idx] as int,
    ensures
        mutated_sum(arr, v1) < mutated_sum(arr, v2),
    decreases arr.len(),
{
    if idx == arr.len() - 1 {
        lemma_mutated_sum_mono(arr.drop_last(), v1, v2);
    } else {
        assert(arr.drop_last()[idx] == arr[idx]);
        lemma_mutated_sum_strict(arr.drop_last(), idx, v1, v2);
    }
}

fn compute_sum(arr: &Vec<i32>, value: i32) -> (result: i32)
    requires
        1 <= arr.len() <= 10_000,
        forall |i: int| 0 <= i < arr.len() ==> 1 <= #[trigger] arr[i] <= 100_000,
        0 <= value <= 100_000,
    ensures
        result as int == mutated_sum(arr@, value as int),
{
    let n = arr.len();
    let mut sum: i32 = 0;
    let mut j: usize = 0;
    while j < n
        invariant
            n == arr.len(),
            1 <= n <= 10_000,
            0 <= j <= n,
            0 <= value <= 100_000,
            forall |i: int| 0 <= i < arr.len() ==> 1 <= #[trigger] arr[i] <= 100_000,
            0 <= sum <= (j as int) * 100_000,
            sum as int == mutated_sum(arr@.take(j as int), value as int),
        decreases n - j,
    {
        proof {
            assert(arr@.take((j + 1) as int).drop_last() =~= arr@.take(j as int));
        }
        if arr[j] <= value {
            sum = sum + arr[j];
        } else {
            sum = sum + value;
        }
        j = j + 1;
    }
    proof {
        assert(arr@.take(n as int) =~= arr@);
    }
    sum
}

impl Solution {
    pub fn find_best_value(arr: Vec<i32>, target: i32) -> (result: i32)
        requires
            1 <= arr.len() <= 10_000,
            forall |i: int| 0 <= i < arr.len() ==> 1 <= #[trigger] arr[i] <= 100_000,
            1 <= target <= 100_000,
        ensures
            result >= 0,
            forall |v: int| #![trigger mutated_sum(arr@, v)] v >= 0 ==> abs_diff(mutated_sum(arr@, result as int), target as int) <= abs_diff(mutated_sum(arr@, v), target as int),
            forall |v: int| #![trigger mutated_sum(arr@, v)] (v >= 0 && abs_diff(mutated_sum(arr@, v), target as int) == abs_diff(mutated_sum(arr@, result as int), target as int)) ==> result as int <= v,
    {
        let n = arr.len();
        let mut max_val: i32 = arr[0];
        let mut i: usize = 1;
        let ghost mut max_idx: int = 0;
        while i < n
            invariant
                n == arr.len(),
                1 <= n <= 10_000,
                1 <= i <= n,
                forall |k: int| 0 <= k < arr.len() ==> 1 <= #[trigger] arr[k] <= 100_000,
                0 <= max_idx < i,
                max_val == arr[max_idx],
                forall |k: int| 0 <= k < i ==> arr[k] <= max_val,
            decreases n - i,
        {
            if arr[i] > max_val {
                max_val = arr[i];
                proof { max_idx = i as int; }
            }
            i = i + 1;
        }
        let total_sum = compute_sum(&arr, max_val);
        if total_sum <= target {
            proof {
                assert forall |v: int| #![trigger mutated_sum(arr@, v)] v >= 0 implies
                    abs_diff(mutated_sum(arr@, max_val as int), target as int) <= abs_diff(mutated_sum(arr@, v), target as int)
                    && (abs_diff(mutated_sum(arr@, v), target as int) == abs_diff(mutated_sum(arr@, max_val as int), target as int) ==> max_val as int <= v) by {
                    if v < max_val as int {
                        lemma_mutated_sum_strict(arr@, max_idx, v, max_val as int);
                    } else {
                        lemma_mutated_sum_above_max(arr@, max_val as int, v);
                    }
                }
            }
            return max_val;
        }
        let mut lo: i32 = 0;
        let mut hi: i32 = max_val;
        while lo < hi
            invariant
                1 <= arr.len() <= 10_000,
                forall |k: int| 0 <= k < arr.len() ==> 1 <= #[trigger] arr[k] <= 100_000,
                1 <= target <= 100_000,
                0 <= max_idx < arr.len(),
                max_val == arr[max_idx],
                0 <= lo <= hi <= max_val <= 100_000,
                mutated_sum(arr@, hi as int) >= target as int,
                lo == 0 || mutated_sum(arr@, lo - 1) < target as int,
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let sum_mid = compute_sum(&arr, mid);
            if sum_mid >= target {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        proof {
            lemma_mutated_sum_zero(arr@);
            assert(lo >= 1);
        }
        let sum_lo = compute_sum(&arr, lo);
        let sum_prev = compute_sum(&arr, lo - 1);
        proof {
            lemma_mutated_sum_bounds(arr@, lo as int);
            lemma_mutated_sum_bounds(arr@, (lo - 1) as int);
            let res: int = if sum_lo - target < target - sum_prev { lo as int } else { (lo - 1) as int };
            assert forall |v: int| #![trigger mutated_sum(arr@, v)] v >= 0 implies
                abs_diff(mutated_sum(arr@, res), target as int) <= abs_diff(mutated_sum(arr@, v), target as int)
                && (abs_diff(mutated_sum(arr@, v), target as int) == abs_diff(mutated_sum(arr@, res), target as int) ==> res <= v) by {
                if v < lo - 1 {
                    lemma_mutated_sum_strict(arr@, max_idx, v, lo - 1);
                } else if v == lo - 1 {
                } else {
                    lemma_mutated_sum_mono(arr@, lo as int, v);
                }
            }
        }
        if sum_lo - target < target - sum_prev {
            lo
        } else {
            lo - 1
        }
    }
}

}
