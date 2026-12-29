use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn abs_diff(a: int, b: int) -> int {
        if a >= b { a - b } else { b - a }
    }

    pub open spec fn move_cost(nums: Seq<i32>, cost: Seq<i32>, target: int, n: int) -> int
        recommends
            nums.len() == cost.len(),
            0 <= n && n <= nums.len(),
        decreases n,
    {
        if n <= 0 {
            0
        } else {
            Self::move_cost(nums, cost, target, n - 1)
                + Self::abs_diff(nums[n - 1] as int, target) * cost[n - 1] as int
        }
    }

    pub open spec fn total_weight(cost: Seq<i32>, n: int) -> int
        recommends
            0 <= n && n <= cost.len(),
        decreases n,
    {
        if n <= 0 {
            0
        } else {
            Self::total_weight(cost, n - 1) + cost[n - 1] as int
        }
    }

    pub open spec fn bucket_weight(nums: Seq<i32>, cost: Seq<i32>, value: int, n: int) -> int
        recommends
            nums.len() == cost.len(),
            0 <= n && n <= nums.len(),
        decreases n,
    {
        if n <= 0 {
            0
        } else {
            Self::bucket_weight(nums, cost, value, n - 1)
                + if nums[n - 1] as int == value { cost[n - 1] as int } else { 0 }
        }
    }

    pub open spec fn prefix_weight(nums: Seq<i32>, cost: Seq<i32>, target: int, n: int) -> int
        recommends
            nums.len() == cost.len(),
            0 <= n && n <= nums.len(),
        decreases n,
    {
        if n <= 0 {
            0
        } else {
            Self::prefix_weight(nums, cost, target, n - 1)
                + if nums[n - 1] as int <= target { cost[n - 1] as int } else { 0 }
        }
    }

    proof fn lemma_prefix_weight_base(nums: Seq<i32>, cost: Seq<i32>, n: int)
        requires
            0 <= n <= nums.len(),
            nums.len() == cost.len(),
            forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] && nums[i] <= 1_000_000,
        ensures
            Self::prefix_weight(nums, cost, 1, n) == Self::bucket_weight(nums, cost, 1, n),
        decreases n,
    {
        if n > 0 {
            Self::lemma_prefix_weight_base(nums, cost, n - 1);
        }
    }

    proof fn lemma_prefix_weight_step(nums: Seq<i32>, cost: Seq<i32>, target: int, n: int)
        requires
            0 <= n <= nums.len(),
            nums.len() == cost.len(),
        ensures
            Self::prefix_weight(nums, cost, target + 1, n)
                == Self::prefix_weight(nums, cost, target, n) + Self::bucket_weight(nums, cost, target + 1, n),
        decreases n,
    {
        if n > 0 {
            Self::lemma_prefix_weight_step(nums, cost, target, n - 1);
        }
    }

    proof fn lemma_move_cost_step(nums: Seq<i32>, cost: Seq<i32>, target: int, n: int)
        requires
            0 <= n <= nums.len(),
            nums.len() == cost.len(),
        ensures
            Self::move_cost(nums, cost, target + 1, n)
                == Self::move_cost(nums, cost, target, n)
                    + Self::prefix_weight(nums, cost, target, n)
                    - (Self::total_weight(cost, n) - Self::prefix_weight(nums, cost, target, n)),
        decreases n,
    {
        if n > 0 {
            Self::lemma_move_cost_step(nums, cost, target, n - 1);
            let x = nums[n - 1] as int;
            let c = cost[n - 1] as int;
            let d0 = Self::abs_diff(x, target);
            let d1 = Self::abs_diff(x, target + 1);
            if x <= target {
                assert(d1 == d0 + 1);
                assert(d1 * c == d0 * c + c) by (nonlinear_arith)
                    requires d1 == d0 + 1;
            } else {
                assert(d1 == d0 - 1);
                assert(d1 * c == d0 * c - c) by (nonlinear_arith)
                    requires d1 == d0 - 1;
            }
        }
    }

    proof fn lemma_bounds(nums: Seq<i32>, cost: Seq<i32>, target: int, n: int)
        requires
            0 <= n <= nums.len(),
            nums.len() == cost.len(),
            1 <= target <= 1_000_000,
            forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] && nums[i] <= 1_000_000,
            forall|i: int| 0 <= i < cost.len() ==> 1 <= #[trigger] cost[i] && cost[i] <= 1_000_000,
        ensures
            0 <= Self::prefix_weight(nums, cost, target, n) <= Self::total_weight(cost, n),
            0 <= Self::total_weight(cost, n) <= n * 1_000_000,
            0 <= Self::move_cost(nums, cost, target, n) <= n * 1_000_000_000_000,
        decreases n,
    {
        if n > 0 {
            Self::lemma_bounds(nums, cost, target, n - 1);
            assert(0 <= Self::abs_diff(nums[n - 1] as int, target) <= 1_000_000);
            assert(Self::abs_diff(nums[n - 1] as int, target) * cost[n - 1] as int <= 1_000_000_000_000) by (nonlinear_arith)
                requires
                    0 <= Self::abs_diff(nums[n - 1] as int, target) <= 1_000_000,
                    1 <= cost[n - 1] as int <= 1_000_000;
        }
    }

    pub fn min_cost(nums: Vec<i32>, cost: Vec<i32>) -> (result: i64)
        requires
            1 <= nums.len() && nums.len() <= 100_000,
            nums.len() == cost.len(),
            forall|i: int| 0 <= i && i < nums.len() ==> 1 <= nums[i] && nums[i] <= 1_000_000,
            forall|i: int| 0 <= i && i < cost.len() ==> 1 <= cost[i] && cost[i] <= 1_000_000,
            exists|target: int| 1 <= target && target <= 1_000_000
                && #[trigger] Self::move_cost(nums@, cost@, target, nums.len() as int) <= 9007199254740991,
        ensures
            result >= 0,
            forall|target: int| 1 <= target && target <= 1_000_000 ==> result as int <= #[trigger] Self::move_cost(nums@, cost@, target, nums.len() as int),
            exists|target: int| 1 <= target && target <= 1_000_000 && result as int == Self::move_cost(nums@, cost@, target, nums.len() as int),
    {
        let max_value: usize = 1_000_000;
        let n = nums.len();
        let mut weights: Vec<i64> = Vec::new();
        let mut zeroes: usize = 0;

        while zeroes < max_value + 1
            invariant
                max_value == 1_000_000,
                0 <= zeroes <= max_value + 1,
                weights@.len() == zeroes as int,
                forall|v: int| 0 <= v < zeroes as int ==> weights@[v] == 0,
            decreases max_value + 1 - zeroes,
        {
            weights.push(0);
            zeroes = zeroes + 1;
        }

        let mut total_weight: i64 = 0;
        let mut current: i64 = 0;
        let mut i: usize = 0;
        while i < n
            invariant
                max_value == 1_000_000,
                1 <= n <= 100_000,
                n == nums.len(),
                nums.len() == cost.len(),
                forall|k: int| 0 <= k < n ==> 1 <= #[trigger] nums[k] && nums[k] <= 1_000_000,
                forall|k: int| 0 <= k < n ==> 1 <= #[trigger] cost[k] && cost[k] <= 1_000_000,
                0 <= i <= n,
                weights@.len() == max_value + 1,
                0 <= total_weight <= (i as i64) * 1_000_000,
                total_weight as int == Self::total_weight(cost@, i as int),
                0 <= current <= (i as i64) * 1_000_000_000_000,
                current as int == Self::move_cost(nums@, cost@, 1, i as int),
                forall|v: int| 0 <= v <= max_value as int ==> 0 <= #[trigger] weights@[v] && weights@[v] <= total_weight,
                forall|v: int| 0 <= v <= max_value as int ==>
                    weights@[v] as int == Self::bucket_weight(nums@, cost@, v, i as int),
            decreases n - i,
        {
            let value = nums[i] as usize;
            let c = cost[i] as i64;
            proof {
                assert(0 <= (nums[i as int] as i64 - 1) * c <= 1_000_000_000_000) by (nonlinear_arith)
                    requires
                        1 <= nums[i as int] <= 1_000_000,
                        c == cost[i as int] as i64,
                        1 <= c <= 1_000_000;
            }
            weights.set(value, weights[value] + c);
            total_weight = total_weight + c;
            current = current + (nums[i] as i64 - 1) * c;
            i = i + 1;
        }

        let mut target: usize = 1;
        let mut prefix: i64 = weights[1];
        let mut best: i64 = current;
        let ghost mut best_target: int = 1;
        proof {
            Self::lemma_prefix_weight_base(nums@, cost@, n as int);
            Self::lemma_bounds(nums@, cost@, 1, n as int);
        }
        while target < max_value
            invariant
                max_value == 1_000_000,
                1 <= n <= 100_000,
                n == nums.len(),
                nums.len() == cost.len(),
                forall|k: int| 0 <= k < n ==> 1 <= #[trigger] nums[k] && nums[k] <= 1_000_000,
                forall|k: int| 0 <= k < n ==> 1 <= #[trigger] cost[k] && cost[k] <= 1_000_000,
                weights@.len() == max_value + 1,
                forall|v: int| 0 <= v <= max_value as int ==>
                    weights@[v] as int == Self::bucket_weight(nums@, cost@, v, n as int),
                0 <= total_weight <= (n as i64) * 1_000_000,
                total_weight as int == Self::total_weight(cost@, n as int),
                1 <= target <= max_value,
                0 <= prefix <= total_weight,
                prefix as int == Self::prefix_weight(nums@, cost@, target as int, n as int),
                0 <= current <= (n as i64) * 1_000_000_000_000,
                current as int == Self::move_cost(nums@, cost@, target as int, n as int),
                1 <= best_target <= target as int,
                best >= 0,
                best as int == Self::move_cost(nums@, cost@, best_target, n as int),
                forall|t: int| 1 <= t <= target as int ==> best as int <= #[trigger] Self::move_cost(nums@, cost@, t, n as int),
            decreases max_value - target,
        {
            proof {
                Self::lemma_move_cost_step(nums@, cost@, target as int, n as int);
                Self::lemma_prefix_weight_step(nums@, cost@, target as int, n as int);
                Self::lemma_bounds(nums@, cost@, (target + 1) as int, n as int);
            }
            let delta = prefix - (total_weight - prefix);
            current = current + delta;
            target = target + 1;
            prefix = prefix + weights[target];
            if current < best {
                best = current;
                proof {
                    best_target = target as int;
                }
            }
        }

        proof {
            assert(1 <= best_target <= 1_000_000 && best as int == Self::move_cost(nums@, cost@, best_target, nums.len() as int));
        }

        best
    }
}

}
