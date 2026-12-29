use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn best(a: int, b: int) -> int {
    if a >= b { a } else { b }
}

pub open spec fn best3(a: int, b: int, c: int) -> int {
    best(a, best(b, c))
}

pub open spec fn interval_ops(nums: Seq<i32>, l: int, r: int, target: int) -> int
    decreases if l <= r { r - l + 1 } else { 0 },
{
    if l >= r {
        0
    } else {
        let a = if l + 1 <= r && (nums[l] as int + nums[l + 1] as int == target) {
            1 + interval_ops(nums, l + 2, r, target)
        } else {
            0
        };
        let b = if nums[l] as int + nums[r] as int == target {
            1 + interval_ops(nums, l + 1, r - 1, target)
        } else {
            0
        };
        let c = if l <= r - 1 && (nums[r - 1] as int + nums[r] as int == target) {
            1 + interval_ops(nums, l, r - 2, target)
        } else {
            0
        };
        best3(a, b, c)
    }
}

pub open spec fn max_operations_spec(nums: Seq<i32>) -> int {
    let n = nums.len() as int;
    let s1 = nums[0] as int + nums[1] as int;
    let s2 = nums[0] as int + nums[n - 1] as int;
    let s3 = nums[n - 2] as int + nums[n - 1] as int;
    best3(
        1 + interval_ops(nums, 2, n - 1, s1),
        1 + interval_ops(nums, 1, n - 2, s2),
        1 + interval_ops(nums, 0, n - 3, s3),
    )
}

fn best_exec(a: i32, b: i32) -> (result: i32)
    ensures result as int == best(a as int, b as int),
{
    if a >= b { a } else { b }
}

fn best3_exec(a: i32, b: i32, c: i32) -> (result: i32)
    ensures result as int == best3(a as int, b as int, c as int),
{
    best_exec(a, best_exec(b, c))
}

fn solve_fixed(nums: &Vec<i32>, target: i32) -> (dp: Vec<i32>)
    requires
        2 <= nums.len() <= 2000,
        forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1000,
    ensures
        dp.len() == nums.len() * nums.len(),
        forall |l: int, r: int| 0 <= l <= r < nums.len() ==>
            #[trigger] dp[l * nums.len() as int + r] == interval_ops(nums@, l, r, target as int)
            && 0 <= dp[l * nums.len() as int + r] <= r - l + 1,
{
    let n = nums.len();
    proof {
        assert(n * n <= 4_000_000) by (nonlinear_arith)
            requires 2 <= n <= 2000;
    }
    let nn: usize = n * n;
    let mut dp: Vec<i32> = Vec::new();
    let mut idx: usize = 0;
    while idx < nn
        invariant
            0 <= idx <= nn,
            nn == n * n,
            dp.len() == idx,
            forall |k: int| 0 <= k < idx ==> dp[k] == 0,
        decreases nn - idx,
    {
        dp.push(0);
        idx += 1;
    }
    proof {
        assert forall |ll: int, rr: int| 0 <= ll <= rr < n && rr - ll + 1 < 2
        implies
            #[trigger] dp[ll * n as int + rr] == interval_ops(nums@, ll, rr, target as int)
            && 0 <= dp[ll * n as int + rr] <= rr - ll + 1
        by {
            assert(0 <= ll * n as int + rr < n * n) by (nonlinear_arith)
                requires 0 <= ll < n, 0 <= rr < n;
        }
    }
    let mut len: usize = 2;
    while len <= n
        invariant
            n == nums.len(),
            2 <= n <= 2000,
            forall |i: int| 0 <= i < n ==> 1 <= #[trigger] nums[i] <= 1000,
            dp.len() == n * n,
            2 <= len <= n + 1,
            forall |ll: int, rr: int| 0 <= ll <= rr < n && rr - ll + 1 < len ==>
                #[trigger] dp[ll * n as int + rr] == interval_ops(nums@, ll, rr, target as int)
                && 0 <= dp[ll * n as int + rr] <= rr - ll + 1,
        decreases n + 1 - len,
    {
        let bound: usize = n - len;
        let mut l: usize = 0;
        while l <= bound
            invariant
                n == nums.len(),
                2 <= n <= 2000,
                forall |i: int| 0 <= i < n ==> 1 <= #[trigger] nums[i] <= 1000,
                dp.len() == n * n,
                2 <= len <= n,
                bound == n - len,
                0 <= l <= bound + 1,
                forall |ll: int, rr: int| 0 <= ll <= rr < n && (rr - ll + 1 < len || (rr - ll + 1 == len && ll < l)) ==>
                    #[trigger] dp[ll * n as int + rr] == interval_ops(nums@, ll, rr, target as int)
                    && 0 <= dp[ll * n as int + rr] <= rr - ll + 1,
            decreases bound + 1 - l,
        {
            let r = l + len - 1;
            proof {
                assert(l * n <= l * n + r && l * n + r < n * n && n * n <= 4_000_000) by (nonlinear_arith)
                    requires 0 <= l < n, 0 <= r < n, 2 <= n <= 2000;
                if len > 3 {
                    assert((l + 2) * n <= (l + 2) * n + r && (l + 2) * n + r < n * n) by (nonlinear_arith)
                        requires 0 <= l + 2 < n, 0 <= r < n, 2 <= n <= 2000;
                    assert((l + 1) * n <= (l + 1) * n + (r - 1) && (l + 1) * n + (r - 1) < n * n) by (nonlinear_arith)
                        requires 0 <= l + 1 < n, 0 <= r - 1 < n, 2 <= n <= 2000;
                    assert(l * n <= l * n + (r - 2) && l * n + (r - 2) < n * n) by (nonlinear_arith)
                        requires 0 <= l < n, 0 <= r - 2 < n, 2 <= n <= 2000;
                    assert(dp[(l + 2) * n as int + r as int] == interval_ops(nums@, l as int + 2, r as int, target as int));
                    assert(dp[(l + 1) * n as int + (r - 1) as int] == interval_ops(nums@, l as int + 1, r as int - 1, target as int));
                    assert(dp[l as int * n as int + (r - 2) as int] == interval_ops(nums@, l as int, r as int - 2, target as int));
                }
            }
            let mut a: i32 = 0;
            if nums[l] + nums[l + 1] == target {
                let child: i32;
                if len > 3 {
                    child = dp[(l + 2) * n + r];
                } else {
                    child = 0;
                }
                a = 1 + child;
            }
            let mut b: i32 = 0;
            if nums[l] + nums[r] == target {
                let child: i32;
                if len > 3 {
                    child = dp[(l + 1) * n + (r - 1)];
                } else {
                    child = 0;
                }
                b = 1 + child;
            }
            let mut c: i32 = 0;
            if nums[r - 1] + nums[r] == target {
                let child: i32;
                if len > 3 {
                    child = dp[l * n + (r - 2)];
                } else {
                    child = 0;
                }
                c = 1 + child;
            }
            let val = best3_exec(a, b, c);
            proof {
                if len <= 3 {
                    assert(interval_ops(nums@, l as int + 2, r as int, target as int) == 0);
                    assert(interval_ops(nums@, l as int + 1, r as int - 1, target as int) == 0);
                    assert(interval_ops(nums@, l as int, r as int - 2, target as int) == 0);
                }
                assert(val as int == interval_ops(nums@, l as int, r as int, target as int));
                assert(0 <= val <= r - l + 1);
            }
            let ghost old_dp = dp@;
            dp.set(l * n + r, val);
            proof {
                assert forall |ll: int, rr: int|
                    0 <= ll <= rr < n && (rr - ll + 1 < len || (rr - ll + 1 == len && ll < l + 1))
                implies
                    #[trigger] dp[ll * n as int + rr] == interval_ops(nums@, ll, rr, target as int)
                    && 0 <= dp[ll * n as int + rr] <= rr - ll + 1
                by {
                    if ll == l as int && rr == r as int {
                        assert(dp[ll * n as int + rr] == val);
                    } else {
                        assert(0 <= ll * n as int + rr < n * n) by (nonlinear_arith)
                            requires 0 <= ll < n, 0 <= rr < n;
                        assert(ll * n as int + rr != l as int * n as int + r as int) by (nonlinear_arith)
                            requires
                                0 <= ll < n,
                                0 <= rr < n,
                                0 <= l < n,
                                0 <= r < n,
                                ll != l as int || rr != r as int;
                        assert(dp[ll * n as int + rr] == old_dp[ll * n as int + rr]);
                    }
                }
            }
            l += 1;
        }
        len += 1;
    }
    dp
}

impl Solution {
    pub fn max_operations(nums: Vec<i32>) -> (result: i32)
        requires
            2 <= nums.len() <= 2000,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1000,
        ensures
            result as int == max_operations_spec(nums@),
    {
        let n = nums.len();
        if n <= 3 {
            return 1;
        }
        let s1 = nums[0] + nums[1];
        let s2 = nums[0] + nums[n - 1];
        let s3 = nums[n - 2] + nums[n - 1];
        let dp1 = solve_fixed(&nums, s1);
        let dp2 = solve_fixed(&nums, s2);
        let dp3 = solve_fixed(&nums, s3);
        proof {
            assert(2 * n + (n - 1) < n * n) by (nonlinear_arith) requires n >= 4;
            assert(1 * n + (n - 2) < n * n) by (nonlinear_arith) requires n >= 4;
            assert(0 * n + (n - 3) < n * n) by (nonlinear_arith) requires n >= 4;
            assert(dp1[2 * n as int + (n - 1) as int] == interval_ops(nums@, 2, n as int - 1, s1 as int));
            assert(dp2[1 * n as int + (n - 2) as int] == interval_ops(nums@, 1, n as int - 2, s2 as int));
            assert(dp3[0 * n as int + (n - 3) as int] == interval_ops(nums@, 0, n as int - 3, s3 as int));
        }
        let a = 1 + dp1[2 * n + (n - 1)];
        let b = 1 + dp2[1 * n + (n - 2)];
        let c = 1 + dp3[0 * n + (n - 3)];
        let ans = best3_exec(a, b, c);
        ans
    }
}

}
