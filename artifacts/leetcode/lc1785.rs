use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn seq_sum(s: Seq<i32>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        seq_sum(s.subrange(0, s.len() - 1)) + s[s.len() - 1] as int
    }
}

pub open spec fn abs_int(x: int) -> int {
    if x >= 0 { x } else { -x }
}

pub open spec fn min_elements_spec(diff: int, limit: int) -> int {
    (diff + limit - 1) / limit
}

impl Solution {
    pub fn min_elements(nums: Vec<i32>, limit: i32, goal: i32) -> (result: i32)
        requires
            1 <= nums@.len() <= 100_000,
            1 <= limit <= 1_000_000,
            forall |i: int| 0 <= i < nums@.len() ==> -limit <= (#[trigger] nums@[i]) && nums@[i] <= limit,
            -1_000_000_000 <= goal <= 1_000_000_000,
            min_elements_spec(abs_int(seq_sum(nums@) - goal as int), limit as int) <= i32::MAX as int,
        ensures
            result as int == min_elements_spec(abs_int(seq_sum(nums@) - goal as int), limit as int),
    {
        let n = nums.len();
        let mut sum: i64 = 0;
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == nums@.len(),
                1 <= n <= 100_000,
                1 <= limit <= 1_000_000,
                forall |k: int| 0 <= k < nums@.len() ==> -limit <= (#[trigger] nums@[k]) && nums@[k] <= limit,
                -(i as int) * (limit as int) <= sum as int <= (i as int) * (limit as int),
                sum as int == seq_sum(nums@.subrange(0, i as int)),
            decreases n - i,
        {
            proof {
                let ii = i as int;
                let lim = limit as int;
                assert(-100_000 * 1_000_000 <= -ii * lim
                    && ii * lim <= 100_000 * 1_000_000
                    && (ii + 1) * lim == ii * lim + lim
                    && -(ii + 1) * lim == -ii * lim - lim) by (nonlinear_arith)
                    requires
                        0 <= ii < 100_000,
                        1 <= lim <= 1_000_000;
                assert(nums@.subrange(0, ii + 1).subrange(0, ii) =~= nums@.subrange(0, ii));
            }
            sum = sum + nums[i] as i64;
            i = i + 1;
        }
        proof {
            assert(nums@.subrange(0, n as int) =~= nums@);
            let nn = n as int;
            let lim = limit as int;
            assert(-100_000 * 1_000_000 <= -nn * lim && nn * lim <= 100_000 * 1_000_000) by (nonlinear_arith)
                requires
                    1 <= nn <= 100_000,
                    1 <= lim <= 1_000_000;
        }
        let diff: i64 = if sum >= goal as i64 { sum - goal as i64 } else { goal as i64 - sum };
        let result: i64 = (diff + limit as i64 - 1) / limit as i64;
        result as i32
    }
}

}
