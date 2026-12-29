use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn is_valid_pair(nums: Seq<i32>, k: int, i: int, j: int) -> bool {
    0 <= i < j < nums.len()
    && nums[i] == nums[j]
    && (i * j) % k == 0
}

pub open spec fn count_inner(nums: Seq<i32>, k: int, i: int, j: int) -> int
    decreases j - i - 1,
{
    if j <= i + 1 {
        0
    } else {
        count_inner(nums, k, i, j - 1)
            + if is_valid_pair(nums, k, i, j - 1) { 1int } else { 0int }
    }
}

pub open spec fn count_all(nums: Seq<i32>, k: int, i: int) -> int
    decreases nums.len() - i,
{
    if i >= nums.len() {
        0
    } else {
        count_all(nums, k, i + 1) + count_inner(nums, k, i, nums.len() as int)
    }
}

impl Solution {
    pub fn count_pairs(nums: Vec<i32>, k: i32) -> (res: i32)
        requires
            1 <= nums.len() <= 100,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100,
            1 <= k <= 100,
        ensures
            res as int == count_all(nums@, k as int, 0),
    {
        let n = nums.len();
        let mut count: i64 = 0;
        let mut i: usize = 0;

        while i < n
            invariant
                n == nums.len(),
                1 <= n <= 100,
                1 <= k <= 100,
                0 <= i <= n,
                0 <= count <= (i as int) * 100,
                count as int + count_all(nums@, k as int, i as int) == count_all(nums@, k as int, 0),
            decreases n - i,
        {
            let ghost count_start: i64 = count;
            let mut j: usize = i + 1;

            while j < n
                invariant
                    n == nums.len(),
                    1 <= n <= 100,
                    1 <= k <= 100,
                    0 <= i < n,
                    i + 1 <= j <= n,
                    0 <= count_start <= (i as int) * 100,
                    count_start <= count <= count_start + (j - i - 1),
                    count as int == count_start as int + count_inner(nums@, k as int, i as int, j as int),
                decreases n - j,
            {
                proof {
                    assert(0 <= (i as int) * (j as int) < 10_000) by(nonlinear_arith)
                        requires 0 <= i < 100, 0 <= j < 100;
                    assert(((i * j) as i32) as int == (i as int) * (j as int));
                    assert((((i * j) as i32) % k) as int == ((i as int) * (j as int)) % (k as int));
                }
                if nums[i] == nums[j] && ((i * j) as i32) % k == 0 {
                    count = count + 1;
                }
                j += 1;
            }
            proof {
                assert(count as int == count_start as int + count_inner(nums@, k as int, i as int, n as int));
            }
            i += 1;
        }

        count as i32
    }
}

}
