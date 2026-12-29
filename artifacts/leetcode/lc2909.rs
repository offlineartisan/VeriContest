use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn is_mountain_triplet(nums: Seq<i32>, i: int, j: int, k: int) -> bool {
        &&& 0 <= i < j < k < nums.len()
        &&& nums[i] < nums[j]
        &&& nums[k] < nums[j]
    }

    pub open spec fn triplet_sum(nums: Seq<i32>, i: int, j: int, k: int) -> int {
        nums[i] as int + nums[j] as int + nums[k] as int
    }

    pub fn minimum_sum(nums: Vec<i32>) -> (result: i32)
        requires
            3 <= nums.len() <= 100000,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100000000,
        ensures
            result == -1 ==> forall |i: int, j: int, k: int|
                !Self::is_mountain_triplet(nums@, i, j, k),
            result != -1 ==> exists |i: int, j: int, k: int|
                Self::is_mountain_triplet(nums@, i, j, k)
                && result as int == Self::triplet_sum(nums@, i, j, k),
            result != -1 ==> forall |i: int, j: int, k: int|
                Self::is_mountain_triplet(nums@, i, j, k)
                ==> result as int <= Self::triplet_sum(nums@, i, j, k),
    {
        let n = nums.len();

        let mut left_idx: Vec<usize> = Vec::new();
        left_idx.push(0);
        let mut p: usize = 1;
        while p < n
            invariant
                3 <= n <= 100000,
                n == nums.len(),
                1 <= p <= n,
                left_idx@.len() == p as int,
                forall |a: int| 0 <= a < p as int ==> 0 <= #[trigger] left_idx@[a] && left_idx@[a] <= a,
                forall |a: int, x: int| #![trigger left_idx@[a], nums@[x]] 0 <= x <= a < p as int ==>
                    nums@[left_idx@[a] as int] <= nums@[x],
            decreases n - p,
        {
            let mut best = left_idx[p - 1];
            if nums[p] < nums[best] {
                best = p;
            }
            left_idx.push(best);
            p += 1;
        }

        let mut right_idx: Vec<usize> = Vec::new();
        let mut q: usize = 0;
        while q < n
            invariant
                3 <= n <= 100000,
                n == nums.len(),
                0 <= q <= n,
                right_idx@.len() == q as int,
                forall |a: int| 0 <= a < q as int ==> right_idx@[a] == a as usize,
            decreases n - q,
        {
            right_idx.push(q);
            q += 1;
        }

        let mut q: usize = n - 1;
        while q > 0
            invariant
                3 <= n <= 100000,
                n == nums.len(),
                0 <= q < n,
                right_idx@.len() == n as int,
                forall |a: int| q as int <= a < n as int ==> a <= #[trigger] right_idx@[a] && right_idx@[a] < n,
                forall |a: int, x: int| #![trigger right_idx@[a], nums@[x]] q as int <= a <= x < n as int ==>
                    nums@[right_idx@[a] as int] <= nums@[x],
            decreases q,
        {
            let prev = q - 1;
            let mut best = right_idx[q];
            if nums[prev] <= nums[best] {
                best = prev;
            }
            right_idx.set(prev, best);
            q -= 1;
        }

        let mut best_sum: i32 = 300000001;
        let ghost mut best_i: int = 0;
        let ghost mut best_j: int = 0;
        let ghost mut best_k: int = 0;
        let mut j: usize = 1;
        while j + 1 < n
            invariant
                3 <= n <= 100000,
                n == nums.len(),
                forall |i: int| 0 <= i < n as int ==> 1 <= #[trigger] nums[i] <= 100000000,
                left_idx@.len() == n as int,
                right_idx@.len() == n as int,
                forall |a: int| 0 <= a < n as int ==> 0 <= #[trigger] left_idx@[a] && left_idx@[a] <= a,
                forall |a: int, x: int| #![trigger left_idx@[a], nums@[x]] 0 <= x <= a < n as int ==>
                    nums@[left_idx@[a] as int] <= nums@[x],
                forall |a: int| 0 <= a < n as int ==> a <= #[trigger] right_idx@[a] && right_idx@[a] < n,
                forall |a: int, x: int| #![trigger right_idx@[a], nums@[x]] 0 <= a <= x < n as int ==>
                    nums@[right_idx@[a] as int] <= nums@[x],
                1 <= j <= n - 1,
                best_sum <= 300000001,
                best_sum < 300000001 ==> (
                    Self::is_mountain_triplet(nums@, best_i, best_j, best_k)
                    && best_sum as int == Self::triplet_sum(nums@, best_i, best_j, best_k)
                ),
                forall |a: int, b: int, c: int|
                    Self::is_mountain_triplet(nums@, a, b, c) && b < j as int
                    ==> best_sum as int <= Self::triplet_sum(nums@, a, b, c),
            decreases n - 1 - j,
        {
            let left = left_idx[j - 1];
            let right = right_idx[j + 1];
            if nums[left] < nums[j] && nums[right] < nums[j] {
                let candidate = nums[left] + nums[j] + nums[right];
                if candidate < best_sum {
                    best_sum = candidate;
                    proof {
                        best_i = left as int;
                        best_j = j as int;
                        best_k = right as int;
                    }
                }
            }
            proof {
                assert forall |a: int, b: int, c: int|
                    Self::is_mountain_triplet(nums@, a, b, c) && b <= j as int
                    implies best_sum as int <= Self::triplet_sum(nums@, a, b, c)
                by {
                    if b == j as int {
                        assert(nums@[left as int] <= nums@[a]);
                        assert(nums@[right as int] <= nums@[c]);
                    }
                }
            }
            j += 1;
        }

        if best_sum == 300000001 {
            proof {
                assert forall |a: int, b: int, c: int| !Self::is_mountain_triplet(nums@, a, b, c) by {
                    if Self::is_mountain_triplet(nums@, a, b, c) {
                        assert(best_sum as int <= Self::triplet_sum(nums@, a, b, c));
                        assert(nums@[a] <= 100000000 && nums@[b] <= 100000000 && nums@[c] <= 100000000);
                    }
                }
            }
            -1
        } else {
            proof {
                assert(Self::is_mountain_triplet(nums@, best_i, best_j, best_k)
                    && best_sum as int == Self::triplet_sum(nums@, best_i, best_j, best_k));
            }
            best_sum
        }
    }
}

}
