use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn product_of_range(nums: Seq<i32>, start: int, end: int) -> int
        decreases end - start
    {
        if start >= end {
            1
        } else {
            nums[start] as int * Self::product_of_range(nums, start + 1, end)
        }
    }

    proof fn lemma_product_append(nums: Seq<i32>, start: int, end: int)
        requires
            0 <= start <= end < nums.len(),
        ensures
            Self::product_of_range(nums, start, end + 1)
                == Self::product_of_range(nums, start, end) * nums[end] as int,
        decreases end - start,
    {
        if start < end {
            Self::lemma_product_append(nums, start + 1, end);
            assert(nums[start] as int * (Self::product_of_range(nums, start + 1, end) * nums[end] as int)
                == (nums[start] as int * Self::product_of_range(nums, start + 1, end)) * nums[end] as int)
                by(nonlinear_arith);
        } else {
            assert(Self::product_of_range(nums, end + 1, end + 1) == 1);
            assert(Self::product_of_range(nums, end, end) == 1);
        }
    }

    pub fn product_except_self(nums: Vec<i32>) -> (res: Vec<i32>)
        requires 
            2 <= nums.len() <= 100_000, 
            forall |i: int| 0 <= i < nums.len() ==> -30 <= #[trigger] nums[i] <= 30, 
            forall |i: int| 0 <= i < nums.len() ==> 
                i32::MIN <= #[trigger] Self::product_of_range(nums@, 0, i) * 
                Self::product_of_range(nums@, i + 1, nums@.len() as int) <= i32::MAX,
            forall |i: int| 0 <= i <= nums.len() ==> 
                i32::MIN <= #[trigger] Self::product_of_range(nums@, 0, i) <= i32::MAX,
            forall |i: int| 0 <= i <= nums.len() ==> 
                i32::MIN <= #[trigger] Self::product_of_range(nums@, i, nums@.len() as int) <= i32::MAX,
        ensures
            res.len() == nums.len(),
            forall |i: int| 0 <= i < res.len() ==> 
                res[i] as int == Self::product_of_range(nums@, 0, i) * 
                Self::product_of_range(nums@, i + 1, nums@.len() as int)
    {
        let n = nums.len();
        
        let mut pre = Vec::with_capacity(n);
        for i in 0..n 
            invariant
                n == nums.len(),
                pre.len() == i,
                forall |k: int| 0 <= k < i ==> #[trigger] pre[k] == nums[k],
        {
            pre.push(nums[i]);
        }
        
        let mut suf = Vec::with_capacity(n);
        for i in 0..n 
            invariant
                n == nums.len(),
                suf.len() == i,
                forall |k: int| 0 <= k < i ==> #[trigger] suf[k] == nums[k],
        {
            suf.push(nums[i]);
        }

        proof {
            assert(Self::product_of_range(nums@, 1, 1) == 1);
            assert(pre[0] as int == Self::product_of_range(nums@, 0, 1));
            assert(Self::product_of_range(nums@, n as int, n as int) == 1);
            assert(suf[n as int - 1] as int == Self::product_of_range(nums@, n as int - 1, n as int));
        }

        for i in 1..n 
            invariant
                n == nums.len(),
                2 <= n <= 100_000,
                pre.len() == n,
                suf.len() == n,
                forall |k: int| 0 <= k <= nums.len() ==>
                    i32::MIN <= #[trigger] Self::product_of_range(nums@, 0, k) <= i32::MAX,
                forall |k: int| 0 <= k <= nums.len() ==>
                    i32::MIN <= #[trigger] Self::product_of_range(nums@, k, nums@.len() as int) <= i32::MAX,
                forall |k: int| 0 <= k < i ==> #[trigger] pre[k] as int == Self::product_of_range(nums@, 0, k + 1),
                forall |k: int| i <= k < n ==> #[trigger] pre[k] == nums[k],
                forall |k: int| n - i <= k < n ==> #[trigger] suf[k] as int == Self::product_of_range(nums@, k, n as int),
                forall |k: int| 0 <= k < n - i ==> #[trigger] suf[k] == nums[k],
        {
            proof {
                Self::lemma_product_append(nums@, 0, i as int);
                assert(pre[i as int] as int * pre[i as int - 1] as int
                    == Self::product_of_range(nums@, 0, i as int + 1)) by(nonlinear_arith)
                    requires
                        pre[i as int] == nums[i as int],
                        pre[i as int - 1] as int == Self::product_of_range(nums@, 0, i as int),
                        Self::product_of_range(nums@, 0, i as int + 1)
                            == Self::product_of_range(nums@, 0, i as int) * nums[i as int] as int;
                assert(i32::MIN <= Self::product_of_range(nums@, 0, i as int + 1) <= i32::MAX);
                assert(suf[n - 1 - i] as int * suf[n - i] as int
                    == Self::product_of_range(nums@, (n - 1 - i) as int, n as int));
                assert(i32::MIN <= Self::product_of_range(nums@, (n - 1 - i) as int, n as int) <= i32::MAX);
            }
            pre[i] = pre[i] * pre[i - 1];
            suf[n - 1 - i] = suf[n - 1 - i] * suf[n - i];
        }

        pre.insert(0, 1);
        suf.push(1);

        proof {
            assert(pre.len() == n + 1);
            assert(suf.len() == n + 1);
            assert(pre[0] as int == Self::product_of_range(nums@, 0, 0));
            assert(suf[n as int] as int == Self::product_of_range(nums@, n as int, n as int));
        }

        let mut res = Vec::with_capacity(n);
        for i in 0..n 
            invariant
                n == nums.len(),
                2 <= n <= 100_000,
                pre.len() == n + 1,
                suf.len() == n + 1,
                res.len() == i,
                forall |k: int| 0 <= k < nums.len() ==>
                    i32::MIN <= #[trigger] Self::product_of_range(nums@, 0, k) *
                    Self::product_of_range(nums@, k + 1, nums@.len() as int) <= i32::MAX,
                forall |k: int| 0 <= k <= n ==> #[trigger] pre[k] as int == Self::product_of_range(nums@, 0, k),
                forall |k: int| 0 <= k <= n ==> #[trigger] suf[k] as int == Self::product_of_range(nums@, k, n as int),
                forall |k: int| 0 <= k < i ==>
                    #[trigger] res[k] as int == Self::product_of_range(nums@, 0, k) *
                    Self::product_of_range(nums@, k + 1, nums@.len() as int),
        {
            proof {
                assert(pre[i as int] as int == Self::product_of_range(nums@, 0, i as int));
                assert(suf[i as int + 1] as int == Self::product_of_range(nums@, i as int + 1, n as int));
                assert(i32::MIN <= Self::product_of_range(nums@, 0, i as int) *
                    Self::product_of_range(nums@, i as int + 1, nums@.len() as int) <= i32::MAX);
            }
            res.push(pre[i] * suf[i + 1]);
        }
        res
    }
}

}
