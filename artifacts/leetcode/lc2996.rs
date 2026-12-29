use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

proof fn lemma_seq_prefix_len_from(nums: Seq<i32>, start: int, end: int)
    requires
        0 <= start < end <= nums.len(),
        forall |k: int| start < k < end ==> #[trigger] nums[k] == nums[k - 1] + 1,
        end == nums.len() || nums[end] != nums[end - 1] + 1,
    ensures
        Solution::sequential_prefix_len(nums.subrange(start, nums.len() as int)) == (end - start) as nat,
    decreases end - start,
{
    let s = nums.subrange(start, nums.len() as int);
    if end > start + 1 {
        assert(s.len() >= 2);
        assert(s[1] == s[0] + 1);
        assert(s.subrange(1, s.len() as int) =~= nums.subrange(start + 1, nums.len() as int));
        lemma_seq_prefix_len_from(nums, start + 1, end);
    } else if s.len() > 1 {
        assert(s[1] != s[0] + 1);
    }
}

impl Solution {
    pub open spec fn contains(nums: Seq<i32>, value: i32) -> bool {
        exists |j: int| 0 <= j < nums.len() && #[trigger] nums[j] == value
    }

    pub open spec fn sequential_prefix_len(nums: Seq<i32>) -> nat
        decreases nums.len(),
    {
        if nums.len() == 0 {
            0nat
        } else if nums.len() == 1 {
            1nat
        } else if nums[1] == nums[0] + 1 {
            1nat + Self::sequential_prefix_len(nums.subrange(1, nums.len() as int))
        } else {
            1nat
        }
    }

    pub open spec fn prefix_sum(nums: Seq<i32>, end: int) -> int
        decreases end,
    {
        if end <= 0 {
            0int
        } else {
            Self::prefix_sum(nums, end - 1) + nums[end - 1] as int
        }
    }

    pub open spec fn sequential_prefix_sum(nums: Seq<i32>) -> int {
        Self::prefix_sum(nums, Self::sequential_prefix_len(nums) as int)
    }

    pub fn missing_integer(nums: Vec<i32>) -> (res: i32)
        requires
            1 <= nums.len() <= 50,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 50,
        ensures
            res >= Self::sequential_prefix_sum(nums@),
            !Self::contains(nums@, res),
            forall |x: int| Self::sequential_prefix_sum(nums@) <= x < res ==> #[trigger] Self::contains(nums@, x as i32),
            1 <= res,
    {
        let n = nums.len();

        let mut prefix_sum = nums[0];
        let mut i: usize = 1;
        proof {
            assert(Self::prefix_sum(nums@, 0) == 0);
        }
        
        while i < n && nums[i] == nums[i - 1] + 1
            invariant
                n == nums.len(),
                1 <= n <= 50,
                1 <= i <= n,
                forall |k: int| 0 <= k < n ==> 1 <= #[trigger] nums[k] <= 50,
                forall |k: int| 1 <= k < i ==> #[trigger] nums[k] == nums[k - 1] + 1,
                prefix_sum as int == Self::prefix_sum(nums@, i as int),
                1 <= prefix_sum <= 50 * (i as int),
            decreases n - i,
        {
            prefix_sum += nums[i];
            i += 1;
        }

        proof {
            assert(nums@.subrange(0, n as int) =~= nums@);
            lemma_seq_prefix_len_from(nums@, 0, i as int);
            assert(Self::sequential_prefix_len(nums@) == i as nat);
            assert(prefix_sum as int == Self::sequential_prefix_sum(nums@));
        }

        let mut candidate = prefix_sum;
        let mut found = false;
        while !found
            invariant
                n == nums.len(),
                1 <= n <= 50,
                forall |k: int| 0 <= k < n ==> 1 <= #[trigger] nums[k] <= 50,
                prefix_sum as int == Self::sequential_prefix_sum(nums@),
                1 <= prefix_sum <= 2500,
                prefix_sum <= candidate <= 2551,
                forall |x: int| prefix_sum as int <= x < candidate as int ==> #[trigger] Self::contains(nums@, x as i32),
                found ==> !Self::contains(nums@, candidate),
            decreases if found { 0int } else if candidate <= 51 { (53 - candidate) as int } else { 1int },
        {
            let mut exists = false;
            let mut j: usize = 0;
            while j < n && !exists
                invariant
                    n == nums.len(),
                    1 <= n <= 50,
                    0 <= j <= n,
                    forall |k: int| 0 <= k < n ==> 1 <= #[trigger] nums[k] <= 50,
                    exists <==> exists |k: int| 0 <= k < j && #[trigger] nums[k] == candidate,
                decreases n - j,
            {
                if nums[j] == candidate {
                    exists = true;
                }
                j += 1;
            }

            if !exists {
                found = true;
            } else {
                proof {
                    let w = choose |k: int| 0 <= k < j && #[trigger] nums[k] == candidate;
                    assert(0 <= w < n && nums@[w] == candidate);
                    assert(Self::contains(nums@, candidate));
                    assert(candidate <= 50);
                }
                candidate += 1;
            }
        }

        candidate
    }
}

}
