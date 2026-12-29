use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

proof fn lemma_sum_range_append(s: Seq<i32>, l: int, r: int)
    requires
        0 <= l <= r < s.len(),
    ensures
        Solution::sum_range(s, l, r + 1) == Solution::sum_range(s, l, r) + s[r] as int,
    decreases r - l,
{
    if l < r {
        lemma_sum_range_append(s, l + 1, r);
    } else {
        assert(Solution::sum_range(s, r + 1, r + 1) == 0);
        assert(Solution::sum_range(s, r, r) == 0);
    }
}

impl Solution {
    pub open spec fn sum_range(s: Seq<i32>, l: int, r: int) -> int
        recommends
            0 <= l <= r <= s.len(),
        decreases r - l,
    {
        if l >= r {
            0
        } else {
            s[l] as int + Self::sum_range(s, l + 1, r)
        }
    }

    pub fn max_sub_array(nums: Vec<i32>) -> (result: i32)
        requires
            1 <= nums.len() <= 100_000,
            forall |i: int| 0 <= i < nums.len() ==> -10_000 <= #[trigger] nums[i] <= 10_000,
        ensures
            exists |l: int, r: int|
                0 <= l < r <= nums.len() as int &&
                result as int == #[trigger] Self::sum_range(nums@, l, r),
            forall |l: int, r: int|
                0 <= l < r <= nums.len() as int ==>
                #[trigger] Self::sum_range(nums@, l, r) <= result as int,
    {
        let n = nums.len();

        let mut max_here: i64 = nums[0] as i64;
        let mut max_so_far: i64 = nums[0] as i64;

        let mut i: usize = 1;

        proof {
            lemma_sum_range_append(nums@, 0, 0);
            assert(Self::sum_range(nums@, 0, 0) == 0);
            assert(Self::sum_range(nums@, 0, 1) == nums[0] as int);
        }

        while i < n
            invariant
                n == nums.len(),
                1 <= n <= 100_000,
                1 <= i <= n,
                forall |k: int| 0 <= k < nums.len() ==> -10_000 <= #[trigger] nums[k] <= 10_000,
                -(i as int) * 10_000 <= max_here <= (i as int) * 10_000,
                -(i as int) * 10_000 <= max_so_far <= (i as int) * 10_000,
                exists |l: int| 0 <= l < i as int && max_here as int == #[trigger] Self::sum_range(nums@, l, i as int),
                forall |l: int| 0 <= l < i as int ==> #[trigger] Self::sum_range(nums@, l, i as int) <= max_here as int,
                exists |l: int, r: int|
                    0 <= l < r <= i as int &&
                    max_so_far as int == #[trigger] Self::sum_range(nums@, l, r),
                forall |l: int, r: int|
                    0 <= l < r <= i as int ==>
                    #[trigger] Self::sum_range(nums@, l, r) <= max_so_far as int,
            decreases n - i,
        {
            let old_max_here: i64 = max_here;
            let candidate: i64 = old_max_here + nums[i] as i64;
            let old_max_so_far: i64 = max_so_far;

            if candidate >= nums[i] as i64 {
                max_here = candidate;
            } else {
                max_here = nums[i] as i64;
            }
            if max_here > max_so_far {
                max_so_far = max_here;
            }

            proof {
                lemma_sum_range_append(nums@, i as int, i as int);
                assert(Self::sum_range(nums@, i as int, i as int) == 0);
                assert(Self::sum_range(nums@, i as int, i as int + 1) == nums[i as int] as int);
                if candidate >= nums[i as int] as i64 {
                    let l0 = choose |l: int| 0 <= l < i as int && old_max_here as int == #[trigger] Self::sum_range(nums@, l, i as int);
                    lemma_sum_range_append(nums@, l0, i as int);
                    assert(0 <= l0 < i as int + 1 && max_here as int == Self::sum_range(nums@, l0, i as int + 1));
                } else {
                    assert(0 <= (i as int) && (i as int) < i as int + 1 && max_here as int == Self::sum_range(nums@, i as int, i as int + 1));
                }
                assert forall |l: int| 0 <= l < i as int + 1 implies #[trigger] Self::sum_range(nums@, l, i as int + 1) <= max_here as int by {
                    if l < i as int {
                        lemma_sum_range_append(nums@, l, i as int);
                    }
                }
                if max_here > old_max_so_far {
                    let l1 = choose |l: int| 0 <= l < i as int + 1 && max_here as int == #[trigger] Self::sum_range(nums@, l, i as int + 1);
                    let r1 = i as int + 1;
                    assert(0 <= l1 < r1 <= i as int + 1 && max_so_far as int == Self::sum_range(nums@, l1, r1));
                } else {
                    let (l1, r1) = choose |l: int, r: int| 0 <= l < r <= i as int && old_max_so_far as int == #[trigger] Self::sum_range(nums@, l, r);
                    assert(0 <= l1 < r1 <= i as int + 1 && max_so_far as int == Self::sum_range(nums@, l1, r1));
                }
                assert forall |l: int, r: int| 0 <= l < r <= i as int + 1 implies #[trigger] Self::sum_range(nums@, l, r) <= max_so_far as int by {
                    if r <= i as int {
                        assert(Self::sum_range(nums@, l, r) <= old_max_so_far as int);
                    } else {
                        assert(r == i as int + 1);
                        assert(Self::sum_range(nums@, l, i as int + 1) <= max_here as int);
                    }
                }
            }

            i += 1;
        }

        max_so_far as i32
    }
}

}
