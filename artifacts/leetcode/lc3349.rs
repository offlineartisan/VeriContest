use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

#[verifier::opaque]
pub open spec fn inc_run(nums: Seq<i32>, start: int, len: int) -> bool {
    Solution::is_strictly_increasing(nums, start, len)
}

#[verifier::opaque]
pub open spec fn has_pair(nums: Seq<i32>, k: int) -> bool {
    Solution::has_adjacent_increasing_subarrays(nums, k)
}

#[verifier::opaque]
pub open spec fn max_pair_bound(nums: Seq<i32>, bound: int, ans: int) -> bool {
    forall |a: int, k: int| 1 <= k && 0 <= a && a + 2 * k <= bound
        && #[trigger] Solution::adjacent_pair_at(nums, a, k) ==> k <= ans
}

proof fn lemma_inc_run_one(nums: Seq<i32>, idx: int)
    requires
        0 <= idx < nums.len(),
    ensures
        inc_run(nums, idx, 1),
{
    reveal(inc_run);
}

proof fn lemma_inc_run_extend(nums: Seq<i32>, start: int, len: int)
    requires
        inc_run(nums, start, len),
        start + len < nums.len(),
        nums[start + len - 1] < nums[start + len],
    ensures
        inc_run(nums, start, len + 1),
{
    reveal(inc_run);
    assert forall |j: int| start <= j < start + len implies #[trigger] nums[j] < nums[j + 1] by {
        if j < start + len - 1 {
            assert(nums[j] < nums[j + 1]);
        } else {
            assert(j == start + len - 1);
        }
    }
}

proof fn lemma_inc_run_subinterval(nums: Seq<i32>, s1: int, len1: int, s2: int, len2: int)
    requires
        inc_run(nums, s1, len1),
        s1 <= s2,
        1 <= len2,
        s2 + len2 <= s1 + len1,
    ensures
        Solution::is_strictly_increasing(nums, s2, len2),
{
    reveal(inc_run);
}

proof fn lemma_pair_from_split(nums: Seq<i32>, run_start: int, curr: int, split: int)
    requires
        inc_run(nums, run_start, curr),
        1 <= split,
        2 * split <= curr,
    ensures
        has_pair(nums, split),
{
    reveal(has_pair);
    let a = run_start;
    lemma_inc_run_subinterval(nums, run_start, curr, a, split);
    lemma_inc_run_subinterval(nums, run_start, curr, a + split, split);
    assert(Solution::adjacent_pair_at(nums, a, split));
}

proof fn lemma_pair_from_cross(nums: Seq<i32>, run_start: int, prev: int, curr: int, cross: int)
    requires
        inc_run(nums, run_start, curr),
        inc_run(nums, run_start - prev, prev),
        1 <= cross <= prev,
        cross <= curr,
    ensures
        has_pair(nums, cross),
{
    reveal(has_pair);
    let a = run_start - cross;
    lemma_inc_run_subinterval(nums, run_start - prev, prev, a, cross);
    lemma_inc_run_subinterval(nums, run_start, curr, run_start, cross);
    assert(Solution::adjacent_pair_at(nums, a, cross));
}

proof fn lemma_pair_ending_at_bound(
    nums: Seq<i32>,
    end: int,
    prev: int,
    curr: int,
    a: int,
    k: int,
)
    requires
        2 <= end <= nums.len(),
        1 <= curr <= end,
        0 <= prev,
        prev + curr <= end,
        end - curr > 0 ==> nums[end - curr - 1] >= nums[end - curr],
        (end - curr == 0) <==> (prev == 0),
        end - curr - prev > 0 ==> nums[end - curr - prev - 1] >= nums[end - curr - prev],
        1 <= k,
        0 <= a,
        a + 2 * k == end,
        Solution::adjacent_pair_at(nums, a, k),
    ensures
        k <= curr / 2 || (k <= prev && k <= curr),
{
    let run_start = end - curr;
    if a + k < run_start {
        assert(a + k <= run_start - 1 && run_start - 1 < end - 1);
        assert(nums[run_start - 1] < nums[run_start]);
    }
    assert(a + k >= run_start);
    assert(k <= curr);
    if a >= run_start {
        assert(2 * k <= curr);
    } else {
        if a + k > run_start {
            assert(a <= run_start - 1 && run_start - 1 < a + k - 1);
            assert(nums[run_start - 1] < nums[run_start]);
        }
        assert(a + k == run_start);
        let pstart = run_start - prev;
        if a < pstart {
            assert(pstart > 0);
            assert(a <= pstart - 1 && pstart - 1 < a + k - 1);
            assert(nums[pstart - 1] < nums[pstart]);
        }
        assert(a >= pstart);
        assert(k <= prev);
    }
}

proof fn lemma_max_pair_bound_init(nums: Seq<i32>)
    ensures
        max_pair_bound(nums, 1, 0),
{
    reveal(max_pair_bound);
}

proof fn lemma_extend_opt(
    nums: Seq<i32>,
    end: int,
    prev: int,
    curr: int,
    old_ans: int,
    next_ans: int,
)
    requires
        2 <= end <= nums.len(),
        1 <= curr <= end,
        0 <= prev,
        prev + curr <= end,
        end - curr > 0 ==> nums[end - curr - 1] >= nums[end - curr],
        (end - curr == 0) <==> (prev == 0),
        end - curr - prev > 0 ==> nums[end - curr - prev - 1] >= nums[end - curr - prev],
        max_pair_bound(nums, end - 1, old_ans),
        next_ans >= old_ans,
        next_ans >= curr / 2,
        next_ans >= (if prev < curr { prev } else { curr }),
    ensures
        max_pair_bound(nums, end, next_ans),
{
    reveal(max_pair_bound);
    assert forall |a: int, k: int| 1 <= k && 0 <= a && a + 2 * k <= end
        && #[trigger] Solution::adjacent_pair_at(nums, a, k) implies k <= next_ans by {
        if a + 2 * k <= end - 1 {
            assert(k <= old_ans);
        } else {
            lemma_pair_ending_at_bound(nums, end, prev, curr, a, k);
        }
    }
}

proof fn lemma_finish(nums: Seq<i32>, ans: int)
    requires
        has_pair(nums, ans),
        max_pair_bound(nums, nums.len() as int, ans),
    ensures
        Solution::has_adjacent_increasing_subarrays(nums, ans),
        forall |k: int| 1 <= k <= nums.len() / 2 && #[trigger] Solution::has_adjacent_increasing_subarrays(nums, k)
            ==> k <= ans,
{
    reveal(has_pair);
    reveal(max_pair_bound);
    assert forall |k: int| 1 <= k <= nums.len() / 2
        && #[trigger] Solution::has_adjacent_increasing_subarrays(nums, k)
        implies k <= ans by {
        let a = choose |a: int| Solution::adjacent_pair_at(nums, a, k);
        assert(Solution::adjacent_pair_at(nums, a, k));
    }
}

proof fn lemma_shrink_pair(nums: Seq<i32>, best: int, k: int)
    requires
        1 <= k <= best,
        Solution::has_adjacent_increasing_subarrays(nums, best),
    ensures
        Solution::has_adjacent_increasing_subarrays(nums, k),
{
    let a = choose |a: int| Solution::adjacent_pair_at(nums, a, best);
    let a2 = a + (best - k);
    assert(Solution::is_strictly_increasing(nums, a2, k));
    assert(Solution::is_strictly_increasing(nums, a2 + k, k));
    assert(Solution::adjacent_pair_at(nums, a2, k));
}

impl Solution {
    pub open spec fn is_strictly_increasing(nums: Seq<i32>, start: int, len: int) -> bool {
        1 <= len
        && 0 <= start
        && start + len <= nums.len()
        && forall |j: int| start <= j < start + len - 1 ==> #[trigger] nums[j] < nums[j + 1]
    }

    pub open spec fn adjacent_pair_at(nums: Seq<i32>, a: int, k: int) -> bool {
        1 <= k
        && 0 <= a
        && a + 2 * k <= nums.len()
        && Self::is_strictly_increasing(nums, a, k)
        && Self::is_strictly_increasing(nums, a + k, k)
    }

    pub open spec fn has_adjacent_increasing_subarrays(nums: Seq<i32>, k: int) -> bool {
        1 <= k
        && exists |a: int| #[trigger] Self::adjacent_pair_at(nums, a, k)
    }

    fn max_increasing_subarrays(nums: &Vec<i32>) -> (result: i32)
        requires
            2 <= nums.len() <= 100,
            forall |i: int| 0 <= i < nums.len() ==> -1000 <= #[trigger] nums[i] <= 1000,
        ensures
            1 <= result as int,
            2 * result as int <= nums.len(),
            Self::has_adjacent_increasing_subarrays(nums@, result as int),
            forall |k: int| 1 <= k <= nums.len() / 2 && #[trigger] Self::has_adjacent_increasing_subarrays(nums@, k)
                ==> k <= result as int,
    {
        let n = nums.len();
        let mut prev = 0usize;
        let mut curr = 1usize;
        let mut ans = 0usize;
        let mut i = 1usize;
        proof {
            lemma_inc_run_one(nums@, 0);
            lemma_max_pair_bound_init(nums@);
        }
        while i < n
            invariant
                n == nums.len(),
                2 <= n <= 100,
                1 <= i <= n,
                1 <= curr <= i,
                0 <= prev,
                prev + curr <= i,
                inc_run(nums@, (i - curr) as int, curr as int),
                i - curr > 0 ==> nums[(i - curr - 1) as int] >= nums[(i - curr) as int],
                (i - curr == 0) <==> (prev == 0),
                prev > 0 ==> inc_run(nums@, (i - curr - prev) as int, prev as int),
                i - curr - prev > 0 ==> nums[(i - curr - prev - 1) as int] >= nums[(i - curr - prev) as int],
                2 * ans <= i,
                i >= 2 ==> 1 <= ans && has_pair(nums@, ans as int),
                max_pair_bound(nums@, i as int, ans as int),
            decreases n - i,
        {
            if nums[i] > nums[i - 1] {
                proof {
                    lemma_inc_run_extend(nums@, (i - curr) as int, curr as int);
                }
                curr = curr + 1;
            } else {
                prev = curr;
                curr = 1;
                proof {
                    lemma_inc_run_one(nums@, i as int);
                }
            }
            let split = curr / 2;
            let cross = if prev < curr { prev } else { curr };
            let mut next_ans = ans;
            if split > next_ans {
                next_ans = split;
            }
            if cross > next_ans {
                next_ans = cross;
            }
            proof {
                let end = (i + 1) as int;
                let run_start = end - curr as int;
                if next_ans == split && split > 0 {
                    lemma_pair_from_split(nums@, run_start, curr as int, split as int);
                } else if next_ans == cross && cross > 0 {
                    lemma_pair_from_cross(nums@, run_start, prev as int, curr as int, cross as int);
                }
                assert(next_ans >= 1) by {
                    if curr >= 2 {
                        assert(split >= 1);
                    } else {
                        assert(prev >= 1);
                        assert(cross >= 1);
                    }
                }
                lemma_extend_opt(nums@, end, prev as int, curr as int, ans as int, next_ans as int);
            }
            ans = next_ans;
            i = i + 1;
        }
        proof {
            lemma_finish(nums@, ans as int);
        }
        ans as i32
    }

    pub fn has_increasing_subarrays(nums: Vec<i32>, k: i32) -> (result: bool)
        requires
            2 <= nums.len() <= 100,
            1 < 2 * k as int,
            2 * k as int <= nums.len(),
            forall |i: int| 0 <= i < nums.len() ==> -1000 <= #[trigger] nums[i] <= 1000,
        ensures
            result <==> Self::has_adjacent_increasing_subarrays(nums@, k as int),
    {
        let best = Self::max_increasing_subarrays(&nums);
        proof {
            if best >= k {
                lemma_shrink_pair(nums@, best as int, k as int);
            }
        }
        best >= k
    }
}

}
