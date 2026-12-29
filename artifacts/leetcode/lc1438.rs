use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

#[verifier::opaque]
spec fn max_q_valid(nums: Seq<i32>, q: Seq<usize>, head: int, tail: int, left: int, right: int) -> bool {
    &&& 0 <= head <= tail <= q.len()
    &&& forall |p: int| head <= p < tail ==> left <= #[trigger] q[p] < right
    &&& forall |p: int, r: int| head <= p < r < tail ==> q[p] < q[r]
    &&& forall |p: int, k: int| head <= p < tail && left <= k < right
        && (p == head || q[p - 1] < k) ==> #[trigger] nums[k] <= nums[#[trigger] q[p] as int]
}

#[verifier::opaque]
spec fn min_q_valid(nums: Seq<i32>, q: Seq<usize>, head: int, tail: int, left: int, right: int) -> bool {
    &&& 0 <= head <= tail <= q.len()
    &&& forall |p: int| head <= p < tail ==> left <= #[trigger] q[p] < right
    &&& forall |p: int, r: int| head <= p < r < tail ==> q[p] < q[r]
    &&& forall |p: int, k: int| head <= p < tail && left <= k < right
        && (p == head || q[p - 1] < k) ==> #[trigger] nums[k] >= nums[#[trigger] q[p] as int]
}

proof fn lemma_empty_q_valid(nums: Seq<i32>, q: Seq<usize>, head: int, left: int, right: int)
    requires
        0 <= head <= q.len(),
    ensures
        max_q_valid(nums, q, head, head, left, right),
        min_q_valid(nums, q, head, head, left, right),
{
    reveal(max_q_valid);
    reveal(min_q_valid);
}

proof fn lemma_q_bounds(nums: Seq<i32>, q: Seq<usize>, head: int, tail: int, left: int, right: int, p: int)
    requires
        head <= p < tail,
        max_q_valid(nums, q, head, tail, left, right) || min_q_valid(nums, q, head, tail, left, right),
    ensures
        left <= q[p] < right,
{
    reveal(max_q_valid);
    reveal(min_q_valid);
}

proof fn lemma_max_q_pop_back(nums: Seq<i32>, q: Seq<usize>, head: int, tail: int, left: int, right: int, right_num: i32)
    requires
        0 <= left <= right < nums.len(),
        0 <= head < tail <= right,
        max_q_valid(nums, q, head, tail, left, right),
        nums[q[tail - 1] as int] < right_num,
        forall |k: int| left <= k < right && q[tail - 1] < k ==> nums[k] < right_num,
    ensures
        max_q_valid(nums, q, head, tail - 1, left, right),
        forall |k: int| left <= k < right && (head == tail - 1 || q[tail - 2] < k) ==> nums[k] < right_num,
{
    reveal(max_q_valid);
    assert forall |k: int| left <= k < right && (head == tail - 1 || q[tail - 2] < k)
    implies nums[k] < right_num by {
        assert(nums[k] <= nums[q[tail - 1] as int]);
    }
}

proof fn lemma_min_q_pop_back(nums: Seq<i32>, q: Seq<usize>, head: int, tail: int, left: int, right: int, right_num: i32)
    requires
        0 <= left <= right < nums.len(),
        0 <= head < tail <= right,
        min_q_valid(nums, q, head, tail, left, right),
        nums[q[tail - 1] as int] > right_num,
        forall |k: int| left <= k < right && q[tail - 1] < k ==> nums[k] > right_num,
    ensures
        min_q_valid(nums, q, head, tail - 1, left, right),
        forall |k: int| left <= k < right && (head == tail - 1 || q[tail - 2] < k) ==> nums[k] > right_num,
{
    reveal(min_q_valid);
    assert forall |k: int| left <= k < right && (head == tail - 1 || q[tail - 2] < k)
    implies nums[k] > right_num by {
        assert(nums[k] >= nums[q[tail - 1] as int]);
    }
}

proof fn lemma_max_q_push(
    nums: Seq<i32>,
    old_q: Seq<usize>,
    new_q: Seq<usize>,
    head: int,
    tail: int,
    left: int,
    right: usize,
)
    requires
        0 <= left <= right < nums.len(),
        old_q.len() == nums.len(),
        new_q == old_q.update(tail, right),
        0 <= head <= tail <= right,
        max_q_valid(nums, old_q, head, tail, left, right as int),
        forall |k: int| left <= k < right && (head == tail || old_q[tail - 1] < k) ==> nums[k] < nums[right as int],
        head < tail ==> nums[old_q[tail - 1] as int] >= nums[right as int],
    ensures
        max_q_valid(nums, new_q, head, tail + 1, left, right + 1),
        new_q[tail] == right,
{
    reveal(max_q_valid);
    assert forall |p: int| head <= p < tail + 1 implies left <= #[trigger] new_q[p] < right + 1 by {
        if p < tail {
            assert(new_q[p] == old_q[p]);
        }
    }
    assert forall |p: int, r: int| head <= p < r < tail + 1 implies new_q[p] < new_q[r] by {
        if r < tail {
            assert(new_q[p] == old_q[p] && new_q[r] == old_q[r]);
        } else {
            assert(new_q[p] == old_q[p]);
            assert(old_q[p] < right);
        }
    }
    assert forall |p: int, k: int| head <= p < tail + 1 && left <= k < right + 1
        && (p == head || new_q[p - 1] < k)
    implies #[trigger] nums[k] <= nums[#[trigger] new_q[p] as int] by {
        if p == tail {
            assert(new_q[p] == right);
            if k < right {
                if p > head {
                    assert(new_q[p - 1] == old_q[tail - 1]);
                }
                assert(nums[k] < nums[right as int]);
            }
        } else {
            assert(new_q[p] == old_q[p]);
            if p > head {
                assert(new_q[p - 1] == old_q[p - 1]);
            }
            if k < right {
                assert(nums[k] <= nums[old_q[p] as int]);
            } else {
                assert(k == right);
                if p == tail - 1 {
                    assert(nums[right as int] <= nums[old_q[tail - 1] as int]);
                } else {
                    let mid = old_q[tail - 1] as int;
                    assert(left <= mid < right);
                    if p > head {
                        assert(old_q[p - 1] < mid);
                    }
                    assert(nums[mid] <= nums[old_q[p] as int]);
                    assert(nums[right as int] <= nums[mid]);
                }
            }
        }
    }
}

proof fn lemma_min_q_push(
    nums: Seq<i32>,
    old_q: Seq<usize>,
    new_q: Seq<usize>,
    head: int,
    tail: int,
    left: int,
    right: usize,
)
    requires
        0 <= left <= right < nums.len(),
        old_q.len() == nums.len(),
        new_q == old_q.update(tail, right),
        0 <= head <= tail <= right,
        min_q_valid(nums, old_q, head, tail, left, right as int),
        forall |k: int| left <= k < right && (head == tail || old_q[tail - 1] < k) ==> nums[k] > nums[right as int],
        head < tail ==> nums[old_q[tail - 1] as int] <= nums[right as int],
    ensures
        min_q_valid(nums, new_q, head, tail + 1, left, right + 1),
        new_q[tail] == right,
{
    reveal(min_q_valid);
    assert forall |p: int| head <= p < tail + 1 implies left <= #[trigger] new_q[p] < right + 1 by {
        if p < tail {
            assert(new_q[p] == old_q[p]);
        }
    }
    assert forall |p: int, r: int| head <= p < r < tail + 1 implies new_q[p] < new_q[r] by {
        if r < tail {
            assert(new_q[p] == old_q[p] && new_q[r] == old_q[r]);
        } else {
            assert(new_q[p] == old_q[p]);
            assert(old_q[p] < right);
        }
    }
    assert forall |p: int, k: int| head <= p < tail + 1 && left <= k < right + 1
        && (p == head || new_q[p - 1] < k)
    implies #[trigger] nums[k] >= nums[#[trigger] new_q[p] as int] by {
        if p == tail {
            assert(new_q[p] == right);
            if k < right {
                if p > head {
                    assert(new_q[p - 1] == old_q[tail - 1]);
                }
                assert(nums[k] > nums[right as int]);
            }
        } else {
            assert(new_q[p] == old_q[p]);
            if p > head {
                assert(new_q[p - 1] == old_q[p - 1]);
            }
            if k < right {
                assert(nums[k] >= nums[old_q[p] as int]);
            } else {
                assert(k == right);
                if p == tail - 1 {
                    assert(nums[right as int] >= nums[old_q[tail - 1] as int]);
                } else {
                    let mid = old_q[tail - 1] as int;
                    assert(left <= mid < right);
                    if p > head {
                        assert(old_q[p - 1] < mid);
                    }
                    assert(nums[mid] >= nums[old_q[p] as int]);
                    assert(nums[right as int] >= nums[mid]);
                }
            }
        }
    }
}

proof fn lemma_max_q_advance_left(
    nums: Seq<i32>,
    q: Seq<usize>,
    head: int,
    new_head: int,
    tail: int,
    left: int,
    right: int,
)
    requires
        0 <= left < right - 1,
        right <= nums.len(),
        0 <= head < tail <= right,
        q[tail - 1] == right - 1,
        max_q_valid(nums, q, head, tail, left, right),
        new_head == (if q[head] == left { head + 1 } else { head }),
    ensures
        0 <= new_head < tail,
        max_q_valid(nums, q, new_head, tail, left + 1, right),
{
    reveal(max_q_valid);
    if q[head] == left {
        assert(q[head] < right - 1);
        assert(head < tail - 1);
    }
    assert forall |p: int| new_head <= p < tail implies left + 1 <= #[trigger] q[p] < right by {
        if p == head {
            assert(q[head] != left);
        } else {
            assert(q[head] < q[p]);
        }
    }
    assert forall |p: int, k: int| new_head <= p < tail && left + 1 <= k < right
        && (p == new_head || q[p - 1] < k)
    implies #[trigger] nums[k] <= nums[#[trigger] q[p] as int] by {
        if p == new_head && new_head == head + 1 {
            assert(q[p - 1] == left);
            assert(q[p - 1] < k);
        }
    }
}

proof fn lemma_min_q_advance_left(
    nums: Seq<i32>,
    q: Seq<usize>,
    head: int,
    new_head: int,
    tail: int,
    left: int,
    right: int,
)
    requires
        0 <= left < right - 1,
        right <= nums.len(),
        0 <= head < tail <= right,
        q[tail - 1] == right - 1,
        min_q_valid(nums, q, head, tail, left, right),
        new_head == (if q[head] == left { head + 1 } else { head }),
    ensures
        0 <= new_head < tail,
        min_q_valid(nums, q, new_head, tail, left + 1, right),
{
    reveal(min_q_valid);
    if q[head] == left {
        assert(q[head] < right - 1);
        assert(head < tail - 1);
    }
    assert forall |p: int| new_head <= p < tail implies left + 1 <= #[trigger] q[p] < right by {
        if p == head {
            assert(q[head] != left);
        } else {
            assert(q[head] < q[p]);
        }
    }
    assert forall |p: int, k: int| new_head <= p < tail && left + 1 <= k < right
        && (p == new_head || q[p - 1] < k)
    implies #[trigger] nums[k] >= nums[#[trigger] q[p] as int] by {
        if p == new_head && new_head == head + 1 {
            assert(q[p - 1] == left);
            assert(q[p - 1] < k);
        }
    }
}

proof fn lemma_head_bounds(
    nums: Seq<i32>,
    max_q: Seq<usize>,
    max_head: int,
    max_tail: int,
    min_q: Seq<usize>,
    min_head: int,
    min_tail: int,
    left: int,
    right: int,
    limit: int,
)
    requires
        0 <= left < right <= nums.len(),
        0 <= max_head < max_tail <= right,
        0 <= min_head < min_tail <= right,
        max_q_valid(nums, max_q, max_head, max_tail, left, right),
        min_q_valid(nums, min_q, min_head, min_tail, left, right),
        nums[max_q[max_head] as int] as int - nums[min_q[min_head] as int] as int <= limit,
    ensures
        Solution::window_ok(nums, limit, left, right),
{
    reveal(max_q_valid);
    reveal(min_q_valid);
    assert forall |i: int, j: int| left <= i < right && left <= j < right
    implies (nums[i] as int - nums[j] as int) <= limit by {
        assert(nums[i] <= nums[max_q[max_head] as int]);
        assert(nums[j] >= nums[min_q[min_head] as int]);
    }
}

impl Solution {
    pub open spec fn window_ok(nums: Seq<i32>, limit: int, l: int, r: int) -> bool {
        &&& 0 <= l < r <= nums.len()
        &&& forall |i: int, j: int| l <= i < r && l <= j < r ==> (nums[i] as int - nums[j] as int) <= limit
    }

    pub fn longest_subarray(nums: Vec<i32>, limit: i32) -> (result: i32)
        requires
            1 <= nums.len() <= 100_000,
            0 <= limit <= 1_000_000_000,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1_000_000_000,
        ensures
            1 <= result <= nums.len() as i32,
            exists |l: int, r: int| Self::window_ok(nums@, limit as int, l, r) && result as int == r - l,
            forall |l: int, r: int| Self::window_ok(nums@, limit as int, l, r) ==> r - l <= result as int,
    {
        let n = nums.len();
        let mut max_q: Vec<usize> = Vec::new();
        let mut min_q: Vec<usize> = Vec::new();
        let mut init_i: usize = 0;
        while init_i < n
            invariant
                0 <= init_i <= n,
                max_q.len() == init_i,
                min_q.len() == init_i,
            decreases n - init_i,
        {
            max_q.push(0usize);
            min_q.push(0usize);
            init_i += 1;
        }
        let mut max_head: usize = 0;
        let mut max_tail: usize = 0;
        let mut min_head: usize = 0;
        let mut min_tail: usize = 0;
        let mut left: usize = 0;
        let mut right: usize = 0;
        let mut best: usize = 0;

        proof {
            lemma_empty_q_valid(nums@, max_q@, 0, 0, 0);
            lemma_empty_q_valid(nums@, min_q@, 0, 0, 0);
        }

        while right < n
            invariant
                n == nums.len(),
                1 <= n <= 100_000,
                0 <= limit <= 1_000_000_000,
                forall |i: int| 0 <= i < n ==> 1 <= #[trigger] nums[i] <= 1_000_000_000,
                max_q.len() == n,
                min_q.len() == n,
                0 <= left <= right <= n,
                0 <= max_head <= max_tail <= right,
                0 <= min_head <= min_tail <= right,
                left < right <==> max_head < max_tail,
                left < right <==> min_head < min_tail,
                max_head < max_tail ==> max_q[max_tail - 1] == right - 1,
                min_head < min_tail ==> min_q[min_tail - 1] == right - 1,
                max_q_valid(nums@, max_q@, max_head as int, max_tail as int, left as int, right as int),
                min_q_valid(nums@, min_q@, min_head as int, min_tail as int, left as int, right as int),
                left == 0 || !Self::window_ok(nums@, limit as int, (left - 1) as int, right as int),
                best <= right,
                right == 0 ==> best == 0,
                right > 0 ==> best >= 1 && exists |l: int, r: int| 0 <= l < r <= right && Self::window_ok(nums@, limit as int, l, r) && best as int == r - l,
                forall |l: int, r: int| r <= right && Self::window_ok(nums@, limit as int, l, r) ==> r - l <= best as int,
            decreases n - right,
        {
            let right_num = nums[right];
            while max_head < max_tail && nums[max_q[max_tail - 1]] < right_num
                invariant
                    n == nums.len(),
                    max_q.len() == n,
                    0 <= left <= right < n,
                    right_num == nums[right as int],
                    0 <= max_head <= max_tail <= right,
                    max_head < max_tail ==> left <= max_q[max_tail - 1] < right,
                    max_q_valid(nums@, max_q@, max_head as int, max_tail as int, left as int, right as int),
                    forall |k: int| left <= k < right && (max_head == max_tail || max_q[max_tail - 1] < k)
                        ==> nums[k] < right_num,
                decreases max_tail - max_head,
            {
                let last_idx = max_q[max_tail - 1];
                let last_num = nums[last_idx];
                proof {
                    lemma_max_q_pop_back(nums@, max_q@, max_head as int, max_tail as int, left as int, right as int, right_num);
                    if max_head < max_tail - 1 {
                        lemma_q_bounds(nums@, max_q@, max_head as int, (max_tail - 1) as int, left as int, right as int, (max_tail - 2) as int);
                    }
                }
                max_tail -= 1;
            }
            let ghost old_max_q = max_q@;
            max_q.set(max_tail, right);
            proof {
                lemma_max_q_push(nums@, old_max_q, max_q@, max_head as int, max_tail as int, left as int, right);
            }
            max_tail += 1;

            while min_head < min_tail && nums[min_q[min_tail - 1]] > right_num
                invariant
                    n == nums.len(),
                    min_q.len() == n,
                    0 <= left <= right < n,
                    right_num == nums[right as int],
                    0 <= min_head <= min_tail <= right,
                    min_head < min_tail ==> left <= min_q[min_tail - 1] < right,
                    min_q_valid(nums@, min_q@, min_head as int, min_tail as int, left as int, right as int),
                    forall |k: int| left <= k < right && (min_head == min_tail || min_q[min_tail - 1] < k)
                        ==> nums[k] > right_num,
                decreases min_tail - min_head,
            {
                let last_idx = min_q[min_tail - 1];
                let last_num = nums[last_idx];
                proof {
                    lemma_min_q_pop_back(nums@, min_q@, min_head as int, min_tail as int, left as int, right as int, right_num);
                    if min_head < min_tail - 1 {
                        lemma_q_bounds(nums@, min_q@, min_head as int, (min_tail - 1) as int, left as int, right as int, (min_tail - 2) as int);
                    }
                }
                min_tail -= 1;
            }
            let ghost old_min_q = min_q@;
            min_q.set(min_tail, right);
            proof {
                lemma_min_q_push(nums@, old_min_q, min_q@, min_head as int, min_tail as int, left as int, right);
            }
            min_tail += 1;

            proof {
                lemma_q_bounds(nums@, max_q@, max_head as int, max_tail as int, left as int, (right + 1) as int, max_head as int);
                lemma_q_bounds(nums@, min_q@, min_head as int, min_tail as int, left as int, (right + 1) as int, min_head as int);
                if left > 0 {
                    assert(!Self::window_ok(nums@, limit as int, (left - 1) as int, (right + 1) as int)) by {
                        if Self::window_ok(nums@, limit as int, (left - 1) as int, (right + 1) as int) {
                            assert(Self::window_ok(nums@, limit as int, (left - 1) as int, right as int));
                        }
                    }
                }
            }

            while nums[max_q[max_head]] - nums[min_q[min_head]] > limit
                invariant
                    n == nums.len(),
                    1 <= n <= 100_000,
                    0 <= limit <= 1_000_000_000,
                    forall |i: int| 0 <= i < n ==> 1 <= #[trigger] nums[i] <= 1_000_000_000,
                    max_q.len() == n,
                    min_q.len() == n,
                    0 <= left <= right < n,
                    0 <= max_head < max_tail <= right + 1,
                    0 <= min_head < min_tail <= right + 1,
                    left <= max_q[max_head as int] < right + 1,
                    left <= min_q[min_head as int] < right + 1,
                    max_q[max_tail - 1] == right,
                    min_q[min_tail - 1] == right,
                    max_q_valid(nums@, max_q@, max_head as int, max_tail as int, left as int, (right + 1) as int),
                    min_q_valid(nums@, min_q@, min_head as int, min_tail as int, left as int, (right + 1) as int),
                    left == 0 || !Self::window_ok(nums@, limit as int, (left - 1) as int, (right + 1) as int),
                decreases right - left,
            {
                proof {
                    if left == right {
                        assert(max_q[max_head as int] == right);
                        assert(min_q[min_head as int] == right);
                        assert(false);
                    }
                    assert(!Self::window_ok(nums@, limit as int, left as int, (right + 1) as int)) by {
                        let hi = max_q[max_head as int] as int;
                        let lo = min_q[min_head as int] as int;
                        assert(left <= hi < right + 1);
                        assert(left <= lo < right + 1);
                        assert(nums[hi] as int - nums[lo] as int > limit as int);
                    }
                }
                let ghost old_max_head = max_head as int;
                let ghost old_min_head = min_head as int;
                if max_q[max_head] == left {
                    proof {
                        lemma_max_q_advance_left(nums@, max_q@, old_max_head, old_max_head + 1, max_tail as int, left as int, (right + 1) as int);
                    }
                    max_head += 1;
                } else {
                    proof {
                        lemma_max_q_advance_left(nums@, max_q@, old_max_head, old_max_head, max_tail as int, left as int, (right + 1) as int);
                    }
                }
                if min_q[min_head] == left {
                    proof {
                        lemma_min_q_advance_left(nums@, min_q@, old_min_head, old_min_head + 1, min_tail as int, left as int, (right + 1) as int);
                    }
                    min_head += 1;
                } else {
                    proof {
                        lemma_min_q_advance_left(nums@, min_q@, old_min_head, old_min_head, min_tail as int, left as int, (right + 1) as int);
                    }
                }
                left += 1;
                proof {
                    lemma_q_bounds(nums@, max_q@, max_head as int, max_tail as int, left as int, (right + 1) as int, max_head as int);
                    lemma_q_bounds(nums@, min_q@, min_head as int, min_tail as int, left as int, (right + 1) as int, min_head as int);
                }
            }

            let len = right - left + 1;
            if best < len {
                best = len;
            }
            proof {
                lemma_head_bounds(nums@, max_q@, max_head as int, max_tail as int, min_q@, min_head as int, min_tail as int, left as int, (right + 1) as int, limit as int);
                if best == len {
                    assert(0 <= left as int && (left as int) < (right + 1) as int && (right + 1) as int <= right + 1
                        && Self::window_ok(nums@, limit as int, left as int, (right + 1) as int)
                        && best as int == (right + 1) as int - left as int);
                }
                assert forall |l: int, r: int| r <= right + 1 && Self::window_ok(nums@, limit as int, l, r)
                implies r - l <= best as int by {
                    if r == right + 1 {
                        if l < left as int {
                            assert(Self::window_ok(nums@, limit as int, (left - 1) as int, (right + 1) as int));
                            assert(false);
                        }
                        assert(l >= left as int);
                    }
                }
            }
            right += 1;
        }

        best as i32
    }
}

}
