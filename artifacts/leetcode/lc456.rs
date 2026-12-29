use vstd::prelude::*;

fn main() {}

verus! {

pub open spec fn spec_min_prefix(nums: Seq<i32>, j: int) -> i32
    recommends 0 <= j < nums.len()
    decreases j
{
    if j <= 0 {
        nums[0]
    } else if nums[j] < spec_min_prefix(nums, j - 1) {
        nums[j]
    } else {
        spec_min_prefix(nums, j - 1)
    }
}

pub open spec fn stack_non_increasing(s: Seq<i32>) -> bool {
    forall |t: int| 0 <= t && t + 1 < s.len() ==> #[trigger] s[t] >= s[t + 1]
}

pub open spec fn value_in_stack(s: Seq<i32>, v: i32) -> bool {
    exists |t: int| 0 <= t < s.len() && s[t] == v
}

pub open spec fn has_132_at(nums: Seq<i32>, j: int) -> bool {
    exists |i: int, k: int| 0 <= i < j && j < k < nums.len() && nums[i] < nums[k] && nums[k] < nums[j]
}

proof fn lemma_min_prefix_props(nums: Seq<i32>, j: int)
    requires
        0 <= j < nums.len(),
    ensures
        forall |i: int| 0 <= i <= j ==> spec_min_prefix(nums, j) <= nums[i],
        exists |i: int| 0 <= i <= j && nums[i] == spec_min_prefix(nums, j),
    decreases j,
{
    if j == 0 {
        assert(nums[0] == spec_min_prefix(nums, 0));
    } else {
        lemma_min_prefix_props(nums, j - 1);
        if nums[j] < spec_min_prefix(nums, j - 1) {
            assert(0 <= j <= j && nums[j] == spec_min_prefix(nums, j));
        } else {
            let i = choose |i: int| 0 <= i <= j - 1 && nums[i] == spec_min_prefix(nums, j - 1);
            assert(0 <= i <= j && nums[i] == spec_min_prefix(nums, j));
        }
    }
}

proof fn lemma_min_prefix_mono(nums: Seq<i32>, j1: int, j2: int)
    requires
        0 <= j1 <= j2 < nums.len(),
    ensures
        spec_min_prefix(nums, j2) <= spec_min_prefix(nums, j1),
    decreases j2 - j1,
{
    if j1 < j2 {
        lemma_min_prefix_mono(nums, j1, j2 - 1);
    }
}

proof fn lemma_non_increasing_ge_last(s: Seq<i32>, t: int)
    requires
        stack_non_increasing(s),
        0 <= t < s.len(),
    ensures
        s[t] >= s[s.len() - 1],
    decreases s.len() - 1 - t,
{
    if t < s.len() - 1 {
        assert(s[t] >= s[t + 1]);
        lemma_non_increasing_ge_last(s, t + 1);
    }
}

proof fn lemma_in_stack_ge_last(s: Seq<i32>, v: i32)
    requires
        stack_non_increasing(s),
        value_in_stack(s, v),
    ensures
        s.len() > 0 && v >= s[s.len() - 1],
{
    let t = choose |t: int| 0 <= t < s.len() && s[t] == v;
    lemma_non_increasing_ge_last(s, t);
}

proof fn lemma_in_stack_after_pop(old_s: Seq<i32>, new_s: Seq<i32>, v: i32)
    requires
        old_s.len() > 0,
        new_s =~= old_s.drop_last(),
        old_s[old_s.len() - 1] < v,
        value_in_stack(old_s, v),
    ensures
        value_in_stack(new_s, v),
{
    let t = choose |t: int| 0 <= t < old_s.len() && old_s[t] == v;
    assert(t != old_s.len() - 1);
    assert(0 <= t < new_s.len() && new_s[t] == v);
}

proof fn lemma_in_stack_after_push(old_s: Seq<i32>, new_s: Seq<i32>, x: i32, v: i32)
    requires
        new_s =~= old_s.push(x),
        v == x || value_in_stack(old_s, v),
    ensures
        value_in_stack(new_s, v),
{
    if v == x {
        assert(new_s[new_s.len() - 1] == v);
    } else {
        let t = choose |t: int| 0 <= t < old_s.len() && old_s[t] == v;
        assert(0 <= t < new_s.len() && new_s[t] == v);
    }
}

pub struct Solution;

impl Solution {
    pub fn find132pattern(nums: Vec<i32>) -> (res: bool) 
        requires 
            1 <= nums.len() <= 200_000, 
            forall |i: int| 0 <= i < nums.len() ==> -1_000_000_000 <= #[trigger] nums[i] <= 1_000_000_000, 
        ensures
            res == (exists |i: int, j: int, k: int| 
                0 <= i < j < k < nums.len() &&
                #[trigger] nums[i] < #[trigger] nums[k] < #[trigger] nums[j]), 
    {
        if nums.len() < 3 {
            
            return false;
        }

        let mut min_left: Vec<i32> = Vec::new();
        min_left.push(nums[0]);
        
        let mut m: usize = 1;
        while m < nums.len()
            invariant
                1 <= m <= nums.len(),
                min_left.len() == m,
                forall |idx: int| 0 <= idx < m ==> min_left@[idx] == spec_min_prefix(nums@, idx),
            decreases nums.len() - m
        {
            let prev = min_left[m - 1];
            let curr = nums[m];
            if curr < prev {
                min_left.push(curr);
            } else {
                min_left.push(prev);
            }
            m += 1;
        }

        let mut stack: Vec<i32> = Vec::new();
        let ghost mut stack_idx: Seq<int> = Seq::empty();

        let mut j: usize = nums.len() - 1;

        while j > 0
            invariant
                0 <= j < nums.len(),
                min_left.len() == nums.len(),
                forall |idx: int| 0 <= idx < nums.len() ==> min_left@[idx] == spec_min_prefix(nums@, idx),
                stack_non_increasing(stack@),
                stack_idx.len() == stack.len(),
                forall |t: int| 0 <= t < stack.len() ==>
                    j < #[trigger] stack_idx[t] && stack_idx[t] < nums.len() && nums@[stack_idx[t]] == stack@[t],
                forall |k: int| j < k < nums.len() && #[trigger] nums@[k] > spec_min_prefix(nums@, j as int) ==>
                    value_in_stack(stack@, nums@[k]),
                forall |j2: int| j < j2 < nums.len() ==> !#[trigger] has_132_at(nums@, j2),
            decreases j
        {
            let current = nums[j];
            let l_min = min_left[j - 1];

            proof {
                lemma_min_prefix_mono(nums@, j - 1, j as int);
                assert(spec_min_prefix(nums@, j as int) <= l_min);
            }

            while stack.len() > 0 && *stack.last().unwrap() <= l_min
                invariant
                    0 < j < nums.len(),
                    l_min == spec_min_prefix(nums@, j - 1),
                    stack_non_increasing(stack@),
                    stack_idx.len() == stack.len(),
                    forall |t: int| 0 <= t < stack.len() ==>
                        j < #[trigger] stack_idx[t] && stack_idx[t] < nums.len() && nums@[stack_idx[t]] == stack@[t],
                    forall |k: int| j < k < nums.len() && #[trigger] nums@[k] > l_min ==>
                        value_in_stack(stack@, nums@[k]),
                decreases stack.len()
            {
                let ghost old_stack = stack@;
                stack.pop();
                proof {
                    stack_idx = stack_idx.drop_last();
                    assert forall |k: int| j < k < nums.len() && #[trigger] nums@[k] > l_min
                        implies value_in_stack(stack@, nums@[k])
                    by {
                        lemma_in_stack_after_pop(old_stack, stack@, nums@[k]);
                    };
                }
            }

            if current > l_min {
                if stack.len() > 0 && *stack.last().unwrap() < current {
                    proof {
                        lemma_min_prefix_props(nums@, j - 1);
                        let i = choose |i: int| 0 <= i <= j - 1 && nums@[i] == l_min;
                        let last_t = stack.len() - 1;
                        let k = stack_idx[last_t];
                        assert(0 <= i < j as int && (j as int) < k && k < nums.len());
                        assert(nums@[i] < nums@[k] && nums@[k] < nums@[j as int]);
                    }
                    return true;
                }
                proof {
                    lemma_min_prefix_props(nums@, j - 1);
                    assert(!has_132_at(nums@, j as int)) by {
                        if has_132_at(nums@, j as int) {
                            let (i, k) = choose |i: int, k: int|
                                0 <= i < j as int && (j as int) < k && k < nums.len()
                                && nums@[i] < nums@[k] && nums@[k] < nums@[j as int];
                            assert(l_min <= nums@[i]);
                            assert(nums@[k] > l_min);
                            assert(value_in_stack(stack@, nums@[k]));
                            lemma_in_stack_ge_last(stack@, nums@[k]);
                            assert(stack.len() > 0 && nums@[k] >= stack@[stack.len() - 1]);
                            assert(false);
                        }
                    };
                }
                let ghost old_stack = stack@;
                stack.push(current);
                proof {
                    stack_idx = stack_idx.push(j as int);
                    assert forall |k: int| j - 1 < k < nums.len() && #[trigger] nums@[k] > l_min
                        implies value_in_stack(stack@, nums@[k])
                    by {
                        if k == j as int {
                            lemma_in_stack_after_push(old_stack, stack@, current, nums@[k]);
                        } else {
                            lemma_in_stack_after_push(old_stack, stack@, current, nums@[k]);
                        }
                    };
                }
            } else {
                proof {
                    lemma_min_prefix_props(nums@, j - 1);
                    assert(!has_132_at(nums@, j as int)) by {
                        if has_132_at(nums@, j as int) {
                            let (i, k) = choose |i: int, k: int|
                                0 <= i < j as int && (j as int) < k && k < nums.len()
                                && nums@[i] < nums@[k] && nums@[k] < nums@[j as int];
                            assert(l_min <= nums@[i]);
                            assert(false);
                        }
                    };
                }
            }
            j -= 1;
        }
        
        proof {
            assert(!(exists |i: int, j: int, k: int|
                0 <= i < j < k < nums.len() &&
                #[trigger] nums[i] < #[trigger] nums[k] < #[trigger] nums[j])) by {
                if exists |i: int, j: int, k: int|
                    0 <= i < j < k < nums.len() &&
                    #[trigger] nums[i] < #[trigger] nums[k] < #[trigger] nums[j]
                {
                    let (i, j2, k) = choose |i: int, j2: int, k: int|
                        0 <= i < j2 < k < nums.len() &&
                        nums@[i] < nums@[k] && nums@[k] < nums@[j2];
                    assert(has_132_at(nums@, j2));
                    assert(0 < j2 < nums.len());
                    assert(!has_132_at(nums@, j2));
                }
            };
        }
        false
    }
}
}
