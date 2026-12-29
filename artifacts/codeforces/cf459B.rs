use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn abs_diff(a: int, b: int) -> int {
    if a >= b { a - b } else { b - a }
}

pub open spec fn is_minimum(nums: Seq<i64>, mn: int) -> bool {
    nums.len() > 0
        && exists|i: int| 0 <= i < nums.len() && nums[i] as int == mn
        && forall|j: int| 0 <= j < nums.len() ==> mn <= #[trigger] nums[j] as int
}

pub open spec fn is_maximum(nums: Seq<i64>, mx: int) -> bool {
    nums.len() > 0
        && exists|i: int| 0 <= i < nums.len() && nums[i] as int == mx
        && forall|j: int| 0 <= j < nums.len() ==> #[trigger] nums[j] as int <= mx
}

pub open spec fn count_value_up_to(nums: Seq<i64>, value: int, end: int) -> nat
    recommends 0 <= end <= nums.len(),
    decreases end,
{
    if end <= 0 {
        0
    } else {
        count_value_up_to(nums, value, end - 1)
            + if nums[end - 1] as int == value { 1nat } else { 0nat }
    }
}

pub open spec fn count_value(nums: Seq<i64>, value: int) -> nat {
    count_value_up_to(nums, value, nums.len() as int)
}

pub open spec fn is_extremal_pair_for(nums: Seq<i64>, mn: int, mx: int, i: int, j: int) -> bool {
    &&& 0 <= i < j < nums.len()
    &&& (
        (nums[i] as int == mn && nums[j] as int == mx)
        || (nums[i] as int == mx && nums[j] as int == mn)
    )
}

pub open spec fn count_extremal_pairs_for_with_right(nums: Seq<i64>, mn: int, mx: int, right: int, left_end: int) -> nat
    recommends 0 <= left_end <= right < nums.len(),
    decreases left_end,
{
    if left_end <= 0 {
        0
    } else {
        count_extremal_pairs_for_with_right(nums, mn, mx, right, left_end - 1)
            + if is_extremal_pair_for(nums, mn, mx, left_end - 1, right) { 1nat } else { 0nat }
    }
}

pub open spec fn count_extremal_pairs_for_up_to(nums: Seq<i64>, mn: int, mx: int, end: int) -> nat
    recommends 0 <= end <= nums.len(),
    decreases end,
{
    if end <= 1 {
        0
    } else {
        count_extremal_pairs_for_up_to(nums, mn, mx, end - 1)
            + count_extremal_pairs_for_with_right(nums, mn, mx, end - 1, end - 1)
    }
}

proof fn lemma_count_value_zero(nums: Seq<i64>, val: int, end: int)
    requires
        0 <= end <= nums.len(),
        forall|j: int| 0 <= j < end ==> nums[j] as int != val,
    ensures
        count_value_up_to(nums, val, end) == 0,
    decreases end,
{
    if end > 0 {
        lemma_count_value_zero(nums, val, end - 1);
    }
}

proof fn lemma_count_value_all(nums: Seq<i64>, val: int, end: int)
    requires
        0 <= end <= nums.len(),
        forall|j: int| 0 <= j < end ==> nums[j] as int == val,
    ensures
        count_value_up_to(nums, val, end) == end as nat,
    decreases end,
{
    if end > 0 {
        lemma_count_value_all(nums, val, end - 1);
    }
}

proof fn lemma_count_with_right(nums: Seq<i64>, mn: int, mx: int, right: int, left_end: int)
    requires
        0 <= left_end <= right < nums.len(),
    ensures
        mn == mx ==> (
            count_extremal_pairs_for_with_right(nums, mn, mx, right, left_end)
                == if nums[right] as int == mn { count_value_up_to(nums, mn, left_end) } else { 0nat }
        ),
        mn != mx ==> (
            count_extremal_pairs_for_with_right(nums, mn, mx, right, left_end)
                == if nums[right] as int == mn {
                    count_value_up_to(nums, mx, left_end)
                } else if nums[right] as int == mx {
                    count_value_up_to(nums, mn, left_end)
                } else {
                    0nat
                }
        ),
    decreases left_end,
{
    if left_end > 0 {
        lemma_count_with_right(nums, mn, mx, right, left_end - 1);
    }
}

proof fn lemma_count_extremal_pairs(nums: Seq<i64>, mn: int, mx: int, end: int)
    requires
        0 <= end <= nums.len(),
    ensures
        mn == mx ==> {
            let c = count_value_up_to(nums, mn, end) as int;
            count_extremal_pairs_for_up_to(nums, mn, mx, end) as int == c * (c - 1) / 2
        },
        mn != mx ==> (
            count_extremal_pairs_for_up_to(nums, mn, mx, end) as int
                == (count_value_up_to(nums, mn, end) as int) * (count_value_up_to(nums, mx, end) as int)
        ),
    decreases end,
{
    if end <= 1 {
        assert(count_value_up_to(nums, mn, 0) == 0);
        assert(count_value_up_to(nums, mx, 0) == 0);
        assert(count_extremal_pairs_for_up_to(nums, mn, mx, end) == 0);
        if end == 0 {
            assert(0int * (0int - 1int) / 2 == 0int);
            assert(0int * 0int == 0int);
        } else {
            if mn == mx {
                let c = count_value_up_to(nums, mn, 1) as int;
                assert(c == 0 || c == 1);
                if c == 0 {
                    assert(0int * (0int - 1int) / 2 == 0int);
                } else {
                    assert(1int * (1int - 1int) / 2 == 0int);
                }
            } else {
                let cmn = count_value_up_to(nums, mn, 1) as int;
                let cmx = count_value_up_to(nums, mx, 1) as int;
                assert(cmn == 0 || cmx == 0);
                assert(cmn * cmx == 0) by (nonlinear_arith)
                    requires cmn == 0 || cmx == 0;
            }
        }
    } else {
        lemma_count_extremal_pairs(nums, mn, mx, end - 1);
        lemma_count_with_right(nums, mn, mx, end - 1, end - 1);
        if mn == mx {
            let c = count_value_up_to(nums, mn, end - 1) as int;
            if nums[end - 1] as int == mn {
                let q = c / 2;
                if c % 2 == 0 {
                    assert(c == 2 * q);
                    assert(c * (c - 1) == 2 * (q * (c - 1))) by (nonlinear_arith)
                        requires c == 2 * q;
                    assert((2 * (q * (c - 1))) / 2 == q * (c - 1));
                    assert((c + 1) * c == 2 * (q * (c + 1))) by (nonlinear_arith)
                        requires c == 2 * q;
                    assert((2 * (q * (c + 1))) / 2 == q * (c + 1));
                    assert(q * (c - 1) + c == q * (c + 1)) by (nonlinear_arith)
                        requires c == 2 * q;
                    assert(c * (c - 1) / 2 + c == (c + 1) * c / 2);
                } else {
                    assert(c == 2 * q + 1);
                    assert(c * (c - 1) == 2 * (c * q)) by (nonlinear_arith)
                        requires c == 2 * q + 1;
                    assert((2 * (c * q)) / 2 == c * q);
                    assert((c + 1) * c == 2 * (c * (q + 1))) by (nonlinear_arith)
                        requires c == 2 * q + 1;
                    assert((2 * (c * (q + 1))) / 2 == c * (q + 1));
                    assert(c * q + c == c * (q + 1)) by (nonlinear_arith);
                    assert(c * (c - 1) / 2 + c == (c + 1) * c / 2);
                }
                assert(count_value_up_to(nums, mn, end) as int == c + 1);
            } else {
                assert(count_value_up_to(nums, mn, end) as int == c);
            }
        } else {
            let cmn = count_value_up_to(nums, mn, end - 1) as int;
            let cmx = count_value_up_to(nums, mx, end - 1) as int;
            if nums[end - 1] as int == mn {
                assert(count_value_up_to(nums, mn, end) as int == cmn + 1);
                assert(count_value_up_to(nums, mx, end) as int == cmx);
                assert(cmn * cmx + cmx == (cmn + 1) * cmx) by (nonlinear_arith);
            } else if nums[end - 1] as int == mx {
                assert(count_value_up_to(nums, mn, end) as int == cmn);
                assert(count_value_up_to(nums, mx, end) as int == cmx + 1);
                assert(cmn * cmx + cmn == cmn * (cmx + 1)) by (nonlinear_arith);
            } else {
                assert(count_value_up_to(nums, mn, end) as int == cmn);
                assert(count_value_up_to(nums, mx, end) as int == cmx);
            }
        }
    }
}

impl Solution {
    pub fn max_beauty_and_pair_count(flowers: Vec<i64>) -> (result: (i64, i64))
        requires
            2 <= flowers.len() <= 200_000,
            forall|i: int| 0 <= i < flowers.len() ==> 1 <= #[trigger] flowers[i] <= 1_000_000_000,
        ensures
            exists|mn: int, mx: int| {
                &&& is_minimum(flowers@, mn)
                &&& is_maximum(flowers@, mx)
                &&& result.0 as int == mx - mn
                &&& result.1 as int == count_extremal_pairs_for_up_to(flowers@, mn, mx, flowers.len() as int)
                &&& forall|i: int, j: int|
                    0 <= i < j < flowers.len() ==> (
                        #[trigger] is_extremal_pair_for(flowers@, mn, mx, i, j)
                        <==> abs_diff(flowers[i] as int, flowers[j] as int) == result.0 as int
                    )
            },
    {
        let mut min_val = flowers[0];
        let mut max_val = flowers[0];
        let mut min_count = 1i64;
        let mut max_count = 1i64;
        let mut i = 1usize;
        let ghost mut min_idx: int = 0;
        let ghost mut max_idx: int = 0;
        proof {
            assert(count_value_up_to(flowers@, min_val as int, 0) == 0);
        }
        while i < flowers.len()
            invariant
                2 <= flowers.len() <= 200_000,
                forall|k: int| 0 <= k < flowers.len() ==> 1 <= #[trigger] flowers[k] <= 1_000_000_000,
                1 <= i <= flowers.len(),
                0 <= min_idx < i,
                flowers[min_idx] == min_val,
                0 <= max_idx < i,
                flowers[max_idx] == max_val,
                forall|k: int| 0 <= k < i ==> min_val <= #[trigger] flowers[k] <= max_val,
                1 <= min_count <= i as i64,
                1 <= max_count <= i as i64,
                min_count as nat == count_value_up_to(flowers@, min_val as int, i as int),
                max_count as nat == count_value_up_to(flowers@, max_val as int, i as int),
            decreases flowers.len() - i,
        {
            let x = flowers[i];
            if x < min_val {
                proof {
                    lemma_count_value_zero(flowers@, x as int, i as int);
                    min_idx = i as int;
                }
                min_val = x;
                min_count = 1;
            } else if x == min_val {
                min_count += 1;
            }
            if x > max_val {
                proof {
                    lemma_count_value_zero(flowers@, x as int, i as int);
                    max_idx = i as int;
                }
                max_val = x;
                max_count = 1;
            } else if x == max_val {
                max_count += 1;
            }
            i += 1;
        }
        let diff = max_val - min_val;
        let n = flowers.len() as i64;
        proof {
            assert(0 <= (n as int) * (n as int - 1) <= 200_000 * 200_000) by (nonlinear_arith)
                requires 2 <= n as int <= 200_000;
            assert(0 <= (min_count as int) * (max_count as int) <= 200_000 * 200_000) by (nonlinear_arith)
                requires 1 <= min_count as int <= 200_000, 1 <= max_count as int <= 200_000;
        }
        let pair_count = if min_val == max_val {
            n * (n - 1) / 2
        } else {
            min_count * max_count
        };
        proof {
            let mn = min_val as int;
            let mx = max_val as int;
            assert(0 <= min_idx < flowers.len() && flowers@[min_idx] as int == mn);
            assert(0 <= max_idx < flowers.len() && flowers@[max_idx] as int == mx);
            assert(is_minimum(flowers@, mn));
            assert(is_maximum(flowers@, mx));
            lemma_count_extremal_pairs(flowers@, mn, mx, flowers.len() as int);
            if min_val == max_val {
                lemma_count_value_all(flowers@, mn, flowers.len() as int);
            }
            assert(pair_count as int == count_extremal_pairs_for_up_to(flowers@, mn, mx, flowers.len() as int));
            assert forall|a: int, b: int| 0 <= a < b < flowers.len() implies (
                #[trigger] is_extremal_pair_for(flowers@, mn, mx, a, b)
                <==> abs_diff(flowers[a] as int, flowers[b] as int) == diff as int
            ) by {
                assert(mn <= flowers[a] as int <= mx);
                assert(mn <= flowers[b] as int <= mx);
            }
        }
        (diff, pair_count)
    }
}

}
