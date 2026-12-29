use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn is_non_decreasing(s: Seq<i32>) -> bool {
        forall |i: int| 0 < i && i < s.len() ==> s[i - 1] <= #[trigger] s[i]
    }

    pub open spec fn pair_sum(s: Seq<i32>, i: int) -> int {
        if 0 <= i && i + 1 < s.len() {
            s[i] as int + s[i + 1] as int
        } else {
            0
        }
    }

    pub open spec fn pair_sum_i32(s: Seq<i32>, i: int) -> i32 {
        if 0 <= i && i + 1 < s.len() {
            ((s[i] as i64 + s[i + 1] as i64) as i32)
        } else {
            0
        }
    }

    pub open spec fn min_index_prefix(s: Seq<i32>, upto: int) -> int
        decreases upto,
    {
        if s.len() < 2 || upto <= 1 {
            0
        } else {
            let prev = Self::min_index_prefix(s, upto - 1);
            let cur = upto - 1;
            if Self::pair_sum(s, cur) < Self::pair_sum(s, prev) {
                cur
            } else {
                prev
            }
        }
    }

    pub open spec fn min_pair_index(s: Seq<i32>) -> int {
        if s.len() < 2 {
            0
        } else {
            Self::min_index_prefix(s, s.len() - 1)
        }
    }

    pub open spec fn merge_at(s: Seq<i32>, idx: int) -> Seq<i32> {
        if s.len() < 2 {
            s
        } else if 0 <= idx && idx + 1 < s.len() {
            s.subrange(0, idx) + seq![Self::pair_sum_i32(s, idx)] + s.subrange(idx + 2, s.len() as int)
        } else {
            s.subrange(0, 0) + seq![Self::pair_sum_i32(s, 0)] + s.subrange(2, s.len() as int)
        }
    }

    pub open spec fn next_seq(s: Seq<i32>) -> Seq<i32> {
        if s.len() < 2 {
            s
        } else {
            Self::merge_at(s, Self::min_pair_index(s))
        }
    }

    pub open spec fn steps_to_sort_fuel(s: Seq<i32>, fuel: nat) -> nat
        decreases fuel,
    {
        if fuel == 0 || s.len() <= 1 || Self::is_non_decreasing(s) {
            0
        } else {
            1nat + Self::steps_to_sort_fuel(Self::next_seq(s), (fuel - 1) as nat)
        }
    }

    pub open spec fn steps_to_sort(s: Seq<i32>) -> nat {
        Self::steps_to_sort_fuel(s, s.len() as nat)
    }

    fn is_non_decreasing_vec(arr: &Vec<i32>) -> (res: bool)
        ensures
            res == Self::is_non_decreasing(arr@),
    {
        if arr.len() <= 1 {
            return true;
        }
        let mut i: usize = 1;
        while i < arr.len()
            invariant
                1 <= i <= arr.len(),
                forall |k: int| 0 < k && k < i as int ==> arr@[k - 1] <= #[trigger] arr@[k],
            decreases arr.len() - i,
        {
            if arr[i - 1] > arr[i] {
                assert(!Self::is_non_decreasing(arr@)) by {
                    assert(0 < i as int && (i as int) < arr@.len() && !(arr@[i as int - 1] <= arr@[i as int]));
                };
                return false;
            }
            i += 1;
        }
        true
    }

    pub fn minimum_pair_removal(nums: Vec<i32>) -> (result: i32)
        requires
            1 <= nums.len() <= 50,
            forall |i: int| 0 <= i < nums.len() ==> -1000 <= #[trigger] nums[i] <= 1000,
        ensures
            result as int == Self::steps_to_sort(nums@) as int,
    {
        let mut arr = nums;
        let mut ops: usize = 0;
        let mut sorted = Self::is_non_decreasing_vec(&arr);

        while !sorted
            invariant
                1 <= arr.len(),
                ops + arr.len() == nums.len(),
                nums.len() <= 50,
                sorted == Self::is_non_decreasing(arr@),
                ops as nat + Self::steps_to_sort_fuel(arr@, arr.len() as nat) == Self::steps_to_sort(nums@),
            decreases arr.len(),
        {
            let n = arr.len();
            assert(n >= 2);
            let mut best_idx: usize = 0;
            let mut best_sum: i64 = arr[0] as i64 + arr[1] as i64;
            let mut i: usize = 1;
            while i < n - 1
                invariant
                    1 <= i <= n - 1,
                    n == arr.len(),
                    n >= 2,
                    0 <= best_idx < i,
                    best_idx as int == Self::min_index_prefix(arr@, i as int),
                    best_sum as int == Self::pair_sum(arr@, best_idx as int),
                decreases n - 1 - i,
            {
                let cur_sum: i64 = arr[i] as i64 + arr[i + 1] as i64;
                if cur_sum < best_sum {
                    best_idx = i;
                    best_sum = cur_sum;
                }
                i += 1;
            }

            let mut next_arr: Vec<i32> = Vec::new();
            let mut j: usize = 0;
            while j < best_idx
                invariant
                    0 <= j <= best_idx,
                    best_idx + 1 < n,
                    n == arr.len(),
                    next_arr@ =~= arr@.subrange(0, j as int),
                decreases best_idx - j,
            {
                next_arr.push(arr[j]);
                j += 1;
            }
            #[verifier::truncate]
            let merged = (arr[best_idx] as i64 + arr[best_idx + 1] as i64) as i32;
            next_arr.push(merged);
            j = best_idx + 2;
            while j < n
                invariant
                    best_idx + 2 <= j <= n,
                    n == arr.len(),
                    next_arr@ =~= arr@.subrange(0, best_idx as int)
                        + seq![Self::pair_sum_i32(arr@, best_idx as int)]
                        + arr@.subrange(best_idx as int + 2, j as int),
                decreases n - j,
            {
                next_arr.push(arr[j]);
                j += 1;
            }

            proof {
                assert(best_idx as int == Self::min_pair_index(arr@));
                assert(next_arr@ =~= Self::next_seq(arr@));
                assert(next_arr.len() == arr.len() - 1);
                assert(Self::steps_to_sort_fuel(arr@, arr.len() as nat)
                    == 1nat + Self::steps_to_sort_fuel(Self::next_seq(arr@), (arr.len() - 1) as nat));
            }
            arr = next_arr;
            ops += 1;
            sorted = Self::is_non_decreasing_vec(&arr);
        }

        ops as i32
    }
}

}
