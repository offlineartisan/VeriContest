use vstd::arithmetic::div_mod::lemma_mul_mod_noop;
use vstd::prelude::*;

fn main() {}

verus! {

broadcast use vstd::std_specs::hash::group_hash_axioms;

pub struct Solution;

impl Solution {
    pub const MOD: i64 = 1_000_000_007;

    pub open spec fn last_occurrence(nums: Seq<i32>, target: i32, upto: int) -> int
        decreases upto
    {
        if upto <= 0 {
            -1
        } else if nums[upto - 1] == target {
            upto - 1
        } else {
            Self::last_occurrence(nums, target, upto - 1)
        }
    }

    pub open spec fn close_block(nums: Seq<i32>, processed: int, frontier: int) -> int
        recommends
            0 <= processed <= nums.len(),
            -1 <= frontier < nums.len(),
        decreases nums.len() - processed
    {
        if processed >= nums.len() || processed > frontier {
            frontier
        } else {
            let last = Self::last_occurrence(nums, nums[processed], nums.len() as int);
            let new_frontier = if last > frontier { last } else { frontier };
            Self::close_block(nums, processed + 1, new_frontier)
        }
    }

    pub open spec fn block_end(nums: Seq<i32>, start: int) -> int
        recommends
            0 <= start < nums.len(),
    {
        let first = Self::last_occurrence(nums, nums[start], nums.len() as int);
        Self::close_block(nums, start + 1, first)
    }

    pub open spec fn number_of_good_partitions_from(nums: Seq<i32>, start: int) -> int
        recommends
            0 <= start <= nums.len(),
        decreases nums.len() - start
    {
        if start >= nums.len() {
            1
        } else {
            let next = Self::block_end(nums, start) + 1;
            if next <= start || next >= nums.len() {
                1
            } else {
                (2 * Self::number_of_good_partitions_from(nums, next)) % (Self::MOD as int)
            }
        }
    }

    pub open spec fn number_of_good_partitions_spec(nums: Seq<i32>) -> int {
        Self::number_of_good_partitions_from(nums, 0)
    }

    proof fn lemma_last_occurrence_bounds(nums: Seq<i32>, target: i32, upto: int)
        requires
            0 <= upto <= nums.len(),
        ensures
            -1 <= Self::last_occurrence(nums, target, upto) < upto,
        decreases upto,
    {
        if upto > 0 && nums[upto - 1] != target {
            Self::lemma_last_occurrence_bounds(nums, target, upto - 1);
        }
    }

    proof fn lemma_last_occurrence_present(nums: Seq<i32>, k: int, upto: int)
        requires
            0 <= k < upto <= nums.len(),
        ensures
            k <= Self::last_occurrence(nums, nums[k], upto) < upto,
        decreases upto,
    {
        if nums[upto - 1] != nums[k] {
            Self::lemma_last_occurrence_present(nums, k, upto - 1);
        }
    }

    proof fn lemma_close_block_bounds(nums: Seq<i32>, processed: int, frontier: int)
        requires
            0 <= processed <= nums.len(),
            0 <= frontier < nums.len(),
        ensures
            frontier <= Self::close_block(nums, processed, frontier) < nums.len(),
        decreases nums.len() - processed,
    {
        if processed < nums.len() && processed <= frontier {
            Self::lemma_last_occurrence_bounds(nums, nums[processed], nums.len() as int);
            let last = Self::last_occurrence(nums, nums[processed], nums.len() as int);
            let new_frontier = if last > frontier { last } else { frontier };
            Self::lemma_close_block_bounds(nums, processed + 1, new_frontier);
        }
    }

    proof fn lemma_spec_range(nums: Seq<i32>, start: int)
        requires
            0 <= start <= nums.len(),
        ensures
            1 <= Self::number_of_good_partitions_from(nums, start) < Self::MOD as int,
        decreases nums.len() - start,
    {
        if start < nums.len() {
            let next = Self::block_end(nums, start) + 1;
            if next > start && next < nums.len() {
                Self::lemma_spec_range(nums, next);
                let sub = Self::number_of_good_partitions_from(nums, next);
                assert(1 <= (2 * sub) % (Self::MOD as int) < Self::MOD as int) by {
                    if 2 * sub < Self::MOD as int {
                        assert((2 * sub) % (Self::MOD as int) == 2 * sub);
                    } else {
                        assert(2 * sub > Self::MOD as int);
                        assert(2 * sub < 2 * (Self::MOD as int));
                        assert((2 * sub) % (Self::MOD as int) == 2 * sub - Self::MOD as int);
                    }
                }
            }
        }
    }

    proof fn lemma_mod_step(ans: int, sub: int)
        requires
            1 <= ans < Self::MOD as int,
            1 <= sub < Self::MOD as int,
        ensures
            (ans * ((2 * sub) % (Self::MOD as int))) % (Self::MOD as int)
                == (((ans * 2) % (Self::MOD as int)) * sub) % (Self::MOD as int),
            1 <= (ans * 2) % (Self::MOD as int) < Self::MOD as int,
    {
        let m = Self::MOD as int;
        lemma_mul_mod_noop(ans, 2 * sub, m);
        lemma_mul_mod_noop(ans * 2, sub, m);
        assert(ans * (2 * sub) == (ans * 2) * sub) by (nonlinear_arith);
        if ans * 2 < m {
            assert((ans * 2) % m == ans * 2);
        } else {
            assert(ans * 2 > m);
            assert(ans * 2 < 2 * m);
            assert((ans * 2) % m == ans * 2 - m);
        }
    }

    pub fn number_of_good_partitions(nums: Vec<i32>) -> (result: i32)
        requires
            1 <= nums.len() <= 100_000,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1_000_000_000,
        ensures
            1 <= result < Self::MOD,
            result as int == Self::number_of_good_partitions_spec(nums@),
    {
        let n = nums.len();

        let mut last_map: std::collections::HashMap<i32, usize> = std::collections::HashMap::new();
        let mut idx: usize = 0;
        while idx < n
            invariant
                n == nums.len(),
                1 <= n <= 100_000,
                0 <= idx <= n,
                forall |v: i32| last_map@.contains_key(v) <==> Self::last_occurrence(nums@, v, idx as int) >= 0,
                forall |v: i32| last_map@.contains_key(v) ==> last_map@[v] as int == Self::last_occurrence(nums@, v, idx as int),
            decreases n - idx,
        {
            let v = nums[idx];
            last_map.insert(v, idx);
            
            idx += 1;
        }        

        let mut answer: i64 = 1;
        let mut start = 0usize;

        proof {
            Self::lemma_spec_range(nums@, 0);
        }

        while start < n
            invariant
                n == nums.len(),
                1 <= n <= 100_000,
                0 <= start <= n,
                1 <= answer < Self::MOD,
                forall |v: i32| last_map@.contains_key(v) <==> Self::last_occurrence(nums@, v, n as int) >= 0,
                forall |v: i32| last_map@.contains_key(v) ==> last_map@[v] as int == Self::last_occurrence(nums@, v, n as int),
                ((answer as int) * Self::number_of_good_partitions_from(nums@, start as int)) % (Self::MOD as int)
                    == Self::number_of_good_partitions_spec(nums@),
            decreases n - start,
        {
            let old_start = start;

            proof {
                Self::lemma_last_occurrence_present(nums@, start as int, n as int);
            }
            let mut end = *last_map.get(&nums[start]).unwrap();
            let mut i = start + 1;
            
            while i < n && i <= end
                invariant
                    n == nums.len(),
                    1 <= n <= 100_000,
                    old_start == start,
                    0 <= old_start < n,
                    old_start < i <= n,
                    old_start <= end < n,
                    forall |v: i32| last_map@.contains_key(v) <==> Self::last_occurrence(nums@, v, n as int) >= 0,
                    forall |v: i32| last_map@.contains_key(v) ==> last_map@[v] as int == Self::last_occurrence(nums@, v, n as int),
                    Self::close_block(nums@, i as int, end as int) == Self::block_end(nums@, old_start as int),
                decreases n - i,
            {
                let old_end = end;

                proof {
                    Self::lemma_last_occurrence_present(nums@, i as int, n as int);
                }
                let candidate = *last_map.get(&nums[i]).unwrap();
                if candidate > end {
                    end = candidate;
                }
                
                i += 1;
            }
            
            start = end + 1;
            if start < n {
                proof {
                    Self::lemma_spec_range(nums@, start as int);
                    Self::lemma_mod_step(answer as int, Self::number_of_good_partitions_from(nums@, start as int));
                }
                answer = (answer * 2) % Self::MOD;
            } else {
                
            }
        }

        
        answer as i32
    }
}

}
