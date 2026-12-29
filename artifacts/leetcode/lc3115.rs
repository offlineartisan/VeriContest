use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn is_prime(n: int) -> bool {
        n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 || n == 17 || n == 19
            || n == 23 || n == 29 || n == 31 || n == 37 || n == 41 || n == 43 || n == 47
            || n == 53 || n == 59 || n == 61 || n == 67 || n == 71 || n == 73 || n == 79
            || n == 83 || n == 89 || n == 97
    }

    pub fn is_prime_exec(n: i32) -> (result: bool)
        ensures
            result == Self::is_prime(n as int),
    {
        n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 || n == 17 || n == 19
            || n == 23 || n == 29 || n == 31 || n == 37 || n == 41 || n == 43 || n == 47
            || n == 53 || n == 59 || n == 61 || n == 67 || n == 71 || n == 73 || n == 79
            || n == 83 || n == 89 || n == 97
    }

    pub fn maximum_prime_difference(nums: Vec<i32>) -> (result: i32)
        requires
            1 <= nums.len() <= 300000,
            forall|i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 100,
            exists|i: int| 0 <= i < nums.len() && Self::is_prime(nums[i] as int),
        ensures
            result >= 0,
            exists|i: int, j: int|
                0 <= i <= j < nums.len()
                && Self::is_prime(nums[i] as int)
                && Self::is_prime(nums[j] as int)
                && #[trigger] (j - i) == result,
            forall|i: int, j: int|
                0 <= i <= j < nums.len()
                && Self::is_prime(nums[i] as int)
                && Self::is_prime(nums[j] as int)
                ==> #[trigger] (j - i) <= result,
    {
        let n = nums.len();
        let mut first: usize = 0;
        let mut last: usize = 0;
        let mut found = false;
        let mut idx: usize = 0;

        while idx < n
            invariant
                0 <= idx <= n,
                n == nums.len(),
                1 <= n <= 300000,
                !found ==> forall|i: int| 0 <= i < idx ==> !Self::is_prime(nums@[i] as int),
                found ==> 0 <= first <= last < idx,
                found ==> Self::is_prime(nums@[first as int] as int) && Self::is_prime(nums@[last as int] as int),
                found ==> forall|i: int| 0 <= i < idx && Self::is_prime(nums@[i] as int) ==> first <= i <= last,
            decreases n - idx,
        {
            if Self::is_prime_exec(nums[idx]) {
                if !found {
                    first = idx;
                    last = idx;
                    found = true;
                } else {
                    last = idx;
                }
            }
            idx = idx + 1;
        }

        let mut result: i32 = 0;
        let mut t: usize = first;
        while t < last
            invariant
                0 <= first <= t <= last < n <= 300000,
                result as int == (t - first) as int,
            decreases last - t,
        {
            t = t + 1;
            result = result + 1;
        }

        proof {
            assert(found);
            let fi = first as int;
            let la = last as int;
            assert(0 <= fi <= la < nums.len()
                && Self::is_prime(nums[fi] as int)
                && Self::is_prime(nums[la] as int)
                && (la - fi) == result);
        }

        result
    }
}

}
