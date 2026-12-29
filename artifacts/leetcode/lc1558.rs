use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn pow2(k: nat) -> int
    decreases k,
{
    if k == 0 { 1 } else { 2 * pow2((k - 1) as nat) }
}

proof fn lemma_bit_bounds_pow2(x: int, k: nat)
    requires
        0 <= x < pow2(k),
    ensures
        0 <= Solution::popcount(x) <= Solution::bit_length(x) <= k as int,
    decreases k,
{
    if x == 0 {
    } else {
        assert(k >= 1);
        lemma_bit_bounds_pow2(x / 2, (k - 1) as nat);
    }
}

proof fn lemma_pow2_30()
    ensures
        pow2(30) == 1_073_741_824,
{
    assert(pow2(5) == 32) by (compute);
    assert(pow2(10) == 1024) by (compute);
    assert(pow2(20) == 1048576) by (compute);
    assert(pow2(30) == 1_073_741_824) by (compute);
}

impl Solution {
    
    
    
    pub open spec fn popcount(n: int) -> int
        decreases n,
    {
        if n <= 0 { 0 } else { (n % 2) + Self::popcount(n / 2) }
    }

    
    
    pub open spec fn bit_length(n: int) -> int
        decreases n,
    {
        if n <= 0 { 0 } else { 1 + Self::bit_length(n / 2) }
    }

    pub open spec fn sum_popcount(s: Seq<i32>, end: int) -> int
        decreases end,
    {
        if end <= 0 { 0 } else { Self::sum_popcount(s, end - 1) + Self::popcount(s[end - 1] as int) }
    }

    pub open spec fn max_bit_length(s: Seq<i32>, end: int) -> int
        decreases end,
    {
        if end <= 0 {
            0
        } else {
            let prev = Self::max_bit_length(s, end - 1);
            let curr = Self::bit_length(s[end - 1] as int);
            if curr > prev { curr } else { prev }
        }
    }

    
    
    
    
    
    
    
    
    
    
    
    
    
    
    
    
    
    
    pub fn min_operations(nums: Vec<i32>) -> (result: i32)
        requires
            1 <= nums@.len() <= 100_000,
            forall |i: int| 0 <= i < nums@.len() ==> 0 <= #[trigger] nums@[i] <= 1_000_000_000,
        ensures
            result as int == Self::sum_popcount(nums@, nums@.len() as int) +
                if Self::max_bit_length(nums@, nums@.len() as int) > 0 {
                    Self::max_bit_length(nums@, nums@.len() as int) - 1
                } else {
                    0int
                },
    {
        let mut ones: i32 = 0;
        let mut max_len: i32 = 0;
        let n = nums.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == nums@.len(),
                1 <= n <= 100_000,
                forall |k: int| 0 <= k < nums@.len() ==> 0 <= #[trigger] nums@[k] <= 1_000_000_000,
                ones as int == Self::sum_popcount(nums@, i as int),
                max_len as int == Self::max_bit_length(nums@, i as int),
                0 <= ones as int <= 30 * (i as int),
                0 <= max_len <= 30,
            decreases n - i,
        {
            let mut val = nums[i];
            let ghost orig = val as int;
            proof {
                lemma_pow2_30();
                lemma_bit_bounds_pow2(orig, 30);
            }
            let mut bits: i32 = 0;
            let mut len: i32 = 0;
            while val > 0
                invariant
                    0 <= val <= orig,
                    0 <= Self::popcount(orig) <= Self::bit_length(orig) <= 30,
                    0 <= Self::popcount(val as int) <= Self::bit_length(val as int),
                    bits as int + Self::popcount(val as int) == Self::popcount(orig),
                    len as int + Self::bit_length(val as int) == Self::bit_length(orig),
                    0 <= bits <= len <= 30,
                decreases val,
            {
                proof {
                    lemma_pow2_30();
                    lemma_bit_bounds_pow2((val / 2) as int, 30);
                }
                if val % 2 == 1 {
                    bits = bits + 1;
                }
                val = val / 2;
                len = len + 1;
            }
            ones = ones + bits;
            if len > max_len {
                max_len = len;
            }
            i = i + 1;
        }
        if max_len > 0 {
            ones + max_len - 1
        } else {
            ones
        }
    }
}

}
