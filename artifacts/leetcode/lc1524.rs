use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn subarray_sum(s: Seq<i32>, i: int, j: int) -> int
    decreases j - i + 1,
{
    if i > j { 0 }
    else { subarray_sum(s, i, j - 1) + s[j] as int }
}

pub open spec fn count_odd_ending(s: Seq<i32>, end_idx: int, k: int) -> int
    decreases k + 1,
{
    if k < 0 { 0 }
    else {
        count_odd_ending(s, end_idx, k - 1)
        + if subarray_sum(s, k, end_idx) % 2 != 0 { 1 as int } else { 0 as int }
    }
}

pub open spec fn count_odd_subarrays(s: Seq<i32>, n: int) -> int
    decreases n,
{
    if n <= 0 { 0 }
    else {
        count_odd_subarrays(s, n - 1) + count_odd_ending(s, n - 1, n - 1)
    }
}

proof fn lemma_count_odd_ending_step(s: Seq<i32>, end_idx: int, k: int)
    requires
        0 <= end_idx < s.len(),
        -1 <= k < end_idx,
    ensures
        s[end_idx] as int % 2 == 0 ==>
            count_odd_ending(s, end_idx, k) == count_odd_ending(s, end_idx - 1, k),
        s[end_idx] as int % 2 != 0 ==>
            count_odd_ending(s, end_idx, k) + count_odd_ending(s, end_idx - 1, k) == k + 1,
    decreases k + 1,
{
    if k >= 0 {
        lemma_count_odd_ending_step(s, end_idx, k - 1);
        assert(subarray_sum(s, k, end_idx) == subarray_sum(s, k, end_idx - 1) + s[end_idx] as int);
    }
}

proof fn lemma_mod_add(a: int, b: int)
    requires
        0 <= a,
        0 <= b <= 100_000,
    ensures
        ((a % 1_000_000_007) + b) % 1_000_000_007 == (a + b) % 1_000_000_007,
{
    let m: int = 1_000_000_007;
    let q = a / m;
    let r = a % m;
    assert(a == q * m + r);
    assert(0 <= r < m);
    if r + b < m {
        assert((r + b) % m == r + b);
        assert((q * m + (r + b)) % m == r + b);
    } else {
        assert(m <= r + b < 2 * m);
        assert((r + b) % m == r + b - m);
        assert(a + b == (q + 1) * m + (r + b - m));
        assert(((q + 1) * m + (r + b - m)) % m == r + b - m);
    }
}

impl Solution {
    pub fn num_of_subarrays(arr: Vec<i32>) -> (res: i32)
        requires
            1 <= arr.len() <= 100_000,
            forall |i: int| 0 <= i < arr.len() ==> 1 <= #[trigger] arr[i] <= 100,
        ensures
            0 <= res < 1_000_000_007,
            res as int == count_odd_subarrays(arr@, arr.len() as int) % 1_000_000_007,
    {
        let mut odd: i64 = 0;
        let mut even: i64 = 0;
        let mut res: i64 = 0;
        let mut i: usize = 0;
        while i < arr.len()
            invariant
                1 <= arr.len() <= 100_000,
                0 <= i <= arr.len(),
                0 <= odd <= i as i64,
                0 <= even <= i as i64,
                odd + even == i as i64,
                i > 0 ==> odd as int == count_odd_ending(arr@, i - 1, i - 1),
                0 <= res < 1_000_000_007,
                count_odd_subarrays(arr@, i as int) >= 0,
                res as int == count_odd_subarrays(arr@, i as int) % 1_000_000_007,
                forall |k: int| 0 <= k < arr.len() ==> 1 <= #[trigger] arr[k] <= 100,
            decreases arr.len() - i,
        {
            proof {
                lemma_count_odd_ending_step(arr@, i as int, i as int - 1);
                assert(subarray_sum(arr@, i as int, i as int - 1) == 0);
                assert(subarray_sum(arr@, i as int, i as int) == arr@[i as int] as int);
                assert(count_odd_ending(arr@, i as int, i as int) ==
                    count_odd_ending(arr@, i as int, i as int - 1)
                    + if subarray_sum(arr@, i as int, i as int) % 2 != 0 { 1 as int } else { 0 as int });
                if i == 0 {
                    assert(count_odd_ending(arr@, 0, -1) == 0);
                }
            }
            if arr[i] % 2 == 0 {
                even = even + 1;
            } else {
                let tmp = odd;
                odd = even + 1;
                even = tmp;
            }
            proof {
                assert(odd as int == count_odd_ending(arr@, i as int, i as int));
                assert(count_odd_subarrays(arr@, (i + 1) as int) ==
                    count_odd_subarrays(arr@, i as int) + count_odd_ending(arr@, i as int, i as int));
                lemma_mod_add(count_odd_subarrays(arr@, i as int), odd as int);
            }
            res = (res + odd) % 1_000_000_007i64;
            i = i + 1;
        }
        res as i32
    }
}

}
