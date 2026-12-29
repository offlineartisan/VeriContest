use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn imin(a: int, b: int) -> int {
        if a <= b { a } else { b }
    }

    pub open spec fn sub_or(nums: Seq<i32>, start: int, end: int) -> i32
        decreases end - start,
    {
        if end <= start {
            0i32
        } else {
            Self::sub_or(nums, start, end - 1) | nums[end - 1]
        }
    }

    pub open spec fn min_len_start_upto(nums: Seq<i32>, k: i32, start: int, upto: int) -> int
        decreases upto - start,
    {
        if upto <= start {
            nums.len() as int + 1
        } else {
            let prev = Self::min_len_start_upto(nums, k, start, upto - 1);
            let cand = if Self::sub_or(nums, start, upto) >= k {
                upto - start
            } else {
                nums.len() as int + 1
            };
            Self::imin(prev, cand)
        }
    }

    pub open spec fn min_len_prefix(nums: Seq<i32>, k: i32, processed: int) -> int
        decreases processed,
    {
        if processed <= 0 {
            nums.len() as int + 1
        } else {
            let prev = Self::min_len_prefix(nums, k, processed - 1);
            let cur = Self::min_len_start_upto(nums, k, processed - 1, nums.len() as int);
            Self::imin(prev, cur)
        }
    }

    pub open spec fn minimum_subarray_length_spec(nums: Seq<i32>, k: i32) -> int {
        let best = Self::min_len_prefix(nums, k, nums.len() as int);
        if best <= nums.len() as int { best } else { -1 }
    }
}

pub open spec fn bit_set(x: i32, b: u32) -> bool {
    (x >> b) & 1 == 1
}

fn bit_set_exec(x: i32, b: u32) -> (result: bool)
    requires 0 <= x, b < 30,
    ensures result == bit_set(x, b),
{
    (x >> b) & 1 == 1
}

proof fn lemma_or_bounds(a: i32, b: i32)
    requires
        0 <= a < 1_073_741_824i32,
        0 <= b < 1_073_741_824i32,
    ensures
        0 <= (a | b) < 1_073_741_824i32,
        a <= (a | b),
        b <= (a | b),
{
    assert(0 <= (a | b) && (a | b) < 1_073_741_824i32 && a <= (a | b) && b <= (a | b)) by (bit_vector)
        requires
            0 <= a && a < 1_073_741_824i32,
            0 <= b && b < 1_073_741_824i32;
}

proof fn lemma_or_bit(a: i32, b: i32, k: u32)
    requires
        0 <= a < 1_073_741_824i32,
        0 <= b < 1_073_741_824i32,
        k < 30,
    ensures
        bit_set(a | b, k) <==> (bit_set(a, k) || bit_set(b, k)),
{
    assert((((a | b) >> k) & 1 == 1) <==> ((((a >> k) & 1 == 1)) || (((b >> k) & 1 == 1)))) by (bit_vector)
        requires
            0 <= a && a < 1_073_741_824i32,
            0 <= b && b < 1_073_741_824i32,
            k < 30;
}

proof fn lemma_set_bit_step(cur: i32, b: u32, j: u32)
    requires
        0 <= cur < 1_073_741_824i32,
        b < 30,
        j < 30,
    ensures
        0 <= (cur | (1i32 << b)) < 1_073_741_824i32,
        bit_set(cur | (1i32 << b), j) <==> (bit_set(cur, j) || j == b),
{
    assert(0 <= (cur | (1i32 << b)) && (cur | (1i32 << b)) < 1_073_741_824i32
        && ((((cur | (1i32 << b)) >> j) & 1 == 1) <==> ((((cur >> j) & 1 == 1)) || j == b))) by (bit_vector)
        requires
            0 <= cur && cur < 1_073_741_824i32,
            b < 30,
            j < 30;
}

proof fn lemma_same_bits_eq(a: i32, b: i32)
    requires
        0 <= a < 1_073_741_824i32,
        0 <= b < 1_073_741_824i32,
        forall |k: u32| k < 30 ==> bit_set(a, k) == bit_set(b, k),
    ensures
        a == b,
{
    assert(
        (((a >> 0u32) & 1 == 1) == ((b >> 0u32) & 1 == 1))
        && (((a >> 1u32) & 1 == 1) == ((b >> 1u32) & 1 == 1))
        && (((a >> 2u32) & 1 == 1) == ((b >> 2u32) & 1 == 1))
        && (((a >> 3u32) & 1 == 1) == ((b >> 3u32) & 1 == 1))
        && (((a >> 4u32) & 1 == 1) == ((b >> 4u32) & 1 == 1))
        && (((a >> 5u32) & 1 == 1) == ((b >> 5u32) & 1 == 1))
        && (((a >> 6u32) & 1 == 1) == ((b >> 6u32) & 1 == 1))
        && (((a >> 7u32) & 1 == 1) == ((b >> 7u32) & 1 == 1))
        && (((a >> 8u32) & 1 == 1) == ((b >> 8u32) & 1 == 1))
        && (((a >> 9u32) & 1 == 1) == ((b >> 9u32) & 1 == 1))
        && (((a >> 10u32) & 1 == 1) == ((b >> 10u32) & 1 == 1))
        && (((a >> 11u32) & 1 == 1) == ((b >> 11u32) & 1 == 1))
        && (((a >> 12u32) & 1 == 1) == ((b >> 12u32) & 1 == 1))
        && (((a >> 13u32) & 1 == 1) == ((b >> 13u32) & 1 == 1))
        && (((a >> 14u32) & 1 == 1) == ((b >> 14u32) & 1 == 1))
        && (((a >> 15u32) & 1 == 1) == ((b >> 15u32) & 1 == 1))
        && (((a >> 16u32) & 1 == 1) == ((b >> 16u32) & 1 == 1))
        && (((a >> 17u32) & 1 == 1) == ((b >> 17u32) & 1 == 1))
        && (((a >> 18u32) & 1 == 1) == ((b >> 18u32) & 1 == 1))
        && (((a >> 19u32) & 1 == 1) == ((b >> 19u32) & 1 == 1))
        && (((a >> 20u32) & 1 == 1) == ((b >> 20u32) & 1 == 1))
        && (((a >> 21u32) & 1 == 1) == ((b >> 21u32) & 1 == 1))
        && (((a >> 22u32) & 1 == 1) == ((b >> 22u32) & 1 == 1))
        && (((a >> 23u32) & 1 == 1) == ((b >> 23u32) & 1 == 1))
        && (((a >> 24u32) & 1 == 1) == ((b >> 24u32) & 1 == 1))
        && (((a >> 25u32) & 1 == 1) == ((b >> 25u32) & 1 == 1))
        && (((a >> 26u32) & 1 == 1) == ((b >> 26u32) & 1 == 1))
        && (((a >> 27u32) & 1 == 1) == ((b >> 27u32) & 1 == 1))
        && (((a >> 28u32) & 1 == 1) == ((b >> 28u32) & 1 == 1))
        && (((a >> 29u32) & 1 == 1) == ((b >> 29u32) & 1 == 1))
        ==> a == b
    ) by (bit_vector)
        requires
            0 <= a && a < 1_073_741_824i32,
            0 <= b && b < 1_073_741_824i32;
    assert(bit_set(a, 0u32) == bit_set(b, 0u32));
    assert(bit_set(a, 1u32) == bit_set(b, 1u32));
    assert(bit_set(a, 2u32) == bit_set(b, 2u32));
    assert(bit_set(a, 3u32) == bit_set(b, 3u32));
    assert(bit_set(a, 4u32) == bit_set(b, 4u32));
    assert(bit_set(a, 5u32) == bit_set(b, 5u32));
    assert(bit_set(a, 6u32) == bit_set(b, 6u32));
    assert(bit_set(a, 7u32) == bit_set(b, 7u32));
    assert(bit_set(a, 8u32) == bit_set(b, 8u32));
    assert(bit_set(a, 9u32) == bit_set(b, 9u32));
    assert(bit_set(a, 10u32) == bit_set(b, 10u32));
    assert(bit_set(a, 11u32) == bit_set(b, 11u32));
    assert(bit_set(a, 12u32) == bit_set(b, 12u32));
    assert(bit_set(a, 13u32) == bit_set(b, 13u32));
    assert(bit_set(a, 14u32) == bit_set(b, 14u32));
    assert(bit_set(a, 15u32) == bit_set(b, 15u32));
    assert(bit_set(a, 16u32) == bit_set(b, 16u32));
    assert(bit_set(a, 17u32) == bit_set(b, 17u32));
    assert(bit_set(a, 18u32) == bit_set(b, 18u32));
    assert(bit_set(a, 19u32) == bit_set(b, 19u32));
    assert(bit_set(a, 20u32) == bit_set(b, 20u32));
    assert(bit_set(a, 21u32) == bit_set(b, 21u32));
    assert(bit_set(a, 22u32) == bit_set(b, 22u32));
    assert(bit_set(a, 23u32) == bit_set(b, 23u32));
    assert(bit_set(a, 24u32) == bit_set(b, 24u32));
    assert(bit_set(a, 25u32) == bit_set(b, 25u32));
    assert(bit_set(a, 26u32) == bit_set(b, 26u32));
    assert(bit_set(a, 27u32) == bit_set(b, 27u32));
    assert(bit_set(a, 28u32) == bit_set(b, 28u32));
    assert(bit_set(a, 29u32) == bit_set(b, 29u32));
}

proof fn lemma_sub_or_props(nums: Seq<i32>, start: int, end: int)
    requires
        0 <= start <= end <= nums.len(),
        forall |i: int| 0 <= i < nums.len() ==> 0 <= #[trigger] nums[i] <= 1_000_000_000,
    ensures
        0 <= Solution::sub_or(nums, start, end) < 1_073_741_824i32,
        forall |b: u32| b < 30 ==>
            (bit_set(Solution::sub_or(nums, start, end), b)
                <==> exists |i: int| start <= i < end && bit_set(nums[i], b)),
    decreases end - start,
{
    if end == start {
        assert forall |b: u32| b < 30 implies !bit_set(0i32, b) by {
            assert(((0i32 >> b) & 1) == 0) by (bit_vector) requires b < 30;
        }
    } else {
        lemma_sub_or_props(nums, start, end - 1);
        let prev = Solution::sub_or(nums, start, end - 1);
        let last = nums[end - 1];
        lemma_or_bounds(prev, last);
        assert forall |b: u32| b < 30 implies
            (bit_set(prev | last, b) <==> exists |i: int| start <= i < end && bit_set(nums[i], b))
        by {
            lemma_or_bit(prev, last, b);
            if bit_set(prev | last, b) {
                if bit_set(last, b) {
                    assert(start <= end - 1 < end && bit_set(nums[end - 1], b));
                } else {
                    let i = choose |i: int| start <= i < end - 1 && bit_set(nums[i], b);
                    assert(start <= i < end && bit_set(nums[i], b));
                }
            }
            if exists |i: int| start <= i < end && bit_set(nums[i], b) {
                let i = choose |i: int| start <= i < end && bit_set(nums[i], b);
                if i == end - 1 {
                    assert(bit_set(last, b));
                } else {
                    assert(start <= i < end - 1 && bit_set(nums[i], b));
                    assert(bit_set(prev, b));
                }
            }
        }
    }
}

proof fn lemma_sub_or_shrink_left(nums: Seq<i32>, l: int, e: int)
    requires
        0 <= l < e <= nums.len(),
        forall |i: int| 0 <= i < nums.len() ==> 0 <= #[trigger] nums[i] <= 1_000_000_000,
    ensures
        Solution::sub_or(nums, l + 1, e) <= Solution::sub_or(nums, l, e),
{
    lemma_sub_or_props(nums, l + 1, e);
    lemma_sub_or_props(nums, l, e);
    let a = Solution::sub_or(nums, l + 1, e);
    let b = Solution::sub_or(nums, l, e);
    let x = nums[l];
    lemma_or_bounds(a, x);
    assert forall |k: u32| k < 30 implies bit_set(a | x, k) == bit_set(b, k) by {
        lemma_or_bit(a, x, k);
        if bit_set(a | x, k) {
            if bit_set(x, k) {
                assert(l <= l < e && bit_set(nums[l], k));
            } else {
                let i = choose |i: int| l + 1 <= i < e && bit_set(nums[i], k);
                assert(l <= i < e && bit_set(nums[i], k));
            }
        }
        if bit_set(b, k) {
            let i = choose |i: int| l <= i < e && bit_set(nums[i], k);
            if i == l {
                assert(bit_set(x, k));
            } else {
                assert(l + 1 <= i < e && bit_set(nums[i], k));
                assert(bit_set(a, k));
            }
        }
    }
    lemma_same_bits_eq(a | x, b);
}

proof fn lemma_filter_push(s: Seq<i32>, x: i32, b: u32)
    ensures
        s.push(x).filter(|v: i32| bit_set(v, b)).len()
            == s.filter(|v: i32| bit_set(v, b)).len() + (if bit_set(x, b) { 1nat } else { 0nat }),
{
    let pred = |v: i32| bit_set(v, b);
    s.lemma_filter_push(x, pred);
}

proof fn lemma_filter_pop_front(s: Seq<i32>, b: u32)
    requires
        s.len() > 0,
    ensures
        s.filter(|v: i32| bit_set(v, b)).len()
            == (if bit_set(s[0], b) { 1nat } else { 0nat })
                + s.subrange(1, s.len() as int).filter(|v: i32| bit_set(v, b)).len(),
    decreases s.len(),
{
    let pred = |v: i32| bit_set(v, b);
    if s.len() == 1 {
        assert(s =~= Seq::<i32>::empty().push(s[0]));
        assert(s.subrange(1, 1) =~= Seq::<i32>::empty());
        Seq::<i32>::empty().lemma_filter_push(s[0], pred);
    } else {
        let prefix = s.drop_last();
        let last = s.last();
        let tail = s.subrange(1, s.len() as int);
        let prefix_tail = prefix.subrange(1, prefix.len() as int);
        assert(s =~= prefix.push(last));
        assert(tail =~= prefix_tail.push(last));
        assert(prefix[0] == s[0]);
        prefix.lemma_filter_push(last, pred);
        prefix_tail.lemma_filter_push(last, pred);
        lemma_filter_pop_front(prefix, b);
    }
}

proof fn lemma_filter_len_pos_iff_exists(s: Seq<i32>, b: u32)
    ensures
        (s.filter(|v: i32| bit_set(v, b)).len() > 0)
            <==> (exists |i: int| 0 <= i < s.len() && bit_set(s[i], b)),
    decreases s.len(),
{
    let pred = |v: i32| bit_set(v, b);
    if s.len() == 0 {
    } else {
        let prefix = s.drop_last();
        let last = s.last();
        assert(s =~= prefix.push(last));
        prefix.lemma_filter_push(last, pred);
        lemma_filter_len_pos_iff_exists(prefix, b);
        if s.filter(pred).len() > 0 {
            if bit_set(last, b) {
                assert(0 <= s.len() - 1 < s.len() && bit_set(s[s.len() - 1], b));
            } else {
                let i = choose |i: int| 0 <= i < prefix.len() && bit_set(prefix[i], b);
                assert(0 <= i < s.len() && bit_set(s[i], b));
            }
        }
        if exists |i: int| 0 <= i < s.len() && bit_set(s[i], b) {
            let i = choose |i: int| 0 <= i < s.len() && bit_set(s[i], b);
            if i == s.len() - 1 {
                assert(bit_set(last, b));
            } else {
                assert(0 <= i < prefix.len() && bit_set(prefix[i], b));
            }
        }
    }
}

proof fn lemma_min_len_start_none(nums: Seq<i32>, k: i32, start: int, upto: int)
    requires
        0 <= start <= upto <= nums.len(),
        forall |e: int| start < e <= upto ==> #[trigger] Solution::sub_or(nums, start, e) < k,
    ensures
        Solution::min_len_start_upto(nums, k, start, upto) == nums.len() as int + 1,
    decreases upto - start,
{
    if upto > start {
        lemma_min_len_start_none(nums, k, start, upto - 1);
    }
}

proof fn lemma_min_len_start_found(nums: Seq<i32>, k: i32, start: int, r: int, upto: int)
    requires
        0 <= start < r <= upto <= nums.len(),
        Solution::min_len_start_upto(nums, k, start, r) == r - start,
    ensures
        Solution::min_len_start_upto(nums, k, start, upto) == r - start,
    decreases upto - r,
{
    if upto > r {
        lemma_min_len_start_found(nums, k, start, r, upto - 1);
    }
}

proof fn lemma_min_len_prefix_le(nums: Seq<i32>, k: i32, processed: int)
    requires
        0 <= processed <= nums.len(),
    ensures
        1 <= Solution::min_len_prefix(nums, k, processed) <= nums.len() as int + 1,
    decreases processed,
{
    if processed > 0 {
        lemma_min_len_prefix_le(nums, k, processed - 1);
        lemma_min_len_start_bounds(nums, k, processed - 1, nums.len() as int);
    }
}

proof fn lemma_min_len_start_bounds(nums: Seq<i32>, k: i32, start: int, upto: int)
    requires
        0 <= start <= upto <= nums.len(),
    ensures
        1 <= Solution::min_len_start_upto(nums, k, start, upto) <= nums.len() as int + 1,
    decreases upto - start,
{
    if upto > start {
        lemma_min_len_start_bounds(nums, k, start, upto - 1);
    }
}

impl Solution {
    pub fn minimum_subarray_length(nums: Vec<i32>, k: i32) -> (result: i32)
        requires
            1 <= nums.len() <= 200000,
            forall |i: int| 0 <= i < nums.len() ==> 0 <= #[trigger] nums[i] <= 1_000_000_000,
            0 <= k <= 1_000_000_000,
        ensures
            result as int == Self::minimum_subarray_length_spec(nums@, k),
    {
        let n = nums.len();

        let mut cnt: Vec<i32> = Vec::new();
        let mut bi: usize = 0;
        while bi < 30
            invariant
                0 <= bi <= 30,
                cnt@.len() == bi,
                forall |j: int| 0 <= j < bi ==> #[trigger] cnt@[j] == 0,
            decreases 30 - bi,
        {
            cnt.push(0);
            bi += 1;
        }

        let mut l: usize = 0;
        let mut r: usize = 0;
        let mut window_or: i32 = 0;
        let mut best: i32 = (n as i32) + 1;

        while l < n
            invariant
                0 <= l <= r <= n,
                n == nums.len(),
                1 <= n <= 200000,
                0 <= k <= 1_000_000_000,
                forall |i: int| 0 <= i < nums.len() ==> 0 <= #[trigger] nums[i] <= 1_000_000_000,
                cnt@.len() == 30,
                forall |b: int| 0 <= b < 30 ==>
                    #[trigger] cnt@[b] as nat
                        == nums@.subrange(l as int, r as int).filter(|v: i32| bit_set(v, b as u32)).len(),
                forall |b: int| 0 <= b < 30 ==> 0 <= #[trigger] cnt@[b] && cnt@[b] <= (r - l) as int,
                window_or == Self::sub_or(nums@, l as int, r as int),
                forall |e: int| l < e < r ==> #[trigger] Self::sub_or(nums@, l as int, e) < k,
                1 <= best <= n + 1,
                best as int == Self::min_len_prefix(nums@, k, l as int),
            decreases n - l,
        {
            while r < n && !(r > l && window_or >= k)
                invariant
                    0 <= l <= r <= n,
                    l < n,
                    n == nums.len(),
                    1 <= n <= 200000,
                    0 <= k <= 1_000_000_000,
                    forall |i: int| 0 <= i < nums.len() ==> 0 <= #[trigger] nums[i] <= 1_000_000_000,
                    cnt@.len() == 30,
                    forall |b: int| 0 <= b < 30 ==>
                        #[trigger] cnt@[b] as nat
                            == nums@.subrange(l as int, r as int).filter(|v: i32| bit_set(v, b as u32)).len(),
                    forall |b: int| 0 <= b < 30 ==> 0 <= #[trigger] cnt@[b] && cnt@[b] <= (r - l) as int,
                    window_or == Self::sub_or(nums@, l as int, r as int),
                    forall |e: int| l < e < r ==> #[trigger] Self::sub_or(nums@, l as int, e) < k,
                decreases n - r,
            {
                let old_r = r;
                let x = nums[r];
                let mut b: usize = 0;
                while b < 30
                    invariant
                        0 <= b <= 30,
                        0 <= l <= r < n,
                        n == nums.len(),
                        1 <= n <= 200000,
                        x == nums@[r as int],
                        0 <= x <= 1_000_000_000,
                        cnt@.len() == 30,
                        forall |j: int| 0 <= j < b ==>
                            #[trigger] cnt@[j] as nat
                                == nums@.subrange(l as int, r as int + 1).filter(|v: i32| bit_set(v, j as u32)).len(),
                        forall |j: int| b <= j < 30 ==>
                            #[trigger] cnt@[j] as nat
                                == nums@.subrange(l as int, r as int).filter(|v: i32| bit_set(v, j as u32)).len(),
                        forall |j: int| 0 <= j < b ==> 0 <= #[trigger] cnt@[j] && cnt@[j] <= (r - l) as int + 1,
                        forall |j: int| b <= j < 30 ==> 0 <= #[trigger] cnt@[j] && cnt@[j] <= (r - l) as int,
                    decreases 30 - b,
                {
                    let bit_here = bit_set_exec(x, b as u32);
                    if bit_here {
                        cnt.set(b, cnt[b] + 1);
                    }
                    proof {
                        assert(nums@.subrange(l as int, r as int + 1) =~= nums@.subrange(l as int, r as int).push(x));
                        lemma_filter_push(nums@.subrange(l as int, r as int), x, b as u32);
                    }
                    b += 1;
                }
                window_or = window_or | x;
                r += 1;
            }

            let old_best = best;
            proof {
                assert(l < r <= n);
                lemma_min_len_start_none(nums@, k, l as int, r as int - 1);
            }
            if window_or >= k {
                proof {
                    assert(Self::min_len_start_upto(nums@, k, l as int, r as int) == (r - l) as int);
                    lemma_min_len_start_found(nums@, k, l as int, r as int, n as int);
                }
                let candidate: i32 = (r - l) as i32;
                if candidate < best {
                    best = candidate;
                } else {
                    best = old_best;
                }
            } else {
                proof {
                    assert(r == n);
                    lemma_min_len_start_none(nums@, k, l as int, n as int);
                }
                best = old_best;
            }

            let removed = nums[l];
            let old_l = l;
            let mut b2: usize = 0;
            while b2 < 30
                invariant
                    0 <= b2 <= 30,
                    0 <= l < r <= n,
                    n == nums.len(),
                    1 <= n <= 200000,
                    removed == nums@[l as int],
                    0 <= removed <= 1_000_000_000,
                    cnt@.len() == 30,
                    forall |j: int| 0 <= j < b2 ==>
                        #[trigger] cnt@[j] as nat
                            == nums@.subrange(l as int + 1, r as int).filter(|v: i32| bit_set(v, j as u32)).len(),
                    forall |j: int| b2 <= j < 30 ==>
                        #[trigger] cnt@[j] as nat
                            == nums@.subrange(l as int, r as int).filter(|v: i32| bit_set(v, j as u32)).len(),
                    forall |j: int| 0 <= j < b2 ==> 0 <= #[trigger] cnt@[j] && cnt@[j] <= (r - l - 1) as int,
                    forall |j: int| b2 <= j < 30 ==> 0 <= #[trigger] cnt@[j] && cnt@[j] <= (r - l) as int,
                decreases 30 - b2,
            {
                let bit_here = bit_set_exec(removed, b2 as u32);
                proof {
                    let s = nums@.subrange(l as int, r as int);
                    assert(s.len() > 0 && s[0] == removed);
                    assert(s.subrange(1, s.len() as int) =~= nums@.subrange(l as int + 1, r as int));
                    lemma_filter_pop_front(s, b2 as u32);
                    assert(nums@.subrange(l as int + 1, r as int).filter(|v: i32| bit_set(v, b2 as u32)).len()
                        <= (r - l - 1) as nat);
                }
                if bit_here {
                    cnt.set(b2, cnt[b2] - 1);
                }
                b2 += 1;
            }

            let mut new_or: i32 = 0;
            let mut b3: usize = 0;
            proof {
                assert forall |j: u32| j < 30 implies !#[trigger] bit_set(0i32, j) by {
                    assert(((0i32 >> j) & 1) == 0) by (bit_vector) requires j < 30;
                }
            }
            while b3 < 30
                invariant
                    0 <= b3 <= 30,
                    cnt@.len() == 30,
                    0 <= new_or < 1_073_741_824i32,
                    forall |j: u32| j < 30 ==>
                        (#[trigger] bit_set(new_or, j) <==> ((j as int) < (b3 as int) && cnt@[j as int] > 0)),
                decreases 30 - b3,
            {
                if cnt[b3] > 0 {
                    let ghost prev_or = new_or;
                    new_or = new_or | (1i32 << (b3 as u32));
                    proof {
                        lemma_set_bit_step(prev_or, b3 as u32, 0u32);
                        assert forall |j: u32| j < 30 implies
                            (#[trigger] bit_set(new_or, j)
                                <==> ((j as int) < (b3 as int + 1) && cnt@[j as int] > 0))
                        by {
                            lemma_set_bit_step(prev_or, b3 as u32, j);
                        }
                    }
                }
                b3 += 1;
            }
            proof {
                lemma_sub_or_props(nums@, l as int + 1, r as int);
                let target_or = Self::sub_or(nums@, l as int + 1, r as int);
                assert forall |j: u32| j < 30 implies bit_set(new_or, j) == bit_set(target_or, j) by {
                    let s = nums@.subrange(l as int + 1, r as int);
                    lemma_filter_len_pos_iff_exists(s, j);
                    if exists |i: int| 0 <= i < s.len() && bit_set(s[i], j) {
                        let i = choose |i: int| 0 <= i < s.len() && bit_set(s[i], j);
                        assert(l + 1 <= l + 1 + i < r && bit_set(nums@[l + 1 + i], j));
                    }
                    if exists |i: int| l + 1 <= i < r && bit_set(nums@[i], j) {
                        let i = choose |i: int| l + 1 <= i < r && bit_set(nums@[i], j);
                        assert(0 <= i - (l + 1) < s.len() && bit_set(s[i - (l + 1)], j));
                    }
                }
                lemma_same_bits_eq(new_or, target_or);
                assert forall |e: int| l + 1 < e < r implies #[trigger] Self::sub_or(nums@, l as int + 1, e) < k by {
                    lemma_sub_or_shrink_left(nums@, l as int, e);
                }
            }
            window_or = new_or;
            l += 1;
        }

        if best <= n as i32 {
            best
        } else {
            -1
        }
    }
}

}
