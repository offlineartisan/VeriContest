use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn hamming_distance_spec_helper(x: nat, acc: nat) -> nat
        decreases x,
    {
        if x == 0 {
            acc
        } else {
            let ones = x % 2;
            let new_acc = acc + ones;
            Solution::hamming_distance_spec_helper(x / 2, new_acc)
        }
    }

    pub open spec fn hamming_distance_spec(xor_result: nat) -> nat {
        Solution::hamming_distance_spec_helper(xor_result, 0)
    }

    pub open spec fn total_hamming_distance_spec(nums: Seq<i32>, i: nat, j: nat, acc: nat) -> nat
        decreases nums.len() - i, nums.len() - j,
    {
        if i >= nums.len() {
            acc
        } else if j >= nums.len() {
            Solution::total_hamming_distance_spec(nums, i + 1, i + 2, acc)
        } else {
            let xor_val = (nums[i as int] ^ nums[j as int]) as nat;
            let dist = Solution::hamming_distance_spec(xor_val);
            Solution::total_hamming_distance_spec(nums, i, j + 1, acc + dist)
        }
    }

    spec fn pow2(b: nat) -> nat
        decreases b,
    {
        if b == 0 { 1 } else { 2 * Self::pow2((b - 1) as nat) }
    }

    spec fn bit_at(x: nat, b: nat) -> nat {
        (x / Self::pow2(b)) % 2
    }

    spec fn sum_bits_from(x: nat, b: nat, limit: nat) -> nat
        decreases if limit >= b { limit - b } else { 0 },
    {
        if b >= limit {
            0
        } else {
            Self::bit_at(x, b) + Self::sum_bits_from(x, b + 1, limit)
        }
    }

    spec fn pair_bit_diff(nums: Seq<i32>, b: nat, i: nat, j: nat) -> nat {
        if Self::bit_at(nums[i as int] as nat, b) != Self::bit_at(nums[j as int] as nat, b) {
            1
        } else {
            0
        }
    }

    spec fn sum_pairs_bit(nums: Seq<i32>, b: nat, i: nat, j: nat) -> nat
        decreases nums.len() - i, nums.len() - j,
    {
        if i >= nums.len() {
            0
        } else if j >= nums.len() {
            Self::sum_pairs_bit(nums, b, i + 1, i + 2)
        } else {
            Self::pair_bit_diff(nums, b, i, j) + Self::sum_pairs_bit(nums, b, i, j + 1)
        }
    }

    spec fn sum_pairs_bits_range(nums: Seq<i32>, b: nat, limit: nat, i: nat, j: nat) -> nat
        decreases if limit >= b { limit - b } else { 0 },
    {
        if b >= limit {
            0
        } else {
            Self::sum_pairs_bit(nums, b, i, j) + Self::sum_pairs_bits_range(nums, b + 1, limit, i, j)
        }
    }

    spec fn count_ones_from(nums: Seq<i32>, b: nat, k: nat) -> nat
        decreases nums.len() - k,
    {
        if k >= nums.len() {
            0
        } else {
            Self::bit_at(nums[k as int] as nat, b) + Self::count_ones_from(nums, b, k + 1)
        }
    }

    spec fn count_ones_prefix(nums: Seq<i32>, b: nat, len: nat) -> nat
        decreases len,
    {
        if len == 0 {
            0
        } else {
            Self::count_ones_prefix(nums, b, (len - 1) as nat)
                + Self::bit_at(nums[(len - 1) as int] as nat, b)
        }
    }

    proof fn lemma_pow2_pos(b: nat)
        ensures
            Self::pow2(b) >= 1,
        decreases b,
    {
        if b > 0 {
            Self::lemma_pow2_pos((b - 1) as nat);
        }
    }

    proof fn lemma_pow2_30()
        ensures
            Self::pow2(30) == 1_073_741_824,
    {
        reveal_with_fuel(Solution::pow2, 31);
    }

    proof fn lemma_div_two_pow2(x: nat, b: nat)
        ensures
            (x / 2) / Self::pow2(b) == x / Self::pow2(b + 1),
    {
        Self::lemma_pow2_pos(b);
        let p = Self::pow2(b);
        assert(Self::pow2(b + 1) == 2 * p);
        let q = x / (2 * p);
        let r = x % (2 * p);
        assert(x == (2 * p) * q + r && 0 <= r < 2 * p) by (nonlinear_arith)
            requires p >= 1, q == x / (2 * p), r == x % (2 * p);
        assert(x / 2 == p * q + r / 2 && 0 <= r / 2 < p) by (nonlinear_arith)
            requires p >= 1, x == (2 * p) * q + r, 0 <= r < 2 * p;
        assert((x / 2) / p == q) by (nonlinear_arith)
            requires p >= 1, x / 2 == p * q + r / 2, 0 <= r / 2 < p;
    }

    proof fn lemma_xor_step(x: i32, y: i32)
        requires
            0 <= x < 1_073_741_824,
            0 <= y < 1_073_741_824,
        ensures
            0 <= (x ^ y) < 1_073_741_824,
            0 <= (x >> 1i32) < 1_073_741_824,
            0 <= (y >> 1i32) < 1_073_741_824,
            (x >> 1i32) as int == (x as int) / 2,
            (y >> 1i32) as int == (y as int) / 2,
            ((x ^ y) >> 1i32) as int == ((x ^ y) as int) / 2,
            (((x ^ y) as int) % 2 == 1) <==> (((x as int) % 2) != ((y as int) % 2)),
            ((x ^ y) >> 1i32) == ((x >> 1i32) ^ (y >> 1i32)),
    {
        let xr: i32 = x ^ y;
        let hx: i32 = x >> 1i32;
        let hy: i32 = y >> 1i32;
        let hxr: i32 = xr >> 1i32;
        let lx: i32 = x & 1i32;
        let ly: i32 = y & 1i32;
        let lxr: i32 = xr & 1i32;
        assert(
            0 <= xr && xr < 1_073_741_824i32
            && 0 <= hx && hx < 1_073_741_824i32
            && 0 <= hy && hy < 1_073_741_824i32
            && 0 <= hxr && hxr < 1_073_741_824i32
            && (lx == 0i32 || lx == 1i32)
            && (ly == 0i32 || ly == 1i32)
            && (lxr == 0i32 || lxr == 1i32)
            && (lxr == 1i32 <==> lx != ly)
            && hxr == (hx ^ hy)
            && add(mul(hx, 2i32), lx) == x
            && add(mul(hy, 2i32), ly) == y
            && add(mul(hxr, 2i32), lxr) == xr
        ) by (bit_vector)
            requires
                0 <= x && x < 1_073_741_824i32,
                0 <= y && y < 1_073_741_824i32,
                xr == (x ^ y),
                hx == (x >> 1i32),
                hy == (y >> 1i32),
                hxr == (xr >> 1i32),
                lx == (x & 1i32),
                ly == (y & 1i32),
                lxr == (xr & 1i32);
    }

    proof fn lemma_xor_bit(x: i32, y: i32, b: nat)
        requires
            0 <= x < 1_073_741_824,
            0 <= y < 1_073_741_824,
        ensures
            0 <= (x ^ y) < 1_073_741_824,
            Self::bit_at((x ^ y) as nat, b)
                == if Self::bit_at(x as nat, b) != Self::bit_at(y as nat, b) { 1nat } else { 0nat },
        decreases b,
    {
        Self::lemma_xor_step(x, y);
        if b == 0 {
            assert(Self::pow2(0) == 1);
        } else {
            let b1 = (b - 1) as nat;
            Self::lemma_xor_bit(x >> 1i32, y >> 1i32, b1);
            Self::lemma_div_two_pow2(x as nat, b1);
            Self::lemma_div_two_pow2(y as nat, b1);
            Self::lemma_div_two_pow2((x ^ y) as nat, b1);
        }
    }

    proof fn lemma_hamming_helper_acc(x: nat, acc: nat)
        ensures
            Self::hamming_distance_spec_helper(x, acc) == acc + Self::hamming_distance_spec_helper(x, 0),
        decreases x,
    {
        if x > 0 {
            Self::lemma_hamming_helper_acc(x / 2, acc + x % 2);
            Self::lemma_hamming_helper_acc(x / 2, x % 2);
        }
    }

    proof fn lemma_sum_bits_shift(x: nat, b: nat, limit: nat)
        requires
            b <= limit,
        ensures
            Self::sum_bits_from(x / 2, b, limit) == Self::sum_bits_from(x, b + 1, limit + 1),
        decreases limit - b,
    {
        if b < limit {
            Self::lemma_div_two_pow2(x, b);
            Self::lemma_sum_bits_shift(x, b + 1, limit);
        }
    }

    proof fn lemma_hamming_eq_sum_bits(x: nat, k: nat)
        requires
            x < Self::pow2(k),
        ensures
            Self::hamming_distance_spec(x) == Self::sum_bits_from(x, 0, k),
        decreases k,
    {
        if k == 0 {
            assert(Self::pow2(0) == 1);
            assert(x == 0);
        } else {
            let k1 = (k - 1) as nat;
            assert(Self::pow2(k) == 2 * Self::pow2(k1));
            assert(x / 2 < Self::pow2(k1));
            Self::lemma_hamming_eq_sum_bits(x / 2, k1);
            Self::lemma_sum_bits_shift(x, 0, k1);
            assert(Self::pow2(0) == 1);
            if x == 0 {
                assert(x / 2 == 0);
                assert(Self::bit_at(0, 0) == 0);
            } else {
                Self::lemma_hamming_helper_acc(x / 2, x % 2);
            }
        }
    }

    proof fn lemma_sum_bits_xor(nums: Seq<i32>, i: nat, j: nat, b: nat, limit: nat)
        requires
            i < nums.len(),
            j < nums.len(),
            0 <= nums[i as int] < 1_073_741_824,
            0 <= nums[j as int] < 1_073_741_824,
            b <= limit,
        ensures
            Self::sum_bits_from((nums[i as int] ^ nums[j as int]) as nat, b, limit)
                == if b >= limit {
                    0
                } else {
                    Self::pair_bit_diff(nums, b, i, j)
                        + Self::sum_bits_from((nums[i as int] ^ nums[j as int]) as nat, b + 1, limit)
                },
    {
        if b < limit {
            Self::lemma_xor_bit(nums[i as int], nums[j as int], b);
        }
    }

    proof fn lemma_total_acc(nums: Seq<i32>, i: nat, j: nat, acc: nat)
        ensures
            Self::total_hamming_distance_spec(nums, i, j, acc)
                == acc + Self::total_hamming_distance_spec(nums, i, j, 0),
        decreases nums.len() - i, nums.len() - j,
    {
        if i >= nums.len() {
        } else if j >= nums.len() {
            Self::lemma_total_acc(nums, i + 1, i + 2, acc);
        } else {
            let xor_val = (nums[i as int] ^ nums[j as int]) as nat;
            let dist = Self::hamming_distance_spec(xor_val);
            Self::lemma_total_acc(nums, i, j + 1, acc + dist);
            Self::lemma_total_acc(nums, i, j + 1, dist);
        }
    }

    proof fn lemma_sum_pairs_bits_step(nums: Seq<i32>, b: nat, limit: nat, i: nat, j: nat)
        requires
            i < nums.len(),
            j < nums.len(),
            0 <= nums[i as int] < 1_073_741_824,
            0 <= nums[j as int] < 1_073_741_824,
            b <= limit,
        ensures
            Self::sum_pairs_bits_range(nums, b, limit, i, j)
                == Self::sum_bits_from((nums[i as int] ^ nums[j as int]) as nat, b, limit)
                    + Self::sum_pairs_bits_range(nums, b, limit, i, j + 1),
        decreases limit - b,
    {
        if b < limit {
            Self::lemma_sum_bits_xor(nums, i, j, b, limit);
            Self::lemma_sum_pairs_bits_step(nums, b + 1, limit, i, j);
        }
    }

    proof fn lemma_sum_pairs_bits_row_end(nums: Seq<i32>, b: nat, limit: nat, i: nat, j: nat)
        requires
            i < nums.len(),
            j >= nums.len(),
            b <= limit,
        ensures
            Self::sum_pairs_bits_range(nums, b, limit, i, j)
                == Self::sum_pairs_bits_range(nums, b, limit, i + 1, i + 2),
        decreases limit - b,
    {
        if b < limit {
            Self::lemma_sum_pairs_bits_row_end(nums, b + 1, limit, i, j);
        }
    }

    proof fn lemma_sum_pairs_bits_done(nums: Seq<i32>, b: nat, limit: nat, i: nat, j: nat)
        requires
            i >= nums.len(),
            b <= limit,
        ensures
            Self::sum_pairs_bits_range(nums, b, limit, i, j) == 0,
        decreases limit - b,
    {
        if b < limit {
            Self::lemma_sum_pairs_bits_done(nums, b + 1, limit, i, j);
        }
    }

    proof fn lemma_total_eq_sum_bits(nums: Seq<i32>, i: nat, j: nat)
        requires
            forall|k: int| 0 <= k < nums.len() ==> 0 <= #[trigger] nums[k] <= 1_000_000_000,
        ensures
            Self::total_hamming_distance_spec(nums, i, j, 0)
                == Self::sum_pairs_bits_range(nums, 0, 30, i, j),
        decreases nums.len() - i, nums.len() - j,
    {
        if i >= nums.len() {
            Self::lemma_sum_pairs_bits_done(nums, 0, 30, i, j);
        } else if j >= nums.len() {
            Self::lemma_total_eq_sum_bits(nums, i + 1, i + 2);
            Self::lemma_sum_pairs_bits_row_end(nums, 0, 30, i, j);
        } else {
            Self::lemma_pow2_30();
            Self::lemma_xor_step(nums[i as int], nums[j as int]);
            let xor_val = (nums[i as int] ^ nums[j as int]) as nat;
            Self::lemma_hamming_eq_sum_bits(xor_val, 30);
            Self::lemma_total_acc(nums, i, j + 1, Self::hamming_distance_spec(xor_val));
            Self::lemma_total_eq_sum_bits(nums, i, j + 1);
            Self::lemma_sum_pairs_bits_step(nums, 0, 30, i, j);
        }
    }

    proof fn lemma_count_ones_from_bound(nums: Seq<i32>, b: nat, k: nat)
        requires
            k <= nums.len(),
        ensures
            Self::count_ones_from(nums, b, k) <= nums.len() - k,
        decreases nums.len() - k,
    {
        if k < nums.len() {
            Self::lemma_count_ones_from_bound(nums, b, k + 1);
        }
    }

    proof fn lemma_sum_pairs_bit_inner(nums: Seq<i32>, b: nat, i: nat, j: nat)
        requires
            i < nums.len(),
            j <= nums.len(),
        ensures
            Self::sum_pairs_bit(nums, b, i, j)
                == (if Self::bit_at(nums[i as int] as nat, b) == 1 {
                        ((nums.len() - j) - Self::count_ones_from(nums, b, j)) as nat
                    } else {
                        Self::count_ones_from(nums, b, j)
                    }) + Self::sum_pairs_bit(nums, b, i + 1, i + 2),
        decreases nums.len() - j,
    {
        Self::lemma_count_ones_from_bound(nums, b, j);
        let bi = Self::bit_at(nums[i as int] as nat, b);
        assert(bi == 0 || bi == 1);
        if j < nums.len() {
            let bj = Self::bit_at(nums[j as int] as nat, b);
            assert(bj == 0 || bj == 1);
            Self::lemma_count_ones_from_bound(nums, b, j + 1);
            Self::lemma_sum_pairs_bit_inner(nums, b, i, j + 1);
        }
    }

    proof fn lemma_sum_pairs_bit_closed_form(nums: Seq<i32>, b: nat, i: nat)
        requires
            i <= nums.len(),
        ensures
            Self::sum_pairs_bit(nums, b, i, i + 1)
                == Self::count_ones_from(nums, b, i) * (((nums.len() - i) - Self::count_ones_from(nums, b, i)) as nat),
        decreases nums.len() - i,
    {
        Self::lemma_count_ones_from_bound(nums, b, i);
        if i < nums.len() {
            let bi = Self::bit_at(nums[i as int] as nat, b);
            assert(bi == 0 || bi == 1);
            Self::lemma_sum_pairs_bit_inner(nums, b, i, i + 1);
            Self::lemma_sum_pairs_bit_closed_form(nums, b, i + 1);
            Self::lemma_count_ones_from_bound(nums, b, i + 1);
            let o1 = Self::count_ones_from(nums, b, i + 1);
            let z1 = ((nums.len() - (i + 1)) - o1) as nat;
            let o0 = Self::count_ones_from(nums, b, i);
            let z0 = ((nums.len() - i) - o0) as nat;
            if bi == 1 {
                assert(o0 == o1 + 1 && z0 == z1);
                assert(o0 * z0 == z1 + o1 * z1) by (nonlinear_arith)
                    requires o0 == o1 + 1, z0 == z1;
            } else {
                assert(o0 == o1 && z0 == z1 + 1);
                assert(o0 * z0 == o1 + o1 * z1) by (nonlinear_arith)
                    requires o0 == o1, z0 == z1 + 1;
            }
        } else {
            assert(Self::count_ones_from(nums, b, i) == 0);
        }
    }

    proof fn lemma_count_ones_split(nums: Seq<i32>, b: nat, k: nat)
        requires
            k <= nums.len(),
        ensures
            Self::count_ones_prefix(nums, b, k) + Self::count_ones_from(nums, b, k)
                == Self::count_ones_from(nums, b, 0),
        decreases k,
    {
        if k > 0 {
            Self::lemma_count_ones_split(nums, b, (k - 1) as nat);
        }
    }

    pub fn total_hamming_distance(nums: Vec<i32>) -> (res: i32)
        requires
            1 <= nums.len() <= 10000,
            forall|i: int| 0 <= i < nums.len() ==> 0 <= #[trigger] nums[i] <= 1_000_000_000,
            i32::MIN <= Solution::total_hamming_distance_spec(nums@, 0, 1, 0) <= i32::MAX,
        ensures
            res == Solution::total_hamming_distance_spec(nums@, 0, 1, 0),
    {
        let n = nums.len();
        let mut total: i64 = 0;
        let mut pw: i64 = 1;
        let mut b: usize = 0;
        proof {
            Self::lemma_total_eq_sum_bits(nums@, 0, 1);
            Self::lemma_pow2_30();
        }
        while b < 30
            invariant
                0 <= b <= 30,
                n == nums.len(),
                1 <= n <= 10000,
                forall|k: int| 0 <= k < nums.len() ==> 0 <= #[trigger] nums[k] <= 1_000_000_000,
                pw as nat == Self::pow2(b as nat),
                1 <= pw <= 1_073_741_824,
                0 <= total <= (b as i64) * 100_000_000,
                total as nat + Self::sum_pairs_bits_range(nums@, b as nat, 30, 0, 1)
                    == Self::sum_pairs_bits_range(nums@, 0, 30, 0, 1),
            decreases 30 - b,
        {
            let mut ones: i64 = 0;
            let mut idx: usize = 0;
            while idx < n
                invariant
                    0 <= idx <= n,
                    n == nums.len(),
                    1 <= n <= 10000,
                    0 <= b < 30,
                    pw as nat == Self::pow2(b as nat),
                    1 <= pw <= 1_073_741_824,
                    forall|k: int| 0 <= k < nums.len() ==> 0 <= #[trigger] nums[k] <= 1_000_000_000,
                    0 <= ones <= idx as i64,
                    ones as nat == Self::count_ones_prefix(nums@, b as nat, idx as nat),
                decreases n - idx,
            {
                if (nums[idx] as i64 / pw) % 2 == 1 {
                    ones += 1;
                }
                idx += 1;
            }
            proof {
                Self::lemma_count_ones_split(nums@, b as nat, n as nat);
                Self::lemma_sum_pairs_bit_closed_form(nums@, b as nat, 0);
                assert(0 <= ones * ((n as i64) - ones) <= 100_000_000) by (nonlinear_arith)
                    requires 0 <= ones <= n as i64, n <= 10000;
                Self::lemma_pow2_30();
                if b < 29 {
                    assert(Self::pow2((b + 1) as nat) <= Self::pow2(30)) by {
                        reveal_with_fuel(Solution::pow2, 31);
                    };
                } else {
                    assert(Self::pow2(30) == 1_073_741_824);
                }
            }
            total += ones * ((n as i64) - ones);
            pw *= 2;
            b += 1;
        }
        total as i32
    }
}

}
