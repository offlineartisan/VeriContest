use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn pow2(k: int) -> int
        decreases k,
    {
        if k <= 0 { 1 } else { 2 * Self::pow2(k - 1) }
    }

    proof fn lemma_pow2_pos(k: int)
        requires
            0 <= k,
        ensures
            Self::pow2(k) >= 1,
            k == 0 ==> Self::pow2(k) == 1,
            k > 0 ==> Self::pow2(k) >= 2 && Self::pow2(k) == 2 * Self::pow2(k - 1),
        decreases k,
    {
        if k > 0 {
            Self::lemma_pow2_pos(k - 1);
        }
    }

    pub open spec fn round_once(s: Seq<i32>) -> Seq<i32> {
        Seq::new(
            s.len() / 2,
            |i: int| {
                if i % 2 == 0 {
                    if s[2 * i] < s[2 * i + 1] { s[2 * i] } else { s[2 * i + 1] }
                } else {
                    if s[2 * i] > s[2 * i + 1] { s[2 * i] } else { s[2 * i + 1] }
                }
            },
        )
    }

    pub open spec fn game_after_steps(s: Seq<i32>, steps: int) -> Seq<i32>
        decreases steps,
    {
        if steps <= 0 || s.len() <= 1 {
            s
        } else {
            Self::game_after_steps(Self::round_once(s), steps - 1)
        }
    }

    pub open spec fn game_result(s: Seq<i32>) -> i32 {
        Self::game_after_steps(s, 10)[0]
    }

    pub fn min_max_game(nums: Vec<i32>) -> (result: i32)
        requires
            1 <= nums.len() <= 1024,
            exists |k: int| 0 <= k <= 10 && nums.len() == Self::pow2(k),
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1_000_000_000,
        ensures
            exists |k: int| 0 <= k <= 10 && nums.len() == Self::pow2(k)
                && Self::game_after_steps(nums@, k) == seq![result],
    {
        let ghost orig = nums@;
        let ghost k_total: int = choose |k: int| 0 <= k <= 10 && orig.len() == Self::pow2(k);
        let ghost mut cur_k: int = k_total;
        let ghost mut cur_seq: Seq<i32> = orig;

        let mut nums = nums;
        let mut n: usize = nums.len();

        while n > 1
            invariant
                0 <= cur_k <= k_total <= 10,
                orig.len() == Self::pow2(k_total),
                nums.len() == orig.len(),
                1 <= n <= nums.len() <= 1024,
                n as int == Self::pow2(cur_k),
                cur_seq.len() == n as int,
                forall |j: int| 0 <= j < n ==> nums[j] == cur_seq[j],
                Self::game_after_steps(orig, k_total) == Self::game_after_steps(cur_seq, cur_k),
            decreases n,
        {
            proof {
                Self::lemma_pow2_pos(cur_k);
                assert(cur_k >= 1);
                Self::lemma_pow2_pos(cur_k - 1);
            }
            let ghost next_seq = Self::round_once(cur_seq);
            let mut i: usize = 0;
            while i < n / 2
                invariant
                    0 <= i <= n / 2,
                    1 <= cur_k <= k_total <= 10,
                    n as int == Self::pow2(cur_k),
                    (n / 2) as int == Self::pow2(cur_k - 1),
                    2 * (n / 2) == n,
                    nums.len() == orig.len(),
                    n <= nums.len() <= 1024,
                    cur_seq.len() == n as int,
                    next_seq == Self::round_once(cur_seq),
                    forall |j: int| 0 <= j < i ==> nums[j] == next_seq[j],
                    forall |j: int| i <= j < n ==> nums[j] == cur_seq[j],
                decreases n / 2 - i,
            {
                let left = nums[2 * i];
                let right = nums[2 * i + 1];
                let val = if i % 2 == 0 {
                    if left < right { left } else { right }
                } else {
                    if left > right { left } else { right }
                };
                nums.set(i, val);
                i = i + 1;
            }
            n = n / 2;
            proof {
                assert(Self::game_after_steps(cur_seq, cur_k) == Self::game_after_steps(next_seq, cur_k - 1));
                cur_seq = next_seq;
                cur_k = cur_k - 1;
            }
        }

        proof {
            Self::lemma_pow2_pos(cur_k);
            assert(cur_k == 0);
            assert(cur_seq =~= seq![nums[0]]);
            assert(Self::game_after_steps(orig, k_total) == seq![nums[0]]);
        }

        nums[0]
    }
}

}
