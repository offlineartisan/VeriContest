use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn digit_sum(x: int) -> int
        decreases x,
    {
        if x <= 0 { 0 }
        else { x % 10 + Self::digit_sum(x / 10) }
    }

    pub open spec fn group_size(n: int, target: int) -> int
        decreases n,
    {
        if n <= 0 { 0 }
        else {
            (if Self::digit_sum(n) == target { 1int } else { 0int })
                + Self::group_size(n - 1, target)
        }
    }

    pub open spec fn max_group_size(n: int, s: int) -> int
        decreases s,
    {
        if s <= 0 { 0 }
        else {
            let prev = Self::max_group_size(n, s - 1);
            let cur = Self::group_size(n, s);
            if cur > prev { cur } else { prev }
        }
    }

    pub open spec fn count_max_groups(n: int, s: int, max_sz: int) -> int
        decreases s,
    {
        if s <= 0 { 0 }
        else {
            (if Self::group_size(n, s) == max_sz { 1int } else { 0int })
                + Self::count_max_groups(n, s - 1, max_sz)
        }
    }

    proof fn lemma_digit_sum_nonneg(x: int)
        ensures
            Self::digit_sum(x) >= 0,
        decreases x,
    {
        if x > 0 {
            Self::lemma_digit_sum_nonneg(x / 10);
        }
    }

    proof fn lemma_digit_sum_bounds(x: int)
        requires
            1 <= x <= 10000,
        ensures
            1 <= Self::digit_sum(x) <= 36,
    {
        let d0 = x % 10;
        let x1 = x / 10;
        let d1 = x1 % 10;
        let x2 = x1 / 10;
        let d2 = x2 % 10;
        let x3 = x2 / 10;
        let d3 = x3 % 10;
        let x4 = x3 / 10;
        let d4 = x4 % 10;
        let x5 = x4 / 10;
        assert(x5 == 0);
        assert(Self::digit_sum(x5) == 0);
        assert(Self::digit_sum(x4) == d4);
        assert(Self::digit_sum(x3) == d3 + d4);
        assert(Self::digit_sum(x2) == d2 + d3 + d4);
        assert(Self::digit_sum(x1) == d1 + d2 + d3 + d4);
        assert(Self::digit_sum(x) == d0 + d1 + d2 + d3 + d4);
        if x == 10000 {
            assert(Self::digit_sum(x) == 1);
        } else {
            assert(x4 == 0);
            assert(d4 == 0);
        }
    }

    proof fn lemma_group_size_one_pos(n: int)
        requires
            n >= 1,
        ensures
            Self::group_size(n, 1) >= 1,
        decreases n,
    {
        if n == 1 {
            assert(Self::digit_sum(0) == 0);
            assert(Self::digit_sum(1) == 1);
            assert(Self::group_size(0, 1) == 0);
        } else {
            Self::lemma_group_size_one_pos(n - 1);
        }
    }

    proof fn lemma_max_group_size_ge(n: int, k: int, s: int)
        requires
            1 <= s <= k,
        ensures
            Self::group_size(n, s) <= Self::max_group_size(n, k),
        decreases k,
    {
        if s < k {
            Self::lemma_max_group_size_ge(n, k - 1, s);
        }
    }

    proof fn lemma_count_max_groups_zero(n: int, k: int, val: int)
        requires
            0 <= k,
            val > Self::max_group_size(n, k),
        ensures
            Self::count_max_groups(n, k, val) == 0,
        decreases k,
    {
        if k > 0 {
            Self::lemma_max_group_size_ge(n, k, k);
            assert(Self::max_group_size(n, k - 1) <= Self::max_group_size(n, k));
            Self::lemma_count_max_groups_zero(n, k - 1, val);
        }
    }

    pub fn count_largest_group(n: i32) -> (result: i32)
        requires 1 <= n <= 10000
        ensures
            result as int == Self::count_max_groups(
                n as int, 36, Self::max_group_size(n as int, 36),
            ),
    {
        let mut counts: Vec<i32> = Vec::new();
        let mut k: usize = 0;
        while k < 37
            invariant
                0 <= k <= 37,
                counts@.len() == k,
                forall |s: int| 0 <= s < k ==> #[trigger] counts@[s] == 0,
            decreases 37 - k,
        {
            counts.push(0);
            k = k + 1;
        }
        let mut i: i32 = 1;
        while i <= n
            invariant
                1 <= i <= n + 1,
                1 <= n <= 10000,
                counts@.len() == 37,
                forall |s: int| 0 <= s < 37 ==> #[trigger] counts@[s] as int == Self::group_size(i as int - 1, s),
                forall |s: int| 0 <= s < 37 ==> 0 <= #[trigger] counts@[s] && counts@[s] <= i - 1,
            decreases n + 1 - i,
        {
            let mut ds: i32 = 0;
            let mut x: i32 = i;
            proof {
                Self::lemma_digit_sum_bounds(i as int);
            }
            while x > 0
                invariant
                    0 <= x <= i <= 10000,
                    1 <= Self::digit_sum(i as int) <= 36,
                    0 <= ds <= 36,
                    ds as int + Self::digit_sum(x as int) == Self::digit_sum(i as int),
                decreases x,
            {
                proof {
                    Self::lemma_digit_sum_nonneg((x as int) / 10);
                }
                ds = ds + (x % 10) as i32;
                x = x / 10;
            }
            counts.set(ds as usize, counts[ds as usize] + 1);
            i = i + 1;
        }
        let mut max_size: i32 = 0;
        let mut count: i32 = 0;
        let mut j: usize = 1;
        while j < 37
            invariant
                1 <= j <= 37,
                1 <= n <= 10000,
                counts@.len() == 37,
                forall |s: int| 0 <= s < 37 ==> #[trigger] counts@[s] as int == Self::group_size(n as int, s),
                forall |s: int| 0 <= s < 37 ==> 0 <= #[trigger] counts@[s] && counts@[s] <= n,
                max_size as int == Self::max_group_size(n as int, j as int - 1),
                0 <= max_size <= n,
                j >= 2 ==> max_size > 0,
                0 <= count <= j - 1,
                count as int == Self::count_max_groups(n as int, j as int - 1, max_size as int),
            decreases 37 - j,
        {
            proof {
                if j == 1 {
                    Self::lemma_group_size_one_pos(n as int);
                }
            }
            if counts[j] > max_size {
                proof {
                    Self::lemma_count_max_groups_zero(n as int, j as int - 1, counts@[j as int] as int);
                }
                max_size = counts[j];
                count = 1;
            } else if counts[j] == max_size && max_size > 0 {
                count = count + 1;
            }
            j = j + 1;
        }
        count
    }
}

}
