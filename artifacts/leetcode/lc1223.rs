use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    
    
    
    
    
    
    
    pub open spec fn dp_val(i: int, j: int, rm: Seq<i32>) -> int
        recommends 0 <= j < 6, rm.len() == 6,
        decreases i, 17int,
    {
        if i <= 0 { 0 }
        else if i == 1 { 1 }
        else {
            Self::dp_acc(i, j, 1, rm)
        }
    }

    
    
    pub open spec fn dp_acc(i: int, j: int, k: int, rm: Seq<i32>) -> int
        recommends 0 <= j < 6, rm.len() == 6,
        decreases i, 16int - k,
    {
        if k < 1 || k > rm[j] as int || k > i || k > 15 { 0 }
        else {
            let p = i - k;
            (
                (if p <= 0 { 1int } else { 0 })
                + Self::dp_val(p, 0, rm) + Self::dp_val(p, 1, rm)
                + Self::dp_val(p, 2, rm) + Self::dp_val(p, 3, rm)
                + Self::dp_val(p, 4, rm) + Self::dp_val(p, 5, rm)
                - Self::dp_val(p, j, rm)
            ) + Self::dp_acc(i, j, k + 1, rm)
        }
    }

    
    pub open spec fn total_val(i: int, rm: Seq<i32>) -> int
        recommends rm.len() == 6,
    {
        if i <= 0 { 1 }
        else {
            Self::dp_val(i, 0, rm) + Self::dp_val(i, 1, rm) + Self::dp_val(i, 2, rm)
                + Self::dp_val(i, 3, rm) + Self::dp_val(i, 4, rm) + Self::dp_val(i, 5, rm)
        }
    }

    spec fn sum_dp_prefix(i: int, upto: int, rm: Seq<i32>) -> int
        decreases upto,
    {
        if upto <= 0 {
            0
        } else {
            Self::sum_dp_prefix(i, upto - 1, rm) + Self::dp_val(i, upto - 1, rm)
        }
    }

    proof fn lemma_mod_add(a: int, b: int, m: int)
        requires
            m > 0,
        ensures
            ((a % m) + (b % m)) % m == (a + b) % m,
            ((a % m) + b) % m == (a + b) % m,
            (a + (b % m)) % m == (a + b) % m,
    {
        vstd::arithmetic::div_mod::lemma_add_mod_noop(a, b, m);
        vstd::arithmetic::div_mod::lemma_add_mod_noop_right(b, a, m);
        vstd::arithmetic::div_mod::lemma_add_mod_noop_right(a, b, m);
    }

    proof fn lemma_mod_sub(a: int, b: int, m: int)
        requires
            m > 0,
        ensures
            ((a % m) - (b % m) + m) % m == (a - b) % m,
    {
        vstd::arithmetic::div_mod::lemma_sub_mod_noop(a, b, m);
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(1, m);
        vstd::arithmetic::div_mod::lemma_add_mod_noop_right((a % m) - (b % m), m, m);
    }

    proof fn lemma_step_term(p: int, j: int, rm: Seq<i32>)
        requires
            p >= 0,
            0 <= j < 6,
            rm.len() == 6,
        ensures
            (if p <= 0 { 1int } else { 0int })
                + Self::dp_val(p, 0, rm) + Self::dp_val(p, 1, rm)
                + Self::dp_val(p, 2, rm) + Self::dp_val(p, 3, rm)
                + Self::dp_val(p, 4, rm) + Self::dp_val(p, 5, rm)
                - Self::dp_val(p, j, rm)
                == Self::total_val(p, rm) - Self::dp_val(p, j, rm),
    {
    }

    pub fn die_simulator(n: i32, roll_max: Vec<i32>) -> (result: i32)
        requires
            1 <= n <= 5000,
            roll_max.len() == 6,
            forall |j: int| 0 <= j < 6 ==> 1 <= #[trigger] roll_max[j] <= 15,
        ensures
            0 <= result < 1_000_000_007,
            result as int == Solution::total_val(n as int, roll_max@) % 1_000_000_007,
    {
        let modp: i64 = 1_000_000_007;
        let n_us = n as usize;
        let dp_size = (n_us + 1) * 6;
        let mut dp: Vec<i64> = Vec::new();
        let mut idx = 0usize;
        while idx < dp_size
            invariant
                0 <= idx <= dp_size,
                dp_size == (n_us + 1) * 6,
                dp.len() == idx,
                forall |t: int| 0 <= t < idx as int ==> #[trigger] dp[t] == 0i64,
            decreases dp_size - idx,
        {
            dp.push(0i64);
            idx = idx + 1;
        }
        let mut total: Vec<i64> = Vec::new();
        idx = 0;
        while idx <= n_us
            invariant
                0 <= idx <= n_us + 1,
                1 <= n_us <= 5000,
                total.len() == idx,
                forall |t: int| 0 <= t < idx as int ==> #[trigger] total[t] == 0i64,
            decreases n_us + 1 - idx,
        {
            total.push(0i64);
            idx = idx + 1;
        }
        total.set(0, 1);
        let mut j = 0usize;
        while j < 6
            invariant
                0 <= j <= 6,
                1 <= n_us <= 5000,
                dp.len() == (n_us + 1) * 6,
                forall |f: int| 0 <= f < 6 ==> #[trigger] dp[f] == 0i64,
                forall |f: int| 0 <= f < j as int ==> #[trigger] dp[6 + f] == 1i64,
            decreases 6 - j,
        {
            dp.set(6 + j, 1);
            j = j + 1;
        }
        total.set(1, 6);
        let mut i = 2usize;
        while i <= n_us
            invariant
                2 <= i <= n_us + 1,
                1 <= n_us <= 5000,
                n_us == n as usize,
                modp == 1_000_000_007i64,
                roll_max.len() == 6,
                forall |f: int| 0 <= f < 6 ==> 1 <= #[trigger] roll_max[f] <= 15,
                dp.len() == (n_us + 1) * 6,
                total.len() == n_us + 1,
                forall |r: int, f: int| 0 <= r < i as int && 0 <= f < 6 ==>
                    0 <= #[trigger] dp[r * 6 + f] < modp
                    && dp[r * 6 + f] as int == Self::dp_val(r, f, roll_max@) % (modp as int),
                forall |r: int| 0 <= r < i as int ==>
                    0 <= #[trigger] total[r] < modp
                    && total[r] as int == Self::total_val(r, roll_max@) % (modp as int),
            decreases n_us + 1 - i,
        {
            let mut j = 0usize;
            while j < 6
                invariant
                    2 <= i <= n_us,
                    1 <= n_us <= 5000,
                    0 <= j <= 6,
                    modp == 1_000_000_007i64,
                    roll_max.len() == 6,
                    forall |f: int| 0 <= f < 6 ==> 1 <= #[trigger] roll_max[f] <= 15,
                    dp.len() == (n_us + 1) * 6,
                    total.len() == n_us + 1,
                    forall |r: int, f: int| 0 <= r < i as int && 0 <= f < 6 ==>
                        0 <= #[trigger] dp[r * 6 + f] < modp
                        && dp[r * 6 + f] as int == Self::dp_val(r, f, roll_max@) % (modp as int),
                    forall |f: int| 0 <= f < j as int ==>
                        0 <= #[trigger] dp[i as int * 6 + f] < modp
                        && dp[i as int * 6 + f] as int == Self::dp_val(i as int, f, roll_max@) % (modp as int),
                    forall |r: int| 0 <= r < i as int ==>
                        0 <= #[trigger] total[r] < modp
                        && total[r] as int == Self::total_val(r, roll_max@) % (modp as int),
                decreases 6 - j,
            {
                let rm_j = roll_max[j] as usize;
                let bound = if rm_j < i { rm_j } else { i };
                let mut val: i64 = 0;
                let mut k = 1usize;
                while k <= bound
                    invariant
                        2 <= i <= n_us,
                        1 <= n_us <= 5000,
                        0 <= j < 6,
                        roll_max.len() == 6,
                        forall |f: int| 0 <= f < 6 ==> 1 <= #[trigger] roll_max[f] <= 15,
                        rm_j == roll_max[j as int] as usize,
                        1 <= rm_j <= 15,
                        bound == if rm_j < i { rm_j } else { i },
                        1 <= k <= bound + 1,
                        modp == 1_000_000_007i64,
                        dp.len() == (n_us + 1) * 6,
                        total.len() == n_us + 1,
                        forall |r: int, f: int| 0 <= r < i as int && 0 <= f < 6 ==>
                            0 <= #[trigger] dp[r * 6 + f] < modp
                            && dp[r * 6 + f] as int == Self::dp_val(r, f, roll_max@) % (modp as int),
                        forall |r: int| 0 <= r < i as int ==>
                            0 <= #[trigger] total[r] < modp
                            && total[r] as int == Self::total_val(r, roll_max@) % (modp as int),
                        0 <= val < modp,
                        (val as int + Self::dp_acc(i as int, j as int, k as int, roll_max@)) % (modp as int)
                            == Self::dp_acc(i as int, j as int, 1, roll_max@) % (modp as int),
                    decreases bound + 1 - k,
                {
                    let prev = i - k;
                    let diff = (total[prev] - dp[prev * 6 + j] + modp) % modp;
                    proof {
                        Self::lemma_step_term(prev as int, j as int, roll_max@);
                        Self::lemma_mod_sub(
                            Self::total_val(prev as int, roll_max@),
                            Self::dp_val(prev as int, j as int, roll_max@),
                            modp as int,
                        );
                        let term = Self::total_val(prev as int, roll_max@) - Self::dp_val(prev as int, j as int, roll_max@);
                        let rest = Self::dp_acc(i as int, j as int, k as int + 1, roll_max@);
                        assert(diff as int == term % (modp as int));
                        assert(Self::dp_acc(i as int, j as int, k as int, roll_max@) == term + rest);
                        Self::lemma_mod_add(val as int, diff as int, modp as int);
                        let new_val = (val as int + diff as int) % (modp as int);
                        Self::lemma_mod_add(val as int, term, modp as int);
                        assert(new_val == (val as int + term) % (modp as int));
                        Self::lemma_mod_add(val as int + term, rest, modp as int);
                    }
                    val = (val + diff) % modp;
                    k = k + 1;
                }
                proof {
                    assert(Self::dp_acc(i as int, j as int, k as int, roll_max@) == 0);
                    assert(val as int == val as int % (modp as int));
                    assert(val as int == Self::dp_val(i as int, j as int, roll_max@) % (modp as int));
                }
                dp.set(i * 6 + j, val);
                j = j + 1;
            }
            let mut t: i64 = 0;
            let mut j2 = 0usize;
            while j2 < 6
                invariant
                    2 <= i <= n_us,
                    1 <= n_us <= 5000,
                    0 <= j2 <= 6,
                    roll_max.len() == 6,
                    modp == 1_000_000_007i64,
                    dp.len() == (n_us + 1) * 6,
                    forall |f: int| 0 <= f < 6 ==>
                        0 <= #[trigger] dp[i as int * 6 + f] < modp
                        && dp[i as int * 6 + f] as int == Self::dp_val(i as int, f, roll_max@) % (modp as int),
                    0 <= t < modp,
                    t as int == Self::sum_dp_prefix(i as int, j2 as int, roll_max@) % (modp as int),
                decreases 6 - j2,
            {
                proof {
                    Self::lemma_mod_add(
                        Self::sum_dp_prefix(i as int, j2 as int, roll_max@),
                        Self::dp_val(i as int, j2 as int, roll_max@),
                        modp as int,
                    );
                }
                t = (t + dp[i * 6 + j2]) % modp;
                j2 = j2 + 1;
            }
            proof {
                assert(Self::sum_dp_prefix(i as int, 6, roll_max@) == Self::total_val(i as int, roll_max@)) by {
                    reveal_with_fuel(Solution::sum_dp_prefix, 7);
                };
            }
            total.set(i, t);
            i = i + 1;
        }
        (total[n_us] % modp) as i32
    }
}

}
