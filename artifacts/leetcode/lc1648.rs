use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn to_int_seq(s: Seq<i32>) -> Seq<int> {
    s.map(|_idx: int, x: i32| x as int)
}

pub open spec fn count_above(s: Seq<int>, t: int) -> int
    decreases s.len()
{
    if s.len() == 0 { 0 }
    else {
        count_above(s.drop_last(), t)
            + if s.last() > t { s.last() - t } else { 0 }
    }
}

pub open spec fn value_above(s: Seq<int>, t: int) -> int
    decreases s.len()
{
    if s.len() == 0 { 0 }
    else {
        value_above(s.drop_last(), t)
            + if s.last() > t { (s.last() + t + 1) * (s.last() - t) / 2 } else { 0 }
    }
}

proof fn lemma_count_above_zero_if_ge_max(s: Seq<int>, t: int)
    requires
        forall|i: int| 0 <= i < s.len() ==> s[i] <= t,
    ensures
        count_above(s, t) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_above_zero_if_ge_max(s.drop_last(), t);
        assert(s.last() == s[s.len() - 1]);
    }
}

impl Solution {
    fn count_above_exec(inventory: &Vec<i32>, threshold: i64) -> (count: i64)
        requires
            inventory.len() <= 100_000,
            forall |i: int| 0 <= i < inventory.len() ==> 1 <= #[trigger] inventory[i] <= 1_000_000_000,
            0 <= threshold <= 1_000_000_000,
        ensures
            count as int == count_above(to_int_seq(inventory@), threshold as int),
            count >= 0,
    {
        let n = inventory.len();
        let mut count: i64 = 0;
        let mut j: usize = 0;
        while j < n
            invariant
                n == inventory.len(),
                n <= 100_000,
                forall |i: int| 0 <= i < n ==> 1 <= #[trigger] inventory@[i] <= 1_000_000_000,
                0 <= threshold <= 1_000_000_000,
                0 <= j <= n,
                0 <= count as int <= (j as int) * 1_000_000_000,
                count as int == count_above(to_int_seq(inventory@).subrange(0, j as int), threshold as int),
            decreases n - j,
        {
            proof {
                let s = to_int_seq(inventory@);
                assert(s.subrange(0, (j + 1) as int).drop_last() =~= s.subrange(0, j as int));
                assert(s.subrange(0, (j + 1) as int).last() == inventory@[j as int] as int);
            }
            if inventory[j] as i64 > threshold {
                count += inventory[j] as i64 - threshold;
            }
            j += 1;
        }
        proof {
            assert(to_int_seq(inventory@).subrange(0, n as int) =~= to_int_seq(inventory@));
        }
        count
    }

    pub fn max_profit(inventory: Vec<i32>, orders: i32) -> (result: i32)
        requires
            1 <= inventory.len() <= 100_000,
            forall |i: int| 0 <= i < inventory.len() ==> 1 <= #[trigger] inventory[i] <= 1_000_000_000,
            1 <= orders <= 1_000_000_000,
            orders as int <= count_above(to_int_seq(inventory@), 0),
        ensures
            exists |t: int| {
                &&& 0 <= t
                &&& count_above(to_int_seq(inventory@), t) <= orders as int
                &&& (t == 0 || count_above(to_int_seq(inventory@), t - 1) > orders as int)
                &&& result as int == (value_above(to_int_seq(inventory@), t)
                    + (orders as int - count_above(to_int_seq(inventory@), t)) * t)
                    % 1_000_000_007
            },
    {
        let n = inventory.len();
        let orders_i64 = orders as i64;
        let modulo: i128 = 1_000_000_007;

        let mut max_inv: i64 = 0;
        let mut i: usize = 0;
        while i < n
            invariant
                n == inventory.len(),
                1 <= n <= 100_000,
                forall |j: int| 0 <= j < n ==> 1 <= #[trigger] inventory@[j] <= 1_000_000_000,
                0 <= i <= n,
                0 <= max_inv <= 1_000_000_000,
                forall |j: int| 0 <= j < i ==> inventory@[j] as int <= max_inv as int,
            decreases n - i,
        {
            if inventory[i] as i64 > max_inv {
                max_inv = inventory[i] as i64;
            }
            i += 1;
        }

        proof {
            let s = to_int_seq(inventory@);
            assert forall |j: int| 0 <= j < s.len() implies s[j] <= max_inv as int by {
                assert(inventory@[j] as int <= max_inv as int);
            };
            lemma_count_above_zero_if_ge_max(s, max_inv as int);
        }

        let mut lo: i64 = 0;
        let mut hi: i64 = max_inv;
        while lo < hi
            invariant
                n == inventory.len(),
                1 <= n <= 100_000,
                forall |j: int| 0 <= j < n ==> 1 <= #[trigger] inventory@[j] <= 1_000_000_000,
                1 <= orders <= 1_000_000_000,
                orders_i64 == orders as i64,
                0 <= lo <= hi <= max_inv,
                max_inv <= 1_000_000_000,
                count_above(to_int_seq(inventory@), hi as int) <= orders as int,
                lo == 0 || count_above(to_int_seq(inventory@), (lo - 1) as int) > orders as int,
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let count = Self::count_above_exec(&inventory, mid);
            if count <= orders_i64 {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }

        let threshold = lo;
        let mut total: i128 = 0;
        let mut sold: i64 = 0;
        let mut k: usize = 0;
        while k < n
            invariant
                n == inventory.len(),
                1 <= n <= 100_000,
                forall |j: int| 0 <= j < n ==> 1 <= #[trigger] inventory@[j] <= 1_000_000_000,
                0 <= threshold <= 1_000_000_000,
                0 <= k <= n,
                0 <= sold as int <= (k as int) * 1_000_000_000,
                sold as int == count_above(to_int_seq(inventory@).subrange(0, k as int), threshold as int),
                0 <= total as int <= (k as int) * 2_000_000_000_000_000_000,
                total as int == value_above(to_int_seq(inventory@).subrange(0, k as int), threshold as int),
            decreases n - k,
        {
            proof {
                let s = to_int_seq(inventory@);
                assert(s.subrange(0, (k + 1) as int).drop_last() =~= s.subrange(0, k as int));
                assert(s.subrange(0, (k + 1) as int).last() == inventory@[k as int] as int);
            }
            let inv = inventory[k] as i64;
            if inv > threshold {
                sold += inv - threshold;
                let inv128 = inv as i128;
                let thr128 = threshold as i128;
                let a = inv128 + thr128 + 1;
                let b = inv128 - thr128;
                proof {
                    assert(0 <= (inv128 as int + thr128 as int + 1) * (inv128 as int - thr128 as int) <= 4_000_000_000_000_000_000) by(nonlinear_arith)
                        requires 0 <= thr128 < inv128 <= 1_000_000_000;
                }
                let contrib = (inv128 + thr128 + 1) * (inv128 - thr128) / 2;
                total += contrib;
            }
            k += 1;
        }

        proof {
            assert(to_int_seq(inventory@).subrange(0, n as int) =~= to_int_seq(inventory@));
            assert(0 <= (orders_i64 as int - sold as int) * (threshold as int) <= 1_000_000_000_000_000_000) by(nonlinear_arith)
                requires 0 <= orders_i64 <= 1_000_000_000, 0 <= sold <= orders_i64, 0 <= threshold <= 1_000_000_000;
        }

        let rem128 = (orders_i64 - sold) as i128;
        let thr_rem = threshold as i128;

        total += rem128 * thr_rem;

        proof {
            let t = threshold as int;
            assert(0 <= t);
            assert(count_above(to_int_seq(inventory@), t) <= orders as int);
            assert(t == 0 || count_above(to_int_seq(inventory@), t - 1) > orders as int);
            assert(total as int == value_above(to_int_seq(inventory@), t) + (orders as int - count_above(to_int_seq(inventory@), t)) * t);
            assert(0 <= (total % modulo) < modulo);
        }

        (total % modulo) as i32
    }
}

}
