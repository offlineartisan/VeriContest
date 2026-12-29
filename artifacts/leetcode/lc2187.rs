use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn capped_trips_prefix(time: Seq<i32>, t: int, cap: int, n: int) -> int
        decreases n,
    {
        if n <= 0 {
            0
        } else {
            let prev = Self::capped_trips_prefix(time, t, cap, n - 1);
            let s = prev + t / (time[n - 1] as int);
            if s >= cap { cap } else { s }
        }
    }

    pub open spec fn feasible(time: Seq<i32>, t: int, total: int) -> bool {
        Self::capped_trips_prefix(time, t, total, time.len() as int) == total
    }

    proof fn lemma_capped_trips_mono(time: Seq<i32>, t1: int, t2: int, cap: int, n: int)
        requires
            0 <= n <= time.len(),
            forall |i: int| 0 <= i < time.len() ==> 1 <= #[trigger] time[i],
            0 <= t1 <= t2,
            0 <= cap,
        ensures
            0 <= Self::capped_trips_prefix(time, t1, cap, n) <= cap,
            0 <= Self::capped_trips_prefix(time, t2, cap, n) <= cap,
            Self::capped_trips_prefix(time, t1, cap, n) <= Self::capped_trips_prefix(time, t2, cap, n),
        decreases n,
    {
        if n > 0 {
            Self::lemma_capped_trips_mono(time, t1, t2, cap, n - 1);
            let d = time[n - 1] as int;
            assert(0 <= t1 / d <= t2 / d) by(nonlinear_arith)
                requires 0 <= t1 <= t2, 1 <= d;
        }
    }

    proof fn lemma_capped_trips_saturated(time: Seq<i32>, t: int, cap: int, m: int, n: int)
        requires
            0 <= m <= n <= time.len(),
            forall |i: int| 0 <= i < time.len() ==> 1 <= #[trigger] time[i],
            0 <= t,
            0 <= cap,
            Self::capped_trips_prefix(time, t, cap, m) == cap,
        ensures
            Self::capped_trips_prefix(time, t, cap, n) == cap,
        decreases n - m,
    {
        if n > m {
            Self::lemma_capped_trips_saturated(time, t, cap, m, n - 1);
            let d = time[n - 1] as int;
            assert(t / d >= 0) by(nonlinear_arith)
                requires 0 <= t, 1 <= d;
        }
    }

    fn can_finish(time: &Vec<i32>, t: i64, total: i32) -> (ok: bool)
        requires
            1 <= time.len() <= 100000,
            forall |i: int| 0 <= i < time.len() ==> 1 <= #[trigger] time[i] <= 10000000,
            1 <= t <= 100000000000000,
            1 <= total <= 10000000,
        ensures
            ok == Self::feasible(time@, t as int, total as int),
    {
        let mut trips: i64 = 0;
        let target = total as i64;
        let mut i: usize = 0;
        while i < time.len()
            invariant
                1 <= time.len() <= 100000,
                forall |k: int| 0 <= k < time.len() ==> 1 <= #[trigger] time[k] <= 10000000,
                1 <= t <= 100000000000000,
                1 <= total <= 10000000,
                target == total as i64,
                0 <= i <= time.len(),
                0 <= trips <= target,
                trips as int == Self::capped_trips_prefix(time@, t as int, total as int, i as int),
            decreases time.len() - i,
        {
            proof {
                let d = time[i as int] as int;
                assert(0 <= (t as int) / d <= t as int) by(nonlinear_arith)
                    requires 1 <= t <= 100000000000000, 1 <= d <= 10000000;
            }
            let add = t / (time[i] as i64);
            if trips >= target - add {
                trips = target;
            } else {
                trips = trips + add;
            }
            i = i + 1;
        }
        trips == target
    }

    pub fn minimum_time(time: Vec<i32>, total_trips: i32) -> (ans: i64)
        requires
            1 <= time.len() <= 100000,
            forall |i: int| 0 <= i < time.len() ==> 1 <= #[trigger] time[i] <= 10000000,
            1 <= total_trips <= 10000000,
        ensures
            1 <= ans <= 100000000000000,
            Self::feasible(time@, ans as int, total_trips as int),
            forall |t: int| 1 <= t < ans ==> !#[trigger] Self::feasible(time@, t, total_trips as int),
    {
        let mut left: i64 = 1;
        let mut right: i64 = 100000000000000;
        proof {
            let d0 = time[0] as int;
            assert(100000000000000int / d0 >= 10000000int) by(nonlinear_arith)
                requires 1 <= d0 <= 10000000;
            assert(Self::capped_trips_prefix(time@, 100000000000000, total_trips as int, 0) == 0);
            assert(Self::capped_trips_prefix(time@, 100000000000000, total_trips as int, 1) == total_trips as int);
            Self::lemma_capped_trips_saturated(time@, 100000000000000, total_trips as int, 1, time.len() as int);
        }
        while left < right
            invariant
                1 <= time.len() <= 100000,
                forall |i: int| 0 <= i < time.len() ==> 1 <= #[trigger] time[i] <= 10000000,
                1 <= total_trips <= 10000000,
                1 <= left <= right <= 100000000000000,
                Self::feasible(time@, right as int, total_trips as int),
                forall |t: int| 1 <= t < left ==> !#[trigger] Self::feasible(time@, t, total_trips as int),
            decreases right - left,
        {
            let mid = left + (right - left) / 2;
            if Self::can_finish(&time, mid, total_trips) {
                right = mid;
            } else {
                proof {
                    assert forall |t: int| 1 <= t < mid + 1 implies !#[trigger] Self::feasible(time@, t, total_trips as int) by {
                        if t <= mid {
                            Self::lemma_capped_trips_mono(time@, t, mid as int, total_trips as int, time.len() as int);
                        }
                    };
                }
                left = mid + 1;
            }
        }
        left
    }
}

}
