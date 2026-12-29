use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub fn daily_temperatures(temperatures: Vec<i32>) -> (res: Vec<i32>)
        requires
            1 <= temperatures.len() <= 100_000,
            forall |i: int| 0 <= i < temperatures.len() ==> 30 <= #[trigger] temperatures[i] <= 100,
        ensures
            res.len() == temperatures.len(),
            forall |i: int| 0 <= i < temperatures.len() ==>
                0 <= #[trigger] res[i] && res[i] as int <= temperatures.len() - 1 - i
                && if res[i] == 0 {
                    forall |j: int| i < j < temperatures.len() ==> temperatures[j] <= temperatures[i]
                } else {
                    let d = res[i] as int;
                    1 <= d && i + d < temperatures.len()
                    && temperatures[i + d] > temperatures[i]
                    && forall |j: int| i < j < i + d ==> temperatures[j] <= temperatures[i]
                },
    {
        let n = temperatures.len();

        let mut res: Vec<i32> = Vec::new();
        let mut idx: usize = 0;
        while idx < n
            invariant
                0 <= idx <= n,
                n == temperatures.len(),
                res.len() == idx,
            decreases n - idx,
        {
            res.push(0);
            idx = idx + 1;
        }

        let mut next_pos: Vec<usize> = Vec::new();
        let mut t0: usize = 0;
        while t0 <= 100
            invariant
                0 <= t0 <= 101,
                next_pos.len() == t0,
                forall |k: int| 0 <= k < t0 ==> next_pos[k] == n,
            decreases 101 - t0,
        {
            next_pos.push(n);
            t0 = t0 + 1;
        }

        let mut i: usize = n;
        while i > 0
            invariant
                0 <= i <= n,
                n == temperatures.len(),
                1 <= n <= 100_000,
                forall |k: int| 0 <= k < n ==> 30 <= #[trigger] temperatures[k] <= 100,
                res.len() == n,
                next_pos.len() == 101,
                forall |tt: int| 0 <= tt <= 100 ==> i <= #[trigger] next_pos[tt] <= n,
                forall |tt: int| 0 <= tt <= 100 && #[trigger] next_pos[tt] < n ==>
                    temperatures[next_pos[tt] as int] == tt,
                forall |tt: int, j: int| 0 <= tt <= 100 && i <= j < #[trigger] next_pos[tt] ==>
                    #[trigger] temperatures[j] != tt,
                forall |k: int| i <= k < n ==>
                    0 <= #[trigger] res[k] && res[k] as int <= n - 1 - k
                    && if res[k] == 0 {
                        forall |j: int| k < j < n ==> temperatures[j] <= temperatures[k]
                    } else {
                        let d = res[k] as int;
                        1 <= d && k + d < n
                        && temperatures[k + d] > temperatures[k]
                        && forall |j: int| k < j < k + d ==> temperatures[j] <= temperatures[k]
                    },
            decreases i,
        {
            let idx = i - 1;
            let cur = temperatures[idx] as usize;
            let mut best: usize = n;
            let mut t: usize = cur + 1;
            while t <= 100
                invariant
                    idx == i - 1,
                    0 < i <= n,
                    n == temperatures.len(),
                    1 <= n <= 100_000,
                    forall |k: int| 0 <= k < n ==> 30 <= #[trigger] temperatures[k] <= 100,
                    cur == temperatures[idx as int],
                    30 <= cur <= 100,
                    cur + 1 <= t <= 101,
                    next_pos.len() == 101,
                    forall |tt: int| 0 <= tt <= 100 ==> i <= #[trigger] next_pos[tt] <= n,
                    forall |tt: int| 0 <= tt <= 100 && #[trigger] next_pos[tt] < n ==>
                        temperatures[next_pos[tt] as int] == tt,
                    forall |tt: int, j: int| 0 <= tt <= 100 && i <= j < #[trigger] next_pos[tt] ==>
                        #[trigger] temperatures[j] != tt,
                    i <= best <= n,
                    best < n ==> temperatures[best as int] > cur,
                    forall |tt: int| cur < tt < t ==> best <= #[trigger] next_pos[tt],
                decreases 101 - t,
            {
                let candidate = next_pos[t];
                if candidate < best {
                    best = candidate;
                }
                t = t + 1;
            }

            proof {
                assert forall |j: int| idx < j < best implies temperatures[j] <= temperatures[idx as int] by {
                    let tj = temperatures[j] as int;
                    if tj > cur as int {
                        assert(best <= next_pos[tj]);
                        assert(i <= j < next_pos[tj]);
                        assert(temperatures[j] != tj);
                    }
                }
            }

            if best < n {
                let d: i32 = (best - idx) as i32;
                res[idx] = d;
            } else {
                res[idx] = 0;
            }

            next_pos[cur] = idx;
            i = idx;
        }

        res
    }
}

}
