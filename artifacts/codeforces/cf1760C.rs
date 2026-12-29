use vstd::prelude::*;

fn main() {}

verus! {

pub open spec fn valid_advantage(s: Seq<i64>, i: int, d: int) -> bool {
    exists|j: int| {
        &&& 0 <= j < s.len()
        &&& j != i
        &&& d == s[i] as int - s[j] as int
        &&& forall|k: int| 0 <= k < s.len() && k != i ==> s[k] as int <= #[trigger] s[j] as int
    }
}

pub struct Solution;

impl Solution {
    pub fn advantages(s: Vec<i64>) -> (result: Vec<i64>)
        requires
            2 <= s.len() <= 200_000,
            forall|i: int| 0 <= i < s.len() ==> 1 <= #[trigger] s[i] <= 1_000_000_000,
        ensures
            result.len() == s.len(),
            forall|i: int| 0 <= i < s.len() ==> valid_advantage(s@, i, result[i] as int),
    {
        let n = s.len();
        let mut max1: i64 = s[0];
        let mut idx1: usize = 0;
        let mut max2: i64 = s[1];
        let mut idx2: usize = 1;

        if max2 > max1 {
            let tv = max1;
            let ti = idx1;
            max1 = max2;
            idx1 = idx2;
            max2 = tv;
            idx2 = ti;
        }

        let mut t: usize = 2;
        while t < n
            invariant
                2 <= t <= n,
                n == s.len(),
                0 <= idx1 < t,
                0 <= idx2 < t,
                idx1 != idx2,
                max1 == s[idx1 as int],
                max2 == s[idx2 as int],
                max2 <= max1,
                forall|k: int| 0 <= k < t as int ==> #[trigger] s[k] <= max1,
                forall|k: int| 0 <= k < t as int && k != idx1 as int ==> #[trigger] s[k] <= max2,
            decreases n - t,
        {
            if s[t] > max1 {
                max2 = max1;
                idx2 = idx1;
                max1 = s[t];
                idx1 = t;
            } else if s[t] > max2 {
                max2 = s[t];
                idx2 = t;
            }
            t = t + 1;
        }

        let mut result: Vec<i64> = Vec::with_capacity(n);
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == s.len(),
                result.len() == i,
                0 <= idx1 < n,
                0 <= idx2 < n,
                idx1 != idx2,
                max1 == s[idx1 as int],
                max2 == s[idx2 as int],
                forall|k: int| 0 <= k < n as int ==> 1 <= #[trigger] s[k] <= 1_000_000_000,
                forall|k: int| 0 <= k < n as int ==> #[trigger] s[k] <= max1,
                forall|k: int| 0 <= k < n as int && k != idx1 as int ==> #[trigger] s[k] <= max2,
                forall|k: int| 0 <= k < i as int ==> valid_advantage(s@, k, #[trigger] result[k] as int),
            decreases n - i,
        {
            let best: i64;
            if i == idx1 {
                best = max2;
            } else {
                best = max1;
            }

            result.push(s[i] - best);
            proof {
                let j: int = if i == idx1 { idx2 as int } else { idx1 as int };
                assert(0 <= j < s.len() && j != i as int);
                assert(result[i as int] as int == s[i as int] as int - s[j] as int);
                assert(forall|k: int| 0 <= k < s.len() && k != i as int ==> s[k] as int <= #[trigger] s[j] as int);
                assert(valid_advantage(s@, i as int, result[i as int] as int));
            }
            i = i + 1;
        }

        result
    }
}

}
