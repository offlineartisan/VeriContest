use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn in_circular_range(s: int, start: int, end: int, n: int) -> bool {
        if start <= end {
            start <= s && s <= end
        } else {
            (1 <= s && s <= end) || (start <= s && s <= n)
        }
    }

    pub fn most_visited(n: i32, rounds: Vec<i32>) -> (result: Vec<i32>)
        requires
            2 <= n <= 100,
            rounds.len() >= 2,
            rounds.len() <= 101,
            forall |i: int| 0 <= i < rounds.len() ==> 1 <= #[trigger] rounds[i] <= n,
            forall |i: int| 0 <= i < rounds.len() - 1 ==> (#[trigger] rounds[i]) != rounds[i + 1],
        ensures
            result@.len() >= 1,
            forall |i: int| 0 <= i < result@.len() ==> 1 <= #[trigger] result@[i] <= n,
            forall |i: int, j: int| 0 <= i < j < result@.len() ==> result@[i] < result@[j],
            forall |i: int| 0 <= i < result@.len() ==>
                Self::in_circular_range(
                    (#[trigger] result@[i]) as int,
                    rounds[0] as int,
                    rounds[rounds.len() - 1] as int,
                    n as int,
                ),
            forall |s: int| 1 <= s <= n as int && (#[trigger] Self::in_circular_range(
                s,
                rounds[0] as int,
                rounds[rounds.len() - 1] as int,
                n as int,
            )) ==> exists |i: int| 0 <= i < result@.len() && result@[i] as int == s,
    {
        let start = rounds[0];
        let end_val = rounds[rounds.len() - 1];
        let mut result: Vec<i32> = Vec::new();
        if start <= end_val {
            let mut s = start;
            while s <= end_val
                invariant
                    2 <= n <= 100,
                    1 <= start <= end_val <= n,
                    start <= s <= end_val + 1,
                    result@.len() == (s - start) as int,
                    forall |i: int| 0 <= i < result@.len() ==> result@[i] == start + i,
                decreases end_val + 1 - s,
            {
                result.push(s);
                s = s + 1;
            }
            proof {
                assert forall |x: int| 1 <= x <= n as int && (#[trigger] Self::in_circular_range(
                    x,
                    rounds[0] as int,
                    rounds[rounds.len() - 1] as int,
                    n as int,
                )) implies exists |i: int| 0 <= i < result@.len() && result@[i] as int == x by {
                    let i = x - start as int;
                    assert(0 <= i < result@.len() && result@[i] as int == x);
                }
            }
        } else {
            let mut s: i32 = 1;
            while s <= end_val
                invariant
                    2 <= n <= 100,
                    1 <= end_val < start <= n,
                    1 <= s <= end_val + 1,
                    result@.len() == (s - 1) as int,
                    forall |i: int| 0 <= i < result@.len() ==> result@[i] == 1 + i,
                decreases end_val + 1 - s,
            {
                result.push(s);
                s = s + 1;
            }
            s = start;
            while s <= n
                invariant
                    2 <= n <= 100,
                    1 <= end_val < start <= n,
                    start <= s <= n + 1,
                    result@.len() == end_val as int + (s - start) as int,
                    forall |i: int| 0 <= i < end_val as int ==> result@[i] == 1 + i,
                    forall |i: int| end_val as int <= i < result@.len() ==> result@[i] == start + (i - end_val as int),
                decreases n + 1 - s,
            {
                result.push(s);
                s = s + 1;
            }
            proof {
                assert forall |x: int| 1 <= x <= n as int && (#[trigger] Self::in_circular_range(
                    x,
                    rounds[0] as int,
                    rounds[rounds.len() - 1] as int,
                    n as int,
                )) implies exists |i: int| 0 <= i < result@.len() && result@[i] as int == x by {
                    if x <= end_val as int {
                        let i = x - 1;
                        assert(0 <= i < result@.len() && result@[i] as int == x);
                    } else {
                        let i = end_val as int + (x - start as int);
                        assert(0 <= i < result@.len() && result@[i] as int == x);
                    }
                }
            }
        }
        result
    }
}

}
