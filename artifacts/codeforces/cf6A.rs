use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn triangle_inequality(a: int, b: int, c: int) -> bool {
    a + b > c && a + c > b && b + c > a
}

pub open spec fn segment_inequality(a: int, b: int, c: int) -> bool {
    a + b == c || a + c == b || b + c == a
}

pub open spec fn valid_triple(i: int, j: int, k: int) -> bool {
    0 <= i < 4 && 0 <= j < 4 && 0 <= k < 4 && i != j && i != k && j != k
}

impl Solution {
    pub fn has_triangle(sticks: Vec<i32>) -> (res: bool)
        requires
            sticks.len() == 4,
            forall|i: int| 0 <= i < 4 ==> 1 <= #[trigger] sticks[i] as int <= 100,
        ensures
            res == exists|i: int, j: int, k: int|
                valid_triple(i, j, k)
                && triangle_inequality(sticks@[i] as int, sticks@[j] as int, sticks@[k] as int),
    {
        let mut found = false;
        let mut i = 0usize;
        while i < 4
            invariant
                sticks.len() == 4,
                forall|t: int| 0 <= t < 4 ==> 1 <= #[trigger] sticks[t] as int <= 100,
                0 <= i <= 4,
                found <==> exists|a: int, b: int, c: int|
                    0 <= a < i && valid_triple(a, b, c)
                    && triangle_inequality(sticks@[a] as int, sticks@[b] as int, sticks@[c] as int),
            decreases 4 - i,
        {
            let mut j = 0usize;
            while j < 4
                invariant
                    sticks.len() == 4,
                    forall|t: int| 0 <= t < 4 ==> 1 <= #[trigger] sticks[t] as int <= 100,
                    0 <= i < 4,
                    0 <= j <= 4,
                    found <==> exists|a: int, b: int, c: int|
                        (0 <= a < i || (a == i && 0 <= b < j)) && valid_triple(a, b, c)
                        && triangle_inequality(sticks@[a] as int, sticks@[b] as int, sticks@[c] as int),
                decreases 4 - j,
            {
                let mut k = 0usize;
                while k < 4
                    invariant
                        sticks.len() == 4,
                        forall|t: int| 0 <= t < 4 ==> 1 <= #[trigger] sticks[t] as int <= 100,
                        0 <= i < 4,
                        0 <= j < 4,
                        0 <= k <= 4,
                        found <==> exists|a: int, b: int, c: int|
                            (0 <= a < i || (a == i && 0 <= b < j) || (a == i && b == j && 0 <= c < k))
                            && valid_triple(a, b, c)
                            && triangle_inequality(sticks@[a] as int, sticks@[b] as int, sticks@[c] as int),
                    decreases 4 - k,
                {
                    if i != j && i != k && j != k {
                        let a = sticks[i] as i64;
                        let b = sticks[j] as i64;
                        let c = sticks[k] as i64;
                        if a + b > c && a + c > b && b + c > a {
                            found = true;
                            proof {
                                assert(valid_triple(i as int, j as int, k as int)
                                    && triangle_inequality(sticks@[i as int] as int, sticks@[j as int] as int, sticks@[k as int] as int));
                            }
                        }
                    }
                    k += 1;
                }
                j += 1;
            }
            i += 1;
        }
        found
    }

    pub fn has_segment(sticks: Vec<i32>) -> (res: bool)
        requires
            sticks.len() == 4,
            forall|i: int| 0 <= i < 4 ==> 1 <= #[trigger] sticks[i] as int <= 100,
        ensures
            res == exists|i: int, j: int, k: int|
                valid_triple(i, j, k)
                && segment_inequality(sticks@[i] as int, sticks@[j] as int, sticks@[k] as int),
    {
        let mut found = false;
        let mut i = 0usize;
        while i < 4
            invariant
                sticks.len() == 4,
                forall|t: int| 0 <= t < 4 ==> 1 <= #[trigger] sticks[t] as int <= 100,
                0 <= i <= 4,
                found <==> exists|a: int, b: int, c: int|
                    0 <= a < i && valid_triple(a, b, c)
                    && segment_inequality(sticks@[a] as int, sticks@[b] as int, sticks@[c] as int),
            decreases 4 - i,
        {
            let mut j = 0usize;
            while j < 4
                invariant
                    sticks.len() == 4,
                    forall|t: int| 0 <= t < 4 ==> 1 <= #[trigger] sticks[t] as int <= 100,
                    0 <= i < 4,
                    0 <= j <= 4,
                    found <==> exists|a: int, b: int, c: int|
                        (0 <= a < i || (a == i && 0 <= b < j)) && valid_triple(a, b, c)
                        && segment_inequality(sticks@[a] as int, sticks@[b] as int, sticks@[c] as int),
                decreases 4 - j,
            {
                let mut k = 0usize;
                while k < 4
                    invariant
                        sticks.len() == 4,
                        forall|t: int| 0 <= t < 4 ==> 1 <= #[trigger] sticks[t] as int <= 100,
                        0 <= i < 4,
                        0 <= j < 4,
                        0 <= k <= 4,
                        found <==> exists|a: int, b: int, c: int|
                            (0 <= a < i || (a == i && 0 <= b < j) || (a == i && b == j && 0 <= c < k))
                            && valid_triple(a, b, c)
                            && segment_inequality(sticks@[a] as int, sticks@[b] as int, sticks@[c] as int),
                    decreases 4 - k,
                {
                    if i != j && i != k && j != k {
                        let a = sticks[i] as i64;
                        let b = sticks[j] as i64;
                        let c = sticks[k] as i64;
                        if a + b == c || a + c == b || b + c == a {
                            found = true;
                            proof {
                                assert(valid_triple(i as int, j as int, k as int)
                                    && segment_inequality(sticks@[i as int] as int, sticks@[j as int] as int, sticks@[k as int] as int));
                            }
                        }
                    }
                    k += 1;
                }
                j += 1;
            }
            i += 1;
        }
        found
    }
}

}
