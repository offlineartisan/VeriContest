use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn sum_dim(vec: Seq<i32>, n: int, d: int) -> int
    recommends
        0 <= d < 3,
        0 <= n,
        3 * n <= vec.len(),
    decreases n,
{
    if n <= 0 {
        0
    } else {
        vec[3 * (n - 1) + d] as int + sum_dim(vec, n - 1, d)
    }
}

pub open spec fn forces_equilibrium(vec: Seq<i32>, n: int) -> bool
    recommends
        1 <= n,
        3 * n <= vec.len(),
{
    forall|d: int| 0 <= d < 3 ==> #[trigger] sum_dim(vec, n, d) == 0
}

impl Solution {
    pub fn is_equilibrium(vec: Vec<i32>, n: usize) -> (res: bool)
        requires
            1 <= n <= 100,
            vec.len() == 3 * n,
            forall|i: int| 0 <= i < vec.len() ==> -100 <= #[trigger] vec[i] <= 100,
        ensures
            res == forces_equilibrium(vec@, n as int),
    {
        let mut sum_x = 0i64;
        let mut sum_y = 0i64;
        let mut sum_z = 0i64;
        let mut i = 0usize;
        while i < n
            invariant
                1 <= n <= 100,
                vec.len() == 3 * n,
                forall|k: int| 0 <= k < vec.len() ==> -100 <= #[trigger] vec[k] <= 100,
                0 <= i <= n,
                sum_x as int == sum_dim(vec@, i as int, 0),
                sum_y as int == sum_dim(vec@, i as int, 1),
                sum_z as int == sum_dim(vec@, i as int, 2),
                -100 * (i as int) <= sum_x as int <= 100 * (i as int),
                -100 * (i as int) <= sum_y as int <= 100 * (i as int),
                -100 * (i as int) <= sum_z as int <= 100 * (i as int),
            decreases n - i,
        {
            sum_x += vec[3 * i] as i64;
            sum_y += vec[3 * i + 1] as i64;
            sum_z += vec[3 * i + 2] as i64;
            i += 1;
        }
        proof {
            if sum_x == 0 && sum_y == 0 && sum_z == 0 {
                assert forall|d: int| 0 <= d < 3 implies #[trigger] sum_dim(vec@, n as int, d) == 0 by {
                    assert(d == 0 || d == 1 || d == 2);
                };
            } else {
                if sum_x != 0 {
                    assert(sum_dim(vec@, n as int, 0) != 0);
                } else if sum_y != 0 {
                    assert(sum_dim(vec@, n as int, 1) != 0);
                } else {
                    assert(sum_dim(vec@, n as int, 2) != 0);
                }
            }
        }
        sum_x == 0 && sum_y == 0 && sum_z == 0
    }
}

}
