use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub fn my_sqrt(x: i32) -> (res: i32) 
        requires 
            0 <= x <= i32::MAX, 
        ensures 
            (res as int) * (res as int) <= x as int
                && ((res as int) + 1) * ((res as int) + 1) > x as int,
    {
        let num: u64 = x as u64;
        let mut i: u64 = 0;
        let mut j: u64 = num;
        let mut found: bool = false; 

        assert(((num as int) + 1) * ((num as int) + 1) > num as int) by (nonlinear_arith)
            requires
                num >= 0,
        ;

        while i <= j && !found
            invariant
                num == x as u64,
                0 <= x <= i32::MAX,
                0 <= i <= num + 1,
                0 <= j <= num,
                i <= j + 1,
                found ==> i <= j && (((i + j) / 2) as int) * (((i + j) / 2) as int) == num as int,
                !found ==> (i == 0 || ((i as int) - 1) * ((i as int) - 1) < num as int),
                !found ==> ((j as int) + 1) * ((j as int) + 1) > num as int,
            decreases if found { 0int } else { (j as int) - (i as int) + 2 },
        {
            let mid = (i + j) / 2;
            assert((mid as int) * (mid as int) <= (i32::MAX as int) * (i32::MAX as int)) by (nonlinear_arith)
                requires
                    0 <= mid <= i32::MAX,
            ;
            let tmp = mid * mid;

            if tmp == num {
                found = true;
            } else if tmp > num {
                assert(mid >= 1) by (nonlinear_arith)
                    requires
                        tmp == mid * mid,
                        tmp > num,
                        num >= 0,
                ;
                j = mid - 1;
            } else {
                i = mid + 1;
            }
        }

        proof {
            let r = ((i + j) / 2) as int;
            if found {
                assert((r + 1) * (r + 1) > num as int) by (nonlinear_arith)
                    requires
                        r >= 0,
                        r * r == num as int,
                ;
            } else {
                assert(i == j + 1);
                assert(r == j as int);
                assert(r * r < num as int);
            }
        }

        ((i + j) / 2) as i32
    }
}

}
