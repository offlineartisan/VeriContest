use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn spec_pow(base: int, exp: nat) -> int
        decreases exp,
    {
        if exp == 0 {
            1
        } else {
            base * Self::spec_pow(base, (exp - 1) as nat)
        }
    }

    pub fn poor_pigs(buckets: i32, minutes_to_die: i32, minutes_to_test: i32) -> (result: i32)
        requires
            1 <= buckets <= 1000,
            1 <= minutes_to_die <= minutes_to_test <= 100,
            1 <= minutes_to_test as int / minutes_to_die as int,
        ensures
            0 <= result,
            Self::spec_pow((minutes_to_test as int / minutes_to_die as int) + 1, result as nat) >= buckets as int,
            forall |r: int| 0 <= r < result as int ==> (#[trigger] Self::spec_pow((minutes_to_test as int / minutes_to_die as int) + 1, r as nat)) < buckets as int,
    {
        let states = minutes_to_test / minutes_to_die + 1;
        let mut pigs: i32 = 0;
        let mut capacity: i32 = 1;
        proof {
            assert(minutes_to_test as int / minutes_to_die as int <= minutes_to_test as int) by (nonlinear_arith)
                requires 1 <= minutes_to_die <= minutes_to_test <= 100;
            assert(2 <= states as int <= 101);
            assert(Self::spec_pow(states as int, 0nat) == 1);
        }
        while capacity < buckets
            invariant
                1 <= buckets <= 1000,
                states as int == (minutes_to_test as int / minutes_to_die as int) + 1,
                2 <= states as int <= 101,
                0 <= pigs,
                1 <= capacity,
                capacity as int >= pigs as int + 1,
                capacity as int == Self::spec_pow(states as int, pigs as nat),
                forall |r: int| 0 <= r < pigs as int ==> (#[trigger] Self::spec_pow(states as int, r as nat)) < buckets as int,
            decreases if capacity < buckets { buckets as int - capacity as int } else { 0int },
        {
            let old_capacity = capacity;
            proof {
                assert(old_capacity as int * states as int == states as int * old_capacity as int) by (nonlinear_arith);
                assert(old_capacity as int * states as int >= 2 * old_capacity as int) by (nonlinear_arith)
                    requires 1 <= old_capacity, 2 <= states;
                assert(old_capacity as int * states as int <= 1000 * 101) by (nonlinear_arith)
                    requires 1 <= old_capacity, old_capacity < 1000, 2 <= states, states <= 101;
                assert(Self::spec_pow(states as int, (pigs + 1) as nat) == states as int * Self::spec_pow(states as int, pigs as nat));
            }
            let prod: i64 = old_capacity as i64 * states as i64;
            capacity = prod as i32;
            pigs += 1;
        }
        pigs
    }
}

}
