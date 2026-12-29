use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn to_int_seq(s: Seq<i32>) -> Seq<int> {
        Seq::new(s.len(), |i: int| s[i] as int)
    }

    pub open spec fn distribute_helper(remaining: int, n: int, step: int, acc: Seq<int>) -> Seq<int>
        decreases remaining,
    {
        if remaining <= 0 || n <= 0 || step < 0 {
            acc
        } else {
            let give = if remaining < step + 1 { remaining } else { step + 1 };
            let person = step % n;
            Self::distribute_helper(
                remaining - give,
                n,
                step + 1,
                acc.update(person, acc[person] + give),
            )
        }
    }

    pub open spec fn distribute_spec(candies: int, n: int) -> Seq<int> {
        Self::distribute_helper(candies, n, 0, Seq::new(n as nat, |_i: int| 0int))
    }

    pub fn distribute_candies(candies: i32, num_people: i32) -> (result: Vec<i32>)
        requires
            1 <= candies <= 1_000_000_000,
            1 <= num_people <= 1000,
        ensures
            result@.len() == num_people as int,
            forall |i: int| 0 <= i < num_people as int
                ==> (#[trigger] result@[i]) as int
                    == Self::distribute_spec(candies as int, num_people as int)[i],
    {
        let n = num_people as usize;
        let mut result: Vec<i32> = Vec::new();
        let mut idx: usize = 0;
        while idx < n
            invariant
                n == num_people as usize,
                1 <= num_people <= 1000,
                0 <= idx <= n,
                result@.len() == idx as int,
                forall |i: int| 0 <= i < idx as int ==> result@[i] == 0i32,
            decreases n - idx,
        {
            result.push(0i32);
            idx = idx + 1;
        }
        proof {
            assert(Self::to_int_seq(result@) =~= Seq::new(num_people as nat, |_i: int| 0int));
        }
        let mut remaining = candies;
        let mut step: i32 = 0;
        while remaining > 0
            invariant
                1 <= candies <= 1_000_000_000,
                1 <= num_people <= 1000,
                0 <= remaining <= candies,
                0 <= step,
                remaining as int + step as int <= candies as int,
                result@.len() == num_people as int,
                forall |i: int| 0 <= i < result@.len() ==> 0 <= #[trigger] result@[i] <= candies - remaining,
                Self::distribute_helper(remaining as int, num_people as int, step as int, Self::to_int_seq(result@))
                    == Self::distribute_spec(candies as int, num_people as int),
            decreases remaining,
        {
            let ghost old_acc = Self::to_int_seq(result@);
            let give: i32 = if remaining < step + 1 { remaining } else { step + 1 };
            let person_idx: i32 = step % num_people;
            let person: usize = person_idx as usize;
            let old_val: i32 = result[person];
            result.set(person, old_val + give);
            proof {
                assert(Self::to_int_seq(result@) =~= old_acc.update(person as int, old_acc[person as int] + give as int));
            }
            remaining = remaining - give;
            step = step + 1;
        }
        result
    }
}

}
