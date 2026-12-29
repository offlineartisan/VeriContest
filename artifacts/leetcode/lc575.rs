use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn has_val(s: Seq<i32>, v: i32) -> bool {
        exists|i: int| 0 <= i < s.len() && s[i] == v
    }

    pub open spec fn num_distinct(s: Seq<i32>) -> int
        decreases s.len(),
    {
        if s.len() == 0 {
            0int
        } else {
            let rest = Self::num_distinct(s.drop_last());
            if Self::has_val(s.drop_last(), s.last()) {
                rest
            } else {
                rest + 1
            }
        }
    }

    pub fn distribute_candies(candy_type: Vec<i32>) -> (res: i32)
        requires
            candy_type.len() % 2 == 0,
            2 <= candy_type.len() <= 10_000,
            forall|i: int| 0 <= i < candy_type.len() ==>
                -100_000 <= #[trigger] candy_type[i] <= 100_000,
        ensures
            res == if Self::num_distinct(candy_type@) <= candy_type.len() / 2 {
                Self::num_distinct(candy_type@) as i32
            } else {
                (candy_type.len() / 2) as i32
            },
    {
        let mut seen: Vec<bool> = Vec::new();
        let mut fill_idx = 0usize;
        while fill_idx < 200001usize
            invariant
                0 <= fill_idx <= 200001,
                seen.len() == fill_idx,
                forall|k: int| 0 <= k < fill_idx ==> !seen[k],
            decreases 200001 - fill_idx,
        {
            seen.push(false);
            fill_idx += 1;
        }
        let mut distinct = 0i32;
        let n = candy_type.len();
        let mut i = 0usize;
        while i < n
            invariant
                n == candy_type.len(),
                2 <= n <= 10_000,
                n % 2 == 0,
                0 <= i <= n,
                seen.len() == 200001,
                forall|k: int| 0 <= k < n ==> -100_000 <= #[trigger] candy_type[k] <= 100_000,
                forall|v: int| -100_000 <= v <= 100_000 ==>
                    (#[trigger] seen[v + 100_000] <==> Self::has_val(candy_type@.subrange(0, i as int), v as i32)),
                distinct as int == Self::num_distinct(candy_type@.subrange(0, i as int)),
                0 <= distinct <= i,
            decreases n - i,
        {
            let ci = candy_type[i];
            let offset = (ci as i64 + 100_000i64) as usize;
            proof {
                assert(candy_type@.subrange(0, (i + 1) as int).drop_last() =~= candy_type@.subrange(0, i as int));
                assert(candy_type@.subrange(0, (i + 1) as int).last() == ci);
                assert(seen[ci as int + 100_000] <==> Self::has_val(candy_type@.subrange(0, i as int), ci));
            }
            if !seen[offset] {
                seen.set(offset, true);
                distinct += 1;
            }
            proof {
                let s_old = candy_type@.subrange(0, i as int);
                let s_new = candy_type@.subrange(0, (i + 1) as int);
                assert forall|v: int| -100_000 <= v <= 100_000 implies
                    (#[trigger] seen[v + 100_000] <==> Self::has_val(s_new, v as i32)) by {
                    if v == ci as int {
                        assert(s_new[i as int] == v as i32);
                    } else {
                        if Self::has_val(s_new, v as i32) {
                            let idx = choose|idx: int| 0 <= idx < (i + 1) as int && s_new[idx] == v as i32;
                            assert(idx < i as int);
                            assert(s_old[idx] == v as i32);
                        }
                        if Self::has_val(s_old, v as i32) {
                            let idx = choose|idx: int| 0 <= idx < i as int && s_old[idx] == v as i32;
                            assert(s_new[idx] == v as i32);
                        }
                    }
                }
            }
            i += 1;
        }
        proof {
            assert(candy_type@.subrange(0, n as int) =~= candy_type@);
        }
        let half = (n / 2) as i32;
        if distinct <= half { distinct } else { half }
    }
}

}
