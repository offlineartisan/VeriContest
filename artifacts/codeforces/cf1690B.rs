use vstd::prelude::*;

fn main() {}

verus! {

pub open spec fn is_valid_decrements(n: usize, a: Seq<i32>, b: Seq<i32>, max_diff: i32) -> bool {
    (forall|i: int| 0 <= i && i < n ==> a[i] >= b[i]) &&
    (forall|i: int| 0 <= i && i < n ==> a[i] - b[i] <= max_diff) &&
    (forall|i: int| 0 <= i && i < n ==>
        (a[i] - b[i] == max_diff || b[i] == 0))
}

pub open spec fn has_valid_decrements(n: usize, a: Seq<i32>, b: Seq<i32>) -> bool {
    exists|max_diff: i32| max_diff >= 0 && is_valid_decrements(n, a, b, max_diff)
}

pub struct Solution;

impl Solution {
    pub fn is_possible(n: usize, a: Vec<i32>, b: Vec<i32>) -> (res: bool)
        requires
            1 <= n && n <= 50000,
            a.len() == n,
            b.len() == n,
            forall|i: int| 0 <= i && i < n ==> 0 <= a@[i] && a@[i] <= 1000000000,
            forall|i: int| 0 <= i && i < n ==> 0 <= b@[i] && b@[i] <= 1000000000,
        ensures
            res == has_valid_decrements(n, a@, b@)
    {
        let mut max_diff: i32 = 0;
        let mut i: usize = 0;
        let mut possible = true;
        let ghost mut witness_idx: int = 0;
        let ghost mut lt_idx: int = 0;
        
        while i < n
            invariant
                0 <= i <= n,
                1 <= n <= 50000,
                a.len() == n,
                b.len() == n,
                forall|k: int| 0 <= k && k < n ==> 0 <= a@[k] && a@[k] <= 1000000000,
                forall|k: int| 0 <= k && k < n ==> 0 <= b@[k] && b@[k] <= 1000000000,
                0 <= max_diff <= 1000000000,
                possible ==> (forall|k: int| 0 <= k < i as int ==> a@[k] >= b@[k]),
                !possible ==> (0 <= lt_idx < i as int && a@[lt_idx] < b@[lt_idx]),
                forall|k: int| 0 <= k < i as int && a@[k] >= b@[k] ==> a@[k] - b@[k] <= max_diff,
                max_diff == 0 || (0 <= witness_idx < i as int && a@[witness_idx] >= b@[witness_idx] && a@[witness_idx] - b@[witness_idx] == max_diff),
            decreases n - i,
        {
            if a[i] < b[i] {
                possible = false;
                proof {
                    lt_idx = i as int;
                }
            } else {
                let diff = a[i] - b[i];
                if diff > max_diff {
                    max_diff = diff;
                    proof {
                        witness_idx = i as int;
                    }
                }
            }
            i += 1;
        }
        
        if !possible {
            proof {
                assert(0 <= lt_idx < n && a@[lt_idx] < b@[lt_idx]);
                assert(!has_valid_decrements(n, a@, b@));
            }
            return false;
        }
        
        let mut j: usize = 0;
        let ghost mut bad_idx: int = 0;
        while j < n
            invariant
                0 <= j <= n,
                1 <= n <= 50000,
                a.len() == n,
                b.len() == n,
                forall|k: int| 0 <= k && k < n ==> 0 <= a@[k] && a@[k] <= 1000000000,
                forall|k: int| 0 <= k && k < n ==> 0 <= b@[k] && b@[k] <= 1000000000,
                0 <= max_diff <= 1000000000,
                forall|k: int| 0 <= k < n ==> a@[k] >= b@[k],
                forall|k: int| 0 <= k < n ==> a@[k] - b@[k] <= max_diff,
                max_diff == 0 || (0 <= witness_idx < n && a@[witness_idx] - b@[witness_idx] == max_diff),
                possible ==> (forall|k: int| 0 <= k < j as int ==> (a@[k] - b@[k] == max_diff || b@[k] == 0)),
                !possible ==> (0 <= bad_idx < j as int && a@[bad_idx] - b@[bad_idx] < max_diff && b@[bad_idx] != 0),
            decreases n - j,
        {
            let diff = a[j] - b[j];
            if diff < max_diff && b[j] != 0 {
                possible = false;
                proof {
                    bad_idx = j as int;
                }
            }
            j += 1;
        }
        
        proof {
            if possible {
                assert(is_valid_decrements(n, a@, b@, max_diff));
            } else {
                assert(0 <= bad_idx < n && a@[bad_idx] - b@[bad_idx] < max_diff && b@[bad_idx] != 0);
                assert(max_diff > 0);
                assert(0 <= witness_idx < n && a@[witness_idx] - b@[witness_idx] == max_diff);
                assert forall|d: i32| d >= 0 implies !is_valid_decrements(n, a@, b@, d) by {
                    if is_valid_decrements(n, a@, b@, d) {
                        assert(a@[witness_idx] - b@[witness_idx] <= d);
                        assert(a@[bad_idx] - b@[bad_idx] == d || b@[bad_idx] == 0);
                    }
                };
            }
        }
        possible
    }
}

}
