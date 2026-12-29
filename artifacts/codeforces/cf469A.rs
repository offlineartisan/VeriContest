use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn level_in_seq(seq: Seq<i32>, level: int) -> bool {
    exists|i: int| 0 <= i < seq.len() && #[trigger] seq[i] == level
}

pub open spec fn level_passable(level: int, x_levels: Seq<i32>, y_levels: Seq<i32>) -> bool {
    level_in_seq(x_levels, level) || level_in_seq(y_levels, level)
}

impl Solution {
    pub fn can_be_the_guy(n: i32, x_levels: Vec<i32>, y_levels: Vec<i32>) -> (res: bool)
        requires
            1 <= n <= 100,
            x_levels.len() <= n as usize,
            y_levels.len() <= n as usize,
            forall|i: int| 0 <= i < x_levels.len() ==> 1 <= #[trigger] x_levels[i] && x_levels[i] <= n,
            forall|i: int| 0 <= i < y_levels.len() ==> 1 <= #[trigger] y_levels[i] && y_levels[i] <= n,
            forall|i: int, j: int| 0 <= i < j < x_levels.len() ==> x_levels[i] != x_levels[j],
            forall|i: int, j: int| 0 <= i < j < y_levels.len() ==> y_levels[i] != y_levels[j],
        ensures
            res == (forall|k: int| 1 <= k && k <= (n as int) ==> #[trigger] level_passable(k, x_levels@, y_levels@)),
    {
        let mut k = 1i32;
        while k <= n
            invariant
                1 <= k <= n + 1,
                1 <= n <= 100,
                forall|lvl: int| 1 <= lvl < k as int ==> #[trigger] level_passable(lvl, x_levels@, y_levels@),
            decreases n + 1 - k,
        {
            let x_len = x_levels.len();
            let y_len = y_levels.len();
            let mut found = false;
            let mut i = 0usize;
            while i < x_len && !found
                invariant
                    0 <= i <= x_len,
                    x_len == x_levels.len(),
                    found ==> level_in_seq(x_levels@, k as int),
                    !found ==> forall|idx: int| 0 <= idx < i as int ==> x_levels@[idx] != k,
                decreases x_len - i + if !found { 1int } else { 0int },
            {
                if x_levels[i] == k {
                    found = true;
                } else {
                    i += 1;
                }
            }
            if !found {
                i = 0;
                while i < y_len && !found
                    invariant
                        0 <= i <= y_len,
                        y_len == y_levels.len(),
                        found ==> level_in_seq(y_levels@, k as int),
                        !found ==> forall|idx: int| 0 <= idx < i as int ==> y_levels@[idx] != k,
                    decreases y_len - i + if !found { 1int } else { 0int },
                {
                    if y_levels[i] == k {
                        found = true;
                    } else {
                        i += 1;
                    }
                }
            }
            if !found {
                proof {
                    assert(!level_passable(k as int, x_levels@, y_levels@));
                }
                return false;
            }
            k += 1;
        }
        true
    }
}

}
