use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn closest_match(cards: Seq<i32>, v: i32, end: int) -> int
    decreases end
{
    if end <= 0 {
        -1
    } else if cards[end - 1] == v {
        end - 1
    } else {
        closest_match(cards, v, end - 1)
    }
}

pub open spec fn best_pickup_upto(cards: Seq<i32>, end: int) -> int
    decreases end
{
    if end <= 0 {
        -1
    } else {
        let prev_best = best_pickup_upto(cards, end - 1);
        let cm = closest_match(cards, cards[end - 1], end - 1);
        let cand = if cm == -1 { -1 } else { (end - 1) - cm + 1 };
        if cand == -1 {
            prev_best
        } else if prev_best == -1 || cand < prev_best {
            cand
        } else {
            prev_best
        }
    }
}

impl Solution {
    pub fn minimum_card_pickup(cards: Vec<i32>) -> (res: i32)
        requires
            1 <= cards.len() <= 100000,
            forall|i: int| 0 <= i < cards.len() ==> 0 <= #[trigger] cards[i] <= 1000000,
        ensures
            res == -1 ==> (forall|i: int, j: int| 0 <= i < j < cards.len() as int ==> #[trigger] cards[i] != #[trigger] cards[j]),
            res != -1 ==> (exists|i: int, j: int| 0 <= i < j < cards.len() as int && #[trigger] cards[i] == #[trigger] cards[j] && res as int == j - i + 1),
            res != -1 ==> (forall|i: int, j: int| 0 <= i < j < cards.len() as int && #[trigger] cards[i] == #[trigger] cards[j] ==> res as int <= j - i + 1),
    {
        let n = cards.len();
        let mut last_seen: Vec<i32> = Vec::new();
        let mut vi: usize = 0;
        while vi <= 1_000_000
            invariant
                0 <= vi <= 1_000_001,
                last_seen.len() == vi,
                forall|k: int| 0 <= k < vi ==> last_seen[k] == -1,
            decreases 1_000_001 - vi,
        {
            last_seen.push(-1);
            vi += 1;
        }

        let mut min_pickup: i32 = -1;
        let mut i: usize = 0;
        let ghost mut best_i: int = 0;
        let ghost mut best_j: int = 0;
        while i < n
            invariant
                n == cards.len(),
                1 <= n <= 100000,
                forall|k: int| 0 <= k < n ==> 0 <= #[trigger] cards[k] <= 1000000,
                0 <= i <= n,
                last_seen.len() == 1_000_001,
                forall|v: int| 0 <= v <= 1_000_000 ==> -1 <= #[trigger] last_seen[v] < i as int,
                forall|v: int| 0 <= v <= 1_000_000 && #[trigger] last_seen[v] != -1 ==> cards[last_seen[v] as int] == v,
                forall|k: int| 0 <= k < i ==> k <= last_seen[#[trigger] cards[k] as int],
                min_pickup == -1 ==> (forall|a: int, b: int| 0 <= a < b < i as int ==> #[trigger] cards[a] != #[trigger] cards[b]),
                min_pickup != -1 ==> (0 <= best_i < best_j < i as int && cards[best_i] == cards[best_j] && min_pickup as int == best_j - best_i + 1),
                min_pickup != -1 ==> (forall|a: int, b: int| 0 <= a < b < i as int && #[trigger] cards[a] == #[trigger] cards[b] ==> min_pickup as int <= b - a + 1),
            decreases n - i,
        {
            let v = cards[i] as usize;
            let prev = last_seen[v];
            if prev != -1 {
                let cand = (i as i32) - prev + 1;
                if min_pickup == -1 || cand < min_pickup {
                    min_pickup = cand;
                    proof {
                        best_i = prev as int;
                        best_j = i as int;
                    }
                }
            }
            proof {
                if min_pickup == -1 {
                    assert forall|a: int, b: int| 0 <= a < b < (i + 1) as int implies #[trigger] cards[a] != #[trigger] cards[b] by {
                        if b == i as int && cards[a] == cards[i as int] {
                            assert(a <= last_seen[cards[a] as int]);
                            assert(prev >= 0);
                        }
                    }
                } else {
                    assert forall|a: int, b: int| 0 <= a < b < (i + 1) as int && #[trigger] cards[a] == #[trigger] cards[b] implies min_pickup as int <= b - a + 1 by {
                        if b == i as int {
                            assert(a <= last_seen[cards[a] as int]);
                            assert(a <= prev as int);
                        }
                    }
                }
            }
            last_seen.set(v, i as i32);
            i += 1;
        }

        proof {
            if min_pickup != -1 {
                assert(0 <= best_i < best_j < n as int && cards[best_i] == cards[best_j] && min_pickup as int == best_j - best_i + 1);
            }
        }
        min_pickup
    }
}

}
