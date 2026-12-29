use vstd::prelude::*;

fn main() {}

verus! {

pub open spec fn all_opponents_present(row: Seq<u8>) -> bool {
    forall|j: int| 0 <= j && j < row.len() ==> #[trigger] row[j] == 49u8
}

pub open spec fn arya_beats(row: Seq<u8>) -> bool {
    !all_opponents_present(row)
}

pub open spec fn win_interval(days: Seq<Vec<u8>>, l: int, r: int) -> bool {
    forall|t: int| l <= t && t <= r ==> #[trigger] arya_beats(days[t]@)
}

pub open spec fn win_streak_ending_at(days: Seq<Vec<u8>>, i: int) -> int
    decreases i + 1,
{
    if i < 0 || i >= days.len() {
        0
    } else if !arya_beats(days[i]@) {
        0
    } else if i == 0 {
        1
    } else if arya_beats(days[i - 1]@) {
        win_streak_ending_at(days, i - 1) + 1
    } else {
        1
    }
}

pub open spec fn max_win_streak_upto(days: Seq<Vec<u8>>, hi: int) -> int
    decreases hi + 1,
{
    if hi < 0 {
        0
    } else {
        let e = win_streak_ending_at(days, hi);
        let prev = max_win_streak_upto(days, hi - 1);
        if e > prev {
            e
        } else {
            prev
        }
    }
}

pub struct Solution;

impl Solution {
    fn is_win_row(row: &Vec<u8>) -> bool
        requires
            row.len() <= 100,
            forall|j: int| 0 <= j && j < row.len() ==> row[j] == 48u8 || row[j] == 49u8,
        returns
            arya_beats(row@),
    {
        let n = row.len();
        let mut j = 0usize;
        let mut found = false;
        while j < n
            invariant
                n == row.len(),
                0 <= j <= n,
                n <= 100,
                forall|k: int| 0 <= k < n ==> row[k] == 48u8 || row[k] == 49u8,
                found <==> exists|k: int| 0 <= k < j && #[trigger] row[k] == 48u8,
            decreases n - j,
        {
            if row[j] == 48u8 {
                found = true;
            }
            j = j + 1;
        }
        proof {
            if found {
                let k = choose|k: int| 0 <= k < n && #[trigger] row[k] == 48u8;
                assert(row@[k] != 49u8);
            } else {
                assert forall|k: int| 0 <= k && k < row@.len() implies #[trigger] row@[k] == 49u8 by {
                    assert(row[k] != 48u8);
                }
            }
        }
        found
    }

    pub fn max_consecutive_winning_days(n: usize, d: usize, days: &Vec<Vec<u8>>) -> (result: usize)
        requires
            1 <= n && n <= 100,
            1 <= d && d <= 100,
            days.len() == d,
            forall|i: int|
                0 <= i && i < d ==> #[trigger] days@[i].len() == n,
            forall|i: int, j: int|
                0 <= i && i < d && 0 <= j && j < n
                    ==> (#[trigger] days@[i]@[j] == 48u8 || #[trigger] days@[i]@[j] == 49u8),
        ensures
            result as int <= d as int,
            result as int == max_win_streak_upto(days@, d as int - 1),
            (result as int == 0) || (exists|l: int, r: int|
                0 <= l && l <= r && r < d as int && win_interval(days@, l, r) && r - l + 1 == result as int),
            forall|l: int, r: int|
                0 <= l && l <= r && r < d as int && win_interval(days@, l, r) ==> r - l + 1 <= result as int,
    {
        let _ = n;
        let mut best = 0usize;
        let mut cur = 0usize;
        let mut i = 0usize;
        while i < d
            invariant
                1 <= n && n <= 100,
                1 <= d && d <= 100,
                days.len() == d,
                0 <= i <= d,
                forall|r: int| 0 <= r && r < d ==> (#[trigger] days@[r]).len() == n,
                forall|r: int, c: int|
                    0 <= r && r < d && 0 <= c && c < n
                        ==> (#[trigger] days@[r]@[c] == 48u8 || #[trigger] days@[r]@[c] == 49u8),
                0 <= cur <= best <= i,
                cur as int == win_streak_ending_at(days@, i as int - 1),
                best as int == max_win_streak_upto(days@, i as int - 1),
                cur == 0 || win_interval(days@, i as int - cur as int, i as int - 1),
                cur == i || !arya_beats(days@[i as int - cur as int - 1]@),
                (best as int == 0) || (exists|l: int, r: int|
                    0 <= l && l <= r && r < i as int && win_interval(days@, l, r) && r - l + 1 == best as int),
                forall|l: int, r: int|
                    0 <= l && l <= r && r < i as int && win_interval(days@, l, r) ==> r - l + 1 <= best as int,
            decreases d - i,
        {
            proof {
                assert(days@[i as int].len() == n);
                assert forall|c: int| 0 <= c && c < days@[i as int].len()
                implies days@[i as int][c] == 48u8 || days@[i as int][c] == 49u8 by {
                    assert(days@[i as int]@[c] == 48u8 || days@[i as int]@[c] == 49u8);
                }
            }
            if Solution::is_win_row(&days[i]) {
                cur = cur + 1;
            } else {
                cur = 0;
            }
            if cur > best {
                best = cur;
            }
            proof {
                if cur > 0 {
                    assert(win_interval(days@, (i + 1) as int - cur as int, i as int));
                    if best == cur {
                        let l = (i + 1) as int - cur as int;
                        let r = i as int;
                        assert(0 <= l && l <= r && r < (i + 1) as int && win_interval(days@, l, r) && r - l + 1 == best as int);
                    }
                }
                assert forall|l: int, r: int|
                    0 <= l && l <= r && r < (i + 1) as int && win_interval(days@, l, r)
                implies r - l + 1 <= best as int by {
                    if r == i as int {
                        if !arya_beats(days@[i as int]@) {
                            assert(arya_beats(days@[i as int]@));
                            assert(false);
                        }
                        if l < (i + 1) as int - cur as int {
                            let bad = (i + 1) as int - cur as int - 1;
                            assert(l <= bad && bad <= r);
                            assert(arya_beats(days@[bad]@));
                            assert(false);
                        }
                    }
                }
            }
            i = i + 1;
        }
        best
    }
}

}
