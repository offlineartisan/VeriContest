use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn spec_wait_minutes(now: int, alarm: int) -> int {
        if alarm >= now {
            alarm - now
        } else {
            alarm + 1440 - now
        }
    }

    pub fn wait_minutes(now: i32, alarm: i32) -> (res: i32)
        requires
            0 <= now < 1440,
            0 <= alarm < 1440,
        ensures
            res as int == Self::spec_wait_minutes(now as int, alarm as int),
            0 <= res < 1440,
    {
        if alarm >= now {
            alarm - now
        } else {
            alarm + 1440 - now
        }
    }

    pub fn min_wait_minutes(now: i32, alarms: Vec<i32>) -> (res: i32)
        requires
            0 <= now < 1440,
            1 <= alarms.len() <= 10,
            forall|j: int| 0 <= j < alarms.len() as int ==> 0 <= #[trigger] alarms[j] < 1440,
        ensures
            0 <= res < 1440,
            exists|j: int|
                0 <= j < alarms.len() as int
                    && res as int == Self::spec_wait_minutes(now as int, alarms[j] as int),
            forall|j: int|
                0 <= j < alarms.len() as int
                    ==> res as int <= #[trigger] Self::spec_wait_minutes(now as int, alarms[j] as int),
    {
        let n = alarms.len();
        let mut best = Self::wait_minutes(now, alarms[0]);
        let mut i: usize = 1;
        while i < n
            invariant
                1 <= i <= n,
                n == alarms.len(),
                0 <= now < 1440,
                1 <= n <= 10,
                forall|j: int| 0 <= j < n as int ==> 0 <= #[trigger] alarms[j] < 1440,
                0 <= best < 1440,
                exists|j: int|
                    0 <= j < i as int
                        && best as int == Self::spec_wait_minutes(now as int, alarms[j] as int),
                forall|j: int|
                    0 <= j < i as int
                        ==> best as int <= #[trigger] Self::spec_wait_minutes(now as int, alarms[j] as int),
            decreases n - i,
        {
            let d = Self::wait_minutes(now, alarms[i]);
            if d < best {
                best = d;
                proof {
                    assert(0 <= i as int && (i as int) < (i + 1) as int
                        && best as int == Self::spec_wait_minutes(now as int, alarms[i as int] as int));
                }
            }
            i = i + 1;
        }
        best
    }
}

}
