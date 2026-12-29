use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn remaining_val(a: Seq<i64>, i: int) -> int
        recommends
            0 <= i < a.len(),
        decreases i,
    {
        if i <= 0 {
            a[0] as int
        } else {
            let prev = Self::remaining_val(a, i - 1);
            if prev <= a[i] as int {
                a[i] as int - prev
            } else {
                0int
            }
        }
    }

    pub open spec fn is_sortable(a: Seq<i64>) -> bool {
        forall |i: int| 0 <= i < a.len() as int - 1 ==> Self::remaining_val(a, i) <= #[trigger] a[i + 1] as int
    }

    pub fn can_sort(a: Vec<i64>) -> (result: bool)
        requires
            2 <= a.len() <= 200_000,
            forall |k: int| 0 <= k < a.len() ==> 1 <= #[trigger] a[k] <= 1_000_000_000,
        ensures
            result == Self::is_sortable(a@),
    {
        let n = a.len();
        let mut cur: i64 = a[0];
        let mut i: usize = 0;
        while i < n - 1
            invariant
                0 <= i <= n - 1,
                n == a.len(),
                2 <= n <= 200_000,
                forall |k: int| 0 <= k < a.len() ==> 1 <= #[trigger] a[k] <= 1_000_000_000,
                0 <= cur <= 1_000_000_000,
                cur as int == Self::remaining_val(a@, i as int),
                forall |k: int| 0 <= k < i as int ==> Self::remaining_val(a@, k) <= #[trigger] a@[k + 1] as int,
            decreases n - 1 - i,
        {
            let next = a[i + 1];
            if cur > next {
                proof {
                    assert(Self::remaining_val(a@, i as int) > a@[i as int + 1] as int);
                }
                return false;
            }
            let new_cur = next - cur;
            proof {
                assert(Self::remaining_val(a@, i as int + 1) == new_cur as int);
            }
            cur = new_cur;
            i = i + 1;
        }
        true
    }
}

}
