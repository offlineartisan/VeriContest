use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn segment_contains(left: Seq<i32>, right: Seq<i32>, i: int, j: int) -> bool
    recommends
        left.len() == right.len(),
        0 <= i < left.len(),
        0 <= j < left.len(),
{
    left[i] <= left[j] && right[j] <= right[i]
}

pub open spec fn covers_all_segments(left: Seq<i32>, right: Seq<i32>, i: int) -> bool
    recommends
        left.len() == right.len(),
        0 <= i < left.len(),
{
    forall|j: int| 0 <= j < left.len() ==> #[trigger] segment_contains(left, right, i, j)
}

impl Solution {
    pub fn find_covering_segment(left: Vec<i32>, right: Vec<i32>) -> (ans: i32)
        requires
            left.len() == right.len(),
            1 <= left.len() <= 100_000,
            forall|i: int| 0 <= i < left.len() ==> 1 <= #[trigger] left[i] <= right[i] <= 1_000_000_000,
            forall|i: int, j: int|
                0 <= i < j < left.len() ==> left[i] != left[j] || right[i] != right[j],
        ensures
            0 <= ans <= left.len(),
            ans != 0 ==> covers_all_segments(left@, right@, ans as int - 1),
            ans == 0 ==> forall|i: int| 0 <= i < left.len() ==> !covers_all_segments(left@, right@, i),
    {
        let mut candidate = 0usize;
        let mut i = 1usize;
        while i < left.len()
            invariant
                left.len() == right.len(),
                1 <= left.len() <= 100_000,
                1 <= i <= left.len(),
                0 <= candidate < i,
                forall|k: int| 0 <= k < i ==> left[candidate as int] <= left[k],
                forall|k: int| 0 <= k < i && left[k] == left[candidate as int] ==> right[k] <= right[candidate as int],
            decreases left.len() - i,
        {
            if left[i] < left[candidate] || (left[i] == left[candidate] && right[candidate] < right[i]) {
                candidate = i;
            }
            i += 1;
        }

        let mut j = 0usize;
        while j < left.len()
            invariant
                left.len() == right.len(),
                1 <= left.len() <= 100_000,
                0 <= candidate < left.len(),
                0 <= j <= left.len(),
                forall|k: int| 0 <= k < left.len() ==> left[candidate as int] <= left[k],
                forall|k: int| 0 <= k < left.len() && left[k] == left[candidate as int] ==> right[k] <= right[candidate as int],
                forall|k: int| 0 <= k < j ==> #[trigger] segment_contains(left@, right@, candidate as int, k),
            decreases left.len() - j,
        {
            if left[candidate] > left[j] || right[j] > right[candidate] {
                proof {
                    assert forall|idx: int| 0 <= idx < left.len() implies !covers_all_segments(left@, right@, idx) by {
                        if covers_all_segments(left@, right@, idx) {
                            assert(segment_contains(left@, right@, idx, candidate as int));
                            assert(segment_contains(left@, right@, idx, j as int));
                        }
                    }
                }
                return 0;
            }
            j += 1;
        }

        candidate as i32 + 1
    }
}

}
