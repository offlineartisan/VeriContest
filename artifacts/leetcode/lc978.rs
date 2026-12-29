use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn alt_at(arr: Seq<i32>, i: int) -> bool {
        2 <= i < arr.len()
        && ((arr[i - 2] < arr[i - 1] && arr[i - 1] > arr[i])
            || (arr[i - 2] > arr[i - 1] && arr[i - 1] < arr[i]))
    }

    pub open spec fn is_turbulent(arr: Seq<i32>, start: int, end: int) -> bool {
        0 <= start <= end < arr.len()
        && (forall |k: int| start < k <= end ==> #[trigger] arr[k - 1] != arr[k])
        && (forall |k: int| start + 2 <= k <= end ==> #[trigger] Self::alt_at(arr, k))
    }

    pub open spec fn turbulent_len(arr: Seq<i32>, start: int, len: int) -> bool {
        1 <= len
        && start + len <= arr.len()
        && Self::is_turbulent(arr, start, start + len - 1)
    }

    pub open spec fn run_at(arr: Seq<i32>, i: int) -> nat
        decreases i
    {
        if i <= 0 {
            1
        } else if i == 1 {
            if arr[0] != arr[1] { 2 } else { 1 }
        } else if Self::alt_at(arr, i) {
            Self::run_at(arr, i - 1) + 1
        } else if arr[i - 1] != arr[i] {
            2
        } else {
            1
        }
    }

    pub open spec fn max_run(arr: Seq<i32>, i: int) -> nat
        decreases i
    {
        if i <= 0 {
            1
        } else {
            let prev = Self::max_run(arr, i - 1);
            let cur = Self::run_at(arr, i);
            if cur > prev { cur } else { prev }
        }
    }

    pub fn max_turbulence_size(arr: Vec<i32>) -> (result: i32)
        requires
            1 <= arr.len() <= 40_000,
            forall |i: int| 0 <= i < arr.len() ==> 0 <= #[trigger] arr[i] <= 1_000_000_000,
        ensures
            1 <= result,
            result as int <= arr.len(),
            exists |start: int|
                0 <= start && start + result <= arr.len()
                && #[trigger] Self::turbulent_len(arr@, start, result as int),
            forall |start: int, len: int|
                0 <= start && 1 <= len && start + len <= arr.len() as int && len > result as int
                ==> !#[trigger] Self::turbulent_len(arr@, start, len),
    {
        let n = arr.len();
        let mut best: usize = 1;
        let mut cur: usize = 1;
        let mut i: usize = 1;

        proof {
            assert(Self::turbulent_len(arr@, 0, 1));
        }

        while i < n
            invariant
                n == arr.len(),
                1 <= n <= 40_000,
                1 <= i <= n,
                1 <= cur <= i,
                1 <= best <= i,
                cur <= best,
                Self::turbulent_len(arr@, (i - cur) as int, cur as int),
                forall |start: int| 0 <= start < (i - cur) as int ==> !#[trigger] Self::is_turbulent(arr@, start, (i - 1) as int),
                exists |start: int|
                    0 <= start && start + best <= i
                    && #[trigger] Self::turbulent_len(arr@, start, best as int),
                forall |start: int, len: int|
                    0 <= start && 1 <= len && start + len <= i as int && len > best as int
                    ==> !#[trigger] Self::turbulent_len(arr@, start, len),
            decreases n - i,
        {
            let ghost old_cur = cur;
            let ghost old_best = best;
            if i >= 2
                && ((arr[i - 2] < arr[i - 1] && arr[i - 1] > arr[i])
                    || (arr[i - 2] > arr[i - 1] && arr[i - 1] < arr[i]))
            {
                cur = cur + 1;
            } else if arr[i - 1] != arr[i] {
                cur = 2;
            } else {
                cur = 1;
            }

            if cur > best {
                best = cur;
            }

            proof {
                let end = i as int;
                let new_start = (i + 1 - cur) as int;
                assert(Self::turbulent_len(arr@, new_start, cur as int)) by {
                    if i >= 2 && Self::alt_at(arr@, end) {
                        assert(cur == old_cur + 1);
                        assert(Self::is_turbulent(arr@, (i - old_cur) as int, end - 1));
                        assert(arr[end - 1] != arr[end]);
                    } else if arr[end - 1] != arr[end] {
                        assert(cur == 2);
                    } else {
                        assert(cur == 1);
                    }
                }
                assert forall |start: int| 0 <= start < new_start implies !#[trigger] Self::is_turbulent(arr@, start, end) by {
                    if Self::is_turbulent(arr@, start, end) {
                        if i >= 2 && Self::alt_at(arr@, end) {
                            assert(Self::is_turbulent(arr@, start, end - 1));
                        } else if arr[end - 1] != arr[end] {
                            assert(start + 2 <= end);
                            assert(Self::alt_at(arr@, end));
                        } else {
                            assert(start < end);
                            assert(arr[end - 1] != arr[end]);
                        }
                    }
                }
                if cur > old_best {
                    assert(Self::turbulent_len(arr@, new_start, best as int));
                }
                assert forall |start: int, len: int|
                    0 <= start && 1 <= len && start + len <= (i + 1) as int && len > best as int
                    implies !#[trigger] Self::turbulent_len(arr@, start, len) by {
                    if start + len <= i as int {
                        assert(!Self::turbulent_len(arr@, start, len));
                    } else {
                        assert(start + len == (i + 1) as int);
                        assert(start < new_start);
                        assert(!Self::is_turbulent(arr@, start, end));
                    }
                }
            }

            i = i + 1;
        }

        best as i32
    }
}

}
