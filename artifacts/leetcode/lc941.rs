use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn is_mountain(s: Seq<i32>, peak: int) -> bool {
        s.len() >= 3
        && 0 < peak < s.len() - 1
        && (forall |a: int, b: int| 0 <= a < b <= peak ==> s[a] < s[b])
        && (forall |a: int, b: int| peak <= a < b < s.len() ==> s[a] > s[b])
    }

    pub fn valid_mountain_array(arr: Vec<i32>) -> (result: bool)
        requires
            1 <= arr.len() <= 10_000,
            forall |k: int| 0 <= k < arr.len() ==> 0 <= #[trigger] arr[k] <= 10_000,
        ensures
            result == (exists |peak: int| Self::is_mountain(arr@, peak)),
    {
        let n = arr.len();
        if n < 3 {
            return false;
        }

        let mut i: usize = 0;

        while i + 1 < n && arr[i] < arr[i + 1]
            invariant
                n == arr.len(),
                3 <= n <= 10_000,
                0 <= i < n,
                forall |a: int, b: int| 0 <= a < b <= i ==> arr@[a] < arr@[b],
            decreases n - i,
        {
            i = i + 1;
        }

        if i == 0 {
            proof {
                assert forall |p: int| !Self::is_mountain(arr@, p) by {
                    if Self::is_mountain(arr@, p) {
                        assert(arr@[0] < arr@[1]);
                    }
                }
            }
            return false;
        }

        if i == n - 1 {
            proof {
                assert forall |p: int| !Self::is_mountain(arr@, p) by {
                    if Self::is_mountain(arr@, p) {
                        assert(arr@[p] < arr@[p + 1]);
                        assert(arr@[p] > arr@[p + 1]);
                    }
                }
            }
            return false;
        }

        let peak = i;

        while i + 1 < n && arr[i] > arr[i + 1]
            invariant
                n == arr.len(),
                3 <= n <= 10_000,
                0 < peak < n - 1,
                peak <= i < n,
                forall |a: int, b: int| 0 <= a < b <= peak ==> arr@[a] < arr@[b],
                arr@[peak as int] >= arr@[peak as int + 1],
                forall |a: int, b: int| peak <= a < b <= i ==> arr@[a] > arr@[b],
            decreases n - i,
        {
            i = i + 1;
        }

        if i == n - 1 {
            assert(Self::is_mountain(arr@, peak as int));
            return true;
        } else {
            proof {
                assert(arr@[i as int] <= arr@[i as int + 1]);
                assert forall |p: int| !Self::is_mountain(arr@, p) by {
                    if Self::is_mountain(arr@, p) {
                        if p <= peak {
                            assert(arr@[i as int] > arr@[i as int + 1]);
                        } else {
                            assert(arr@[peak as int] < arr@[peak as int + 1]);
                        }
                    }
                }
            }
            return false;
        }
    }
}

}
