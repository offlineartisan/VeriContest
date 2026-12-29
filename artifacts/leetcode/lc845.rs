use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn is_mountain_subarray(s: Seq<i32>, l: int, r: int, peak: int) -> bool {
        0 <= l && l < peak && peak < r && r < s.len()
        && (forall |a: int, b: int| l <= a < b <= peak ==> s[a] < s[b])
        && (forall |a: int, b: int| peak <= a < b <= r ==> s[a] > s[b])
    }

    pub fn longest_mountain(arr: Vec<i32>) -> (result: i32)
        requires
            1 <= arr.len() <= 10_000,
            forall |k: int| 0 <= k < arr.len() ==> 0 <= #[trigger] arr[k] <= 10_000,
        ensures
            result >= 0,
            result > 0 ==> (exists |l: int, r: int, peak: int|
                #[trigger] Self::is_mountain_subarray(arr@, l, r, peak)
                && r - l + 1 == result as int),
            result == 0 ==> (forall |l: int, r: int, peak: int|
                !Self::is_mountain_subarray(arr@, l, r, peak)),
            forall |l: int, r: int, peak: int|
                #[trigger] Self::is_mountain_subarray(arr@, l, r, peak)
                ==> r - l + 1 <= result as int,
    {
        let n = arr.len();
        if n < 3 {
            return 0;
        }

        let mut best: i32 = 0;
        let mut up: usize = 0;
        let mut down: usize = 0;
        let mut i: usize = 1;
        let ghost mut best_l: int = 0;
        let ghost mut best_r: int = 0;
        let ghost mut best_peak: int = 0;

        while i < n
            invariant
                n == arr.len(),
                3 <= n <= 10_000,
                1 <= i <= n,
                up + down <= i - 1,
                down > 0 ==> up > 0,
                0 <= best <= i as int,
                best > 0 ==> (Self::is_mountain_subarray(arr@, best_l, best_r, best_peak) && best_r - best_l + 1 == best as int),
                forall |l: int, r: int, peak: int|
                    r < i as int && #[trigger] Self::is_mountain_subarray(arr@, l, r, peak)
                    ==> r - l + 1 <= best as int,
                forall |a: int, b: int|
                    (i - 1 - down - up) as int <= a < b <= (i - 1 - down) as int ==> arr[a] < arr[b],
                forall |a: int, b: int|
                    (i - 1 - down) as int <= a < b <= (i - 1) as int ==> arr[a] > arr[b],
                (i - 1 - down - up) > 0 ==> arr[(i - 1 - down - up - 1) as int] >= arr[(i - 1 - down - up) as int],
                up == 0 ==> (i - 1 == 0 || arr[(i - 2) as int] >= arr[(i - 1) as int]),
                down == 0 ==> (forall |l: int, p: int| !#[trigger] Self::is_mountain_subarray(arr@, l, (i - 1) as int, p)),
            decreases n - i,
        {
            if arr[i] > arr[i - 1] {
                if down > 0 {
                    up = 0;
                    down = 0;
                }
                up = up + 1;
            } else if arr[i] < arr[i - 1] {
                if up > 0 {
                    down = down + 1;
                }
            } else {
                up = 0;
                down = 0;
            }

            if up > 0 && down > 0 {
                let len = (up + down + 1) as i32;
                if len > best {
                    best = len;
                    proof {
                        best_l = (i - down - up) as int;
                        best_peak = (i - down) as int;
                        best_r = i as int;
                    }
                }
            }

            proof {
                let cur = i as int;
                let peak = (i - down) as int;
                let start = (i - down - up) as int;
                if down == 0 {
                    assert forall |l: int, p: int| !#[trigger] Self::is_mountain_subarray(arr@, l, cur, p) by {
                        if Self::is_mountain_subarray(arr@, l, cur, p) {
                            if arr[i as int] >= arr[(i - 1) as int] {
                                assert(arr[cur - 1] > arr[cur]);
                            } else {
                                // up == 0 and arr[i] < arr[i - 1]
                                if p == cur - 1 {
                                    assert(arr[cur - 2] < arr[cur - 1]);
                                } else {
                                    assert(Self::is_mountain_subarray(arr@, l, cur - 1, p));
                                }
                            }
                        }
                    }
                }
                assert forall |l: int, r: int, p: int|
                    r < (i + 1) as int && #[trigger] Self::is_mountain_subarray(arr@, l, r, p)
                    implies r - l + 1 <= best as int by {
                    if r == cur {
                        if down > 0 {
                            if p > peak {
                                assert(arr[p - 1] < arr[p]);
                                assert(arr[p - 1] > arr[p]);
                            }
                            if p < peak {
                                assert(arr[peak - 1] < arr[peak]);
                                assert(arr[peak - 1] > arr[peak]);
                            }
                            assert(p == peak);
                            if l < start {
                                assert(arr[start - 1] < arr[start]);
                            }
                            assert(l >= start);
                            assert(r - l + 1 <= (up + down + 1) as int);
                        }
                    }
                }
            }

            i = i + 1;
        }

        proof {
            if best == 0 {
                assert forall |l: int, r: int, peak: int|
                    !Self::is_mountain_subarray(arr@, l, r, peak) by {
                    if Self::is_mountain_subarray(arr@, l, r, peak) {
                        assert(r - l + 1 <= best as int);
                    }
                }
            }
        }
        best
    }
}

}
