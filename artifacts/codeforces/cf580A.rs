use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn is_nd_contiguous(seq: Seq<i64>, l: int, r: int) -> bool {
    &&& 0 <= l <= r < seq.len()
    &&& forall|k: int| l <= k < r ==> #[trigger] seq[k] <= seq[k + 1]
}

impl Solution {
    pub fn longest_non_decreasing_run(a: Vec<i64>) -> (result: usize)
        requires
            1 <= a.len() <= 100_000,
            forall|i: int| 0 <= i < a.len() ==> 1 <= #[trigger] a[i] <= 1_000_000_000,
        ensures
            1 <= result as int <= a.len() as int,
            exists|l: int, r: int|
                0 <= l <= r < a.len() as int && is_nd_contiguous(a@, l, r) && r - l + 1 == result as int,
            forall|l: int, r: int|
                0 <= l <= r < a.len() as int && is_nd_contiguous(a@, l, r)
                    ==> r - l + 1 <= result as int,
    {
        let n = a.len();
        let mut best = 1usize;
        let mut cur = 1usize;
        let mut i = 1usize;
        let ghost mut best_l: int = 0;
        let ghost mut best_r: int = 0;
        let ghost mut cur_l: int = 0;
        while i < n
            invariant
                1 <= n <= 100_000,
                n == a.len(),
                1 <= i <= n,
                1 <= cur <= i,
                1 <= best <= i,
                cur_l == i as int - cur as int,
                is_nd_contiguous(a@, cur_l, i as int - 1),
                cur_l > 0 ==> a@[cur_l - 1] > a@[cur_l],
                is_nd_contiguous(a@, best_l, best_r),
                best_r < i as int,
                best_r - best_l + 1 == best as int,
                forall|l: int, r: int|
                    0 <= l <= r < i as int && is_nd_contiguous(a@, l, r)
                        ==> r - l + 1 <= best as int,
            decreases n - i,
        {
            if a[i] >= a[i - 1] {
                cur = cur + 1;
            } else {
                cur = 1;
                proof {
                    cur_l = i as int;
                }
            }
            if cur > best {
                best = cur;
                proof {
                    best_l = cur_l;
                    best_r = i as int;
                }
            }
            proof {
                assert forall|l: int, r: int|
                    0 <= l <= r <= i as int && is_nd_contiguous(a@, l, r)
                    implies r - l + 1 <= best as int by {
                    if r == i as int {
                        if l < cur_l {
                            assert(l <= cur_l - 1 && cur_l - 1 < r);
                            assert(a@[cur_l - 1] <= a@[cur_l]);
                        }
                    }
                }
            }
            i = i + 1;
        }
        proof {
            assert(0 <= best_l <= best_r < a.len() as int && is_nd_contiguous(a@, best_l, best_r) && best_r - best_l + 1 == best as int);
        }
        best
    }
}

}
