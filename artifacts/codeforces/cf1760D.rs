use vstd::prelude::*;

fn main() {}

verus! {

pub open spec fn is_valley_at(a: Seq<i64>, n: usize, l: int, r: int) -> bool {
    0 <= l && l <= r && r < n &&
    (forall|i: int| l <= i && i <= r ==> a[i] == a[l]) &&
    (l == 0 || a[l - 1] > a[l]) &&
    (r == n - 1 || a[r] < a[r + 1])
}

pub open spec fn has_unique_valley(a: Seq<i64>, n: usize) -> bool {
    exists|l: int, r: int| #![auto]
        is_valley_at(a, n, l, r) &&
        forall|l2: int, r2: int| is_valley_at(a, n, l2, r2) ==> l2 == l && r2 == r
}

pub struct Solution;

impl Solution {
    pub fn is_valley(n: usize, a: Vec<i64>) -> (count: i64)
        requires
            1 <= n && n <= 200000,
            a.len() == n,
            forall|i: int| 0 <= i && i < n ==> 1 <= a@[i] && a@[i] <= 1000000000,
        ensures
            count >= 0,
            count == 1 <==> has_unique_valley(a@, n),
    {
        let mut count: i64 = 0;
        let mut i: usize = 0;
        let ghost mut l1: int = 0;
        let ghost mut r1: int = 0;
        let ghost mut l2: int = 0;
        let ghost mut r2: int = 0;
        while i < n
            invariant
                1 <= n && n <= 200000,
                a.len() == n,
                0 <= i <= n,
                0 <= count <= i as i64,
                i == 0 || i == n || a@[i - 1] != a@[i as int],
                count == 0 ==> forall|l: int, r: int| is_valley_at(a@, n, l, r) ==> l >= i as int,
                count == 1 ==> is_valley_at(a@, n, l1, r1) && r1 < i as int
                    && forall|l: int, r: int| is_valley_at(a@, n, l, r) && l < i as int ==> l == l1 && r == r1,
                count >= 2 ==> is_valley_at(a@, n, l1, r1) && is_valley_at(a@, n, l2, r2)
                    && (l1 != l2 || r1 != r2),
            decreases n - i,
        {
            let block_start = i;
            while i < n && a[i] == a[block_start]
                invariant
                    block_start <= i <= n,
                    block_start < n,
                    a.len() == n,
                    forall|k: int| block_start as int <= k < i as int ==> a@[k] == a@[block_start as int],
                decreases n - i,
            {
                i += 1;
            }
            let block_end = i - 1;
            let left_ok = block_start == 0 || a[block_start - 1] > a[block_start];
            let right_ok = block_end == n - 1 || a[block_end] < a[block_end + 1];
            proof {
                assert(block_start <= block_end && block_end < n);
                assert(is_valley_at(a@, n, block_start as int, block_end as int) <==> (left_ok && right_ok)) by {
                    assert(a@[block_end as int] == a@[block_start as int]);
                };
                assert forall|l: int, r: int|
                    is_valley_at(a@, n, l, r) && block_start as int <= l < i as int
                    implies l == block_start as int && r == block_end as int
                by {
                    if l > block_start as int {
                        assert(a@[l - 1] == a@[block_start as int]);
                        assert(a@[l] == a@[block_start as int]);
                        assert(false);
                    }
                    if r < block_end as int {
                        assert(a@[r] == a@[block_start as int]);
                        assert(a@[r + 1] == a@[block_start as int]);
                        assert(false);
                    }
                    if r > block_end as int {
                        assert(i < n);
                        assert(l <= i as int <= r);
                        assert(a@[i as int] == a@[l]);
                        assert(a@[i as int] != a@[block_start as int]);
                        assert(false);
                    }
                };
            }
            if left_ok && right_ok {
                proof {
                    if count == 0 {
                        l1 = block_start as int;
                        r1 = block_end as int;
                    } else if count == 1 {
                        l2 = block_start as int;
                        r2 = block_end as int;
                        assert(l1 <= r1 && r1 < block_start as int);
                        assert(l1 != l2);
                    }
                }
                count += 1;
            }
        }
        proof {
            if count == 1 {
                assert(is_valley_at(a@, n, l1, r1));
                assert(forall|l: int, r: int| is_valley_at(a@, n, l, r) ==> l == l1 && r == r1);
                assert(has_unique_valley(a@, n));
            } else if count == 0 {
                assert(!has_unique_valley(a@, n)) by {
                    if has_unique_valley(a@, n) {
                        let (l, r) = choose|l: int, r: int|
                            is_valley_at(a@, n, l, r) &&
                            forall|l2: int, r2: int| is_valley_at(a@, n, l2, r2) ==> l2 == l && r2 == r;
                        assert(l < n as int);
                        assert(l >= n as int);
                    }
                };
            } else {
                assert(!has_unique_valley(a@, n)) by {
                    if has_unique_valley(a@, n) {
                        let (l, r) = choose|l: int, r: int|
                            is_valley_at(a@, n, l, r) &&
                            forall|l2: int, r2: int| is_valley_at(a@, n, l2, r2) ==> l2 == l && r2 == r;
                        assert(l1 == l && r1 == r);
                        assert(l2 == l && r2 == r);
                        assert(false);
                    }
                };
            }
        }
        count
    }
}

}
