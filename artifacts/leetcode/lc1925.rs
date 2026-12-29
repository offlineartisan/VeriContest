use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn is_square_triple(a: int, b: int, c: int) -> bool {
    a * a + b * b == c * c
}

pub open spec fn count_for_c(n: int, a: int, b: int, c: int) -> int
    decreases n - c + 1,
{
    if c > n {
        0
    } else {
        (if is_square_triple(a, b, c) { 1int } else { 0int }) + count_for_c(n, a, b, c + 1)
    }
}

pub open spec fn count_for_b(n: int, a: int, b: int) -> int
    decreases n - b + 1,
{
    if b > n {
        0
    } else {
        count_for_c(n, a, b, 1) + count_for_b(n, a, b + 1)
    }
}

pub open spec fn count_for_a(n: int, a: int) -> int
    decreases n - a + 1,
{
    if a > n {
        0
    } else {
        count_for_b(n, a, 1) + count_for_a(n, a + 1)
    }
}

proof fn lemma_sq_lt(x: int, y: int)
    requires
        1 <= x < y,
    ensures
        x * x < y * y,
{
    assert(x * x < y * y) by (nonlinear_arith)
        requires 1 <= x < y;
}

proof fn lemma_sq_le(x: int, y: int)
    requires
        1 <= x <= y,
    ensures
        1 <= x * x <= y * y,
{
    assert(1 <= x * x <= y * y) by (nonlinear_arith)
        requires 1 <= x <= y;
}

proof fn lemma_count_for_c_zero(n: int, a: int, b: int, c: int)
    requires
        1 <= n,
        1 <= c <= n + 1,
        forall|t: int| c <= t <= n ==> !is_square_triple(a, b, t),
    ensures
        count_for_c(n, a, b, c) == 0,
    decreases n - c + 1,
{
    if c <= n {
        lemma_count_for_c_zero(n, a, b, c + 1);
    }
}

proof fn lemma_count_for_c_one(n: int, a: int, b: int, c: int, target: int)
    requires
        1 <= n,
        1 <= c <= target <= n,
        is_square_triple(a, b, target),
    ensures
        count_for_c(n, a, b, c) == 1,
    decreases n - c + 1,
{
    if c == target {
        assert forall|t: int| c + 1 <= t <= n implies !is_square_triple(a, b, t) by {
            lemma_sq_lt(c, t);
        }
        lemma_count_for_c_zero(n, a, b, c + 1);
    } else {
        lemma_sq_lt(c, target);
        lemma_count_for_c_one(n, a, b, c + 1, target);
    }
}

impl Solution {
    pub fn count_triples(n: i32) -> (result: i32)
        requires
            1 <= n <= 250,
        ensures
            result == count_for_a(n as int, 1),
    {
        proof {
            lemma_sq_le(n as int, 250);
        }
        let max_sq: i32 = n * n;
        let mut is_sq: Vec<bool> = Vec::new();
        let mut idx: i32 = 0;
        while idx <= max_sq
            invariant
                1 <= n <= 250,
                max_sq == n * n,
                1 <= max_sq <= 62500,
                0 <= idx <= max_sq + 1,
                is_sq.len() == idx,
                forall|k: int| 0 <= k < idx ==> !is_sq[k],
            decreases max_sq - idx + 1,
        {
            is_sq.push(false);
            idx = idx + 1;
        }
        let mut c: i32 = 1;
        let ghost mut root: Map<int, int> = Map::empty();
        while c <= n
            invariant
                1 <= n <= 250,
                max_sq == n * n,
                1 <= c <= n + 1,
                is_sq.len() == max_sq + 1,
                forall|t: int| 1 <= t < c ==> #[trigger] is_sq[t * t],
                forall|k: int| 0 <= k <= max_sq && #[trigger] is_sq[k] ==>
                    root.dom().contains(k) && 1 <= root[k] < c && root[k] * root[k] == k,
            decreases n - c + 1,
        {
            proof {
                lemma_sq_le(c as int, n as int);
            }
            is_sq.set((c * c) as usize, true);
            proof {
                root = root.insert((c * c) as int, c as int);
                assert forall|t: int| 1 <= t < c + 1 implies #[trigger] is_sq[t * t] by {
                    if t < c {
                        lemma_sq_lt(t, c as int);
                        lemma_sq_le(t, n as int);
                    }
                }
            }
            c = c + 1;
        }
        let mut count: i32 = 0;
        let mut a: i32 = 1;
        while a <= n
            invariant
                1 <= n <= 250,
                max_sq == n * n,
                is_sq.len() == max_sq + 1,
                forall|t: int| 1 <= t <= n ==> #[trigger] is_sq[t * t],
                forall|k: int| 0 <= k <= max_sq && #[trigger] is_sq[k] ==>
                    root.dom().contains(k) && 1 <= root[k] <= n && root[k] * root[k] == k,
                1 <= a <= n + 1,
                0 <= count <= (a - 1) * n,
                count as int + count_for_a(n as int, a as int) == count_for_a(n as int, 1),
            decreases n - a + 1,
        {
            let mut b: i32 = 1;
            while b <= n
                invariant
                    1 <= n <= 250,
                    max_sq == n * n,
                    is_sq.len() == max_sq + 1,
                    forall|t: int| 1 <= t <= n ==> #[trigger] is_sq[t * t],
                    forall|k: int| 0 <= k <= max_sq && #[trigger] is_sq[k] ==>
                        root.dom().contains(k) && 1 <= root[k] <= n && root[k] * root[k] == k,
                    1 <= a <= n,
                    1 <= b <= n + 1,
                    0 <= count <= (a - 1) * n + (b - 1),
                    count as int + count_for_b(n as int, a as int, b as int) + count_for_a(n as int, (a + 1) as int) == count_for_a(n as int, 1),
                decreases n - b + 1,
            {
                proof {
                    lemma_sq_le(a as int, 250);
                    lemma_sq_le(b as int, 250);
                }
                let s: i32 = a * a + b * b;
                proof {
                    if s <= max_sq && is_sq[s as int] {
                        let target = root[s as int];
                        assert(is_square_triple(a as int, b as int, target));
                        lemma_count_for_c_one(n as int, a as int, b as int, 1, target);
                    } else {
                        assert forall|t: int| 1 <= t <= n implies !is_square_triple(a as int, b as int, t) by {
                            if is_square_triple(a as int, b as int, t) {
                                lemma_sq_le(t, n as int);
                                assert(is_sq[t * t]);
                            }
                        }
                        lemma_count_for_c_zero(n as int, a as int, b as int, 1);
                    }
                    assert((a - 1) * n + (b - 1) <= 62500) by (nonlinear_arith)
                        requires 1 <= a <= n <= 250, 1 <= b <= n;
                }
                if s <= max_sq && is_sq[s as usize] {
                    count = count + 1;
                }
                b = b + 1;
            }
            proof {
                assert((a - 1) * n + n == a * n) by (nonlinear_arith);
            }
            a = a + 1;
        }
        count
    }
}

}
