use vstd::prelude::*;

fn main() {}

verus! {

pub open spec fn pair_cost(ai: i64, aj: i64, k: i64, x: i64) -> int {
    if ai + aj == x { 0 }
    else if x >= ({let lo = if ai < aj { ai } else { aj }; lo} + 1) &&
            x <= ({let hi = if ai > aj { ai } else { aj }; hi} + k) { 1 }
    else { 2 }
}

pub open spec fn total_cost_rec(a: Seq<i64>, n: usize, k: i64, x: i64, end: int) -> int
    decreases end
{
    if end <= 0 { 0 }
    else {
        total_cost_rec(a, n, k, x, end - 1)
          + pair_cost(a[end - 1], a[n as int - end], k, x)
    }
}

pub open spec fn total_cost(a: Seq<i64>, n: usize, k: i64, x: i64) -> int {
    total_cost_rec(a, n, k, x, (n / 2) as int)
}

pub open spec fn b2i(b: bool) -> int {
    if b { 1 } else { 0 }
}

pub open spec fn pair_lo(ai: i64, aj: i64) -> i64 {
    if ai < aj { ai } else { aj }
}

pub open spec fn pair_hi(ai: i64, aj: i64) -> i64 {
    if ai > aj { ai } else { aj }
}

pub open spec fn exact_count_rec(a: Seq<i64>, n: usize, x: i64, end: int) -> int
    decreases end
{
    if end <= 0 { 0 }
    else {
        exact_count_rec(a, n, x, end - 1)
            + b2i(a[end - 1] + a[n as int - end] == x)
    }
}

pub open spec fn diff_delta_rec(a: Seq<i64>, n: usize, k: i64, pos: i64, end: int) -> int
    decreases end
{
    if end <= 0 { 0 }
    else {
        diff_delta_rec(a, n, k, pos, end - 1)
            + b2i(pair_lo(a[end - 1], a[n as int - end]) + 1 == pos)
            - b2i(pair_hi(a[end - 1], a[n as int - end]) + k + 1 == pos)
    }
}

spec fn cover_count_rec(a: Seq<i64>, n: usize, k: i64, x: i64, end: int) -> int
    decreases end
{
    if end <= 0 { 0 }
    else {
        let ai = a[end - 1];
        let aj = a[n as int - end];
        cover_count_rec(a, n, k, x, end - 1)
            + b2i(pair_lo(ai, aj) + 1 <= x && x <= pair_hi(ai, aj) + k)
    }
}

proof fn lemma_cover_count_base(a: Seq<i64>, n: usize, k: i64, end: int)
    requires
        2 <= n <= 200000,
        n % 2 == 0,
        1 <= k <= 200000,
        a.len() == n,
        0 <= end <= (n / 2) as int,
        forall|i: int| 0 <= i < n ==> 1 <= #[trigger] a[i] <= k,
    ensures
        cover_count_rec(a, n, k, 1, end) == 0,
    decreases end,
{
    if end > 0 {
        lemma_cover_count_base(a, n, k, end - 1);
    }
}

proof fn lemma_cover_count_step(a: Seq<i64>, n: usize, k: i64, x: i64, end: int)
    requires
        2 <= n <= 200000,
        n % 2 == 0,
        1 <= k <= 200000,
        a.len() == n,
        0 <= end <= (n / 2) as int,
        2 <= x <= 2 * k,
        forall|i: int| 0 <= i < n ==> 1 <= #[trigger] a[i] <= k,
    ensures
        cover_count_rec(a, n, k, x, end) == cover_count_rec(a, n, k, (x - 1) as i64, end) + diff_delta_rec(a, n, k, x, end),
        0 <= cover_count_rec(a, n, k, x, end) <= end,
    decreases end,
{
    if end > 0 {
        lemma_cover_count_step(a, n, k, x, end - 1);
    }
}

proof fn lemma_total_cost_formula(a: Seq<i64>, n: usize, k: i64, x: i64, end: int)
    requires
        2 <= n <= 200000,
        n % 2 == 0,
        1 <= k <= 200000,
        a.len() == n,
        0 <= end <= (n / 2) as int,
        2 <= x <= 2 * k,
        forall|i: int| 0 <= i < n ==> 1 <= #[trigger] a[i] <= k,
    ensures
        total_cost_rec(a, n, k, x, end) == 2 * end - cover_count_rec(a, n, k, x, end) - exact_count_rec(a, n, x, end),
        0 <= exact_count_rec(a, n, x, end) <= end,
        0 <= total_cost_rec(a, n, k, x, end) <= 2 * end,
    decreases end,
{
    if end > 0 {
        lemma_total_cost_formula(a, n, k, x, end - 1);
    }
}

proof fn lemma_total_cost_witness_lt_n(a: Seq<i64>, n: usize, k: i64, end: int)
    requires
        2 <= n <= 200000,
        n % 2 == 0,
        1 <= k <= 200000,
        a.len() == n,
        1 <= end <= (n / 2) as int,
        forall|i: int| 0 <= i < n ==> 1 <= #[trigger] a[i] <= k,
    ensures
        total_cost_rec(a, n, k, (a[0] + a[n as int - 1]) as i64, end) <= 2 * end - 2,
    decreases end,
{
    let x0 = (a[0] + a[n as int - 1]) as i64;
    if end == 1 {
        assert(pair_cost(a[0], a[n as int - 1], k, x0) == 0);
        assert(total_cost_rec(a, n, k, x0, 0) == 0);
    } else {
        lemma_total_cost_witness_lt_n(a, n, k, end - 1);
    }
}

pub struct Solution;

impl Solution {
    fn build_tables(n: usize, k: i64, a: &Vec<i64>) -> (res: (Vec<i64>, Vec<i64>))
        requires
            2 <= n && n <= 200000,
            n % 2 == 0,
            1 <= k && k <= 200000,
            a.len() == n,
            forall|i: int| 0 <= i && i < n ==> 1 <= a@[i] && a@[i] <= k,
        ensures
            res.0.len() == (2 * k + 2) as usize,
            res.1.len() == (2 * k + 2) as usize,
            forall|pos: int| 0 <= pos && pos < (2 * k + 2) ==>
                res.0@[pos] as int == diff_delta_rec(a@, n, k, pos as i64, (n / 2) as int),
            forall|pos: int| 0 <= pos && pos < (2 * k + 2) ==>
                res.1@[pos] as int == exact_count_rec(a@, n, pos as i64, (n / 2) as int),
    {
        let half = n / 2;
        let size = (2 * k + 2) as usize;
        let mut diff: Vec<i64> = Vec::new();
        let mut exact: Vec<i64> = Vec::new();
        let mut idx: usize = 0;
        while idx < size
            invariant
                size == (2 * k + 2) as usize,
                1 <= k <= 200000,
                0 <= idx <= size,
                diff@.len() == idx,
                exact@.len() == idx,
                forall|pos: int| 0 <= pos < idx ==> diff@[pos] == 0 && exact@[pos] == 0,
            decreases size - idx,
        {
            diff.push(0);
            exact.push(0);
            idx = idx + 1;
        }
        let mut i: usize = 0;
        while i < half
            invariant
                2 <= n <= 200000,
                n % 2 == 0,
                half == n / 2,
                1 <= k <= 200000,
                size == (2 * k + 2) as usize,
                a.len() == n,
                forall|j: int| 0 <= j < n ==> 1 <= #[trigger] a@[j] <= k,
                0 <= i <= half,
                diff@.len() == size,
                exact@.len() == size,
                forall|pos: int| 0 <= pos < size ==> -(i as int) <= #[trigger] diff@[pos] <= i as int,
                forall|pos: int| 0 <= pos < size ==> 0 <= #[trigger] exact@[pos] <= i as int,
                forall|pos: int| 0 <= pos < size ==> #[trigger] diff@[pos] as int == diff_delta_rec(a@, n, k, pos as i64, i as int),
                forall|pos: int| 0 <= pos < size ==> #[trigger] exact@[pos] as int == exact_count_rec(a@, n, pos as i64, i as int),
            decreases half - i,
        {
            let ai = a[i];
            let aj = a[n - 1 - i];
            let lo = if ai < aj { ai } else { aj };
            let hi = if ai > aj { ai } else { aj };
            let left = (lo + 1) as usize;
            let right_plus_one = (hi + k + 1) as usize;
            let sum = (ai + aj) as usize;
            diff.set(left, diff[left] + 1);
            diff.set(right_plus_one, diff[right_plus_one] - 1);
            exact.set(sum, exact[sum] + 1);
            i = i + 1;
        }
        (diff, exact)
    }

    pub fn constant_palindrome_sum(n: usize, k: i64, a: Vec<i64>) -> (ans: i64)
        requires
            2 <= n && n <= 200000,
            n % 2 == 0,
            1 <= k && k <= 200000,
            a.len() == n,
            forall|i: int| 0 <= i && i < n ==> 1 <= a@[i] && a@[i] <= k,
        ensures
            0 <= ans && ans <= n as i64,
            forall|x: i64| 2 <= x && x <= 2 * k ==>
                ans as int <= total_cost(a@, n, k, x),
            exists|x: i64| 2 <= x && x <= 2 * k && ans as int == total_cost(a@, n, k, x),
    {
        let tables = Solution::build_tables(n, k, &a);
        let diff = tables.0;
        let exact = tables.1;
        let mut ans = n as i64;
        let mut cover: i64 = 0;
        let mut x: usize = 2;
        let limit = (2 * k) as usize;
        let ghost mut best_x: i64 = 2;
        let ghost mut has_best: bool = false;
        proof {
            lemma_cover_count_base(a@, n, k, (n / 2) as int);
        }
        while x <= limit
            invariant
                2 <= n <= 200000,
                n % 2 == 0,
                1 <= k <= 200000,
                a.len() == n,
                forall|j: int| 0 <= j < n ==> 1 <= #[trigger] a@[j] <= k,
                limit == (2 * k) as usize,
                diff@.len() == (2 * k + 2) as usize,
                exact@.len() == (2 * k + 2) as usize,
                forall|pos: int| 0 <= pos < (2 * k + 2) ==>
                    #[trigger] diff@[pos] as int == diff_delta_rec(a@, n, k, pos as i64, (n / 2) as int),
                forall|pos: int| 0 <= pos < (2 * k + 2) ==>
                    #[trigger] exact@[pos] as int == exact_count_rec(a@, n, pos as i64, (n / 2) as int),
                2 <= x <= limit + 1,
                0 <= cover <= (n / 2) as i64,
                cover as int == cover_count_rec(a@, n, k, (x as int - 1) as i64, (n / 2) as int),
                0 <= ans <= n as i64,
                !has_best ==> ans == n as i64,
                has_best ==> (2 <= best_x < x as i64 && ans as int == total_cost(a@, n, k, best_x)),
                forall|y: i64| 2 <= y < x as i64 ==> ans as int <= total_cost(a@, n, k, y),
            decreases limit + 1 - x,
        {
            proof {
                lemma_cover_count_step(a@, n, k, x as i64, (n / 2) as int);
                lemma_total_cost_formula(a@, n, k, x as i64, (n / 2) as int);
            }
            cover = cover + diff[x];
            let cost = n as i64 - cover - exact[x];
            if cost < ans {
                ans = cost;
                proof {
                    best_x = x as i64;
                    has_best = true;
                }
            }
            x = x + 1;
        }
        proof {
            let x0 = (a@[0] + a@[n as int - 1]) as i64;
            lemma_total_cost_witness_lt_n(a@, n, k, (n / 2) as int);
            assert(2 <= x0 <= 2 * k);
            assert(ans as int <= total_cost(a@, n, k, x0));
            assert(has_best);
            assert(2 <= best_x <= 2 * k && ans as int == total_cost(a@, n, k, best_x));
        }
        ans
    }
}

}
