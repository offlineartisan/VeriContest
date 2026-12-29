use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn row_sum_in(mat: Seq<Vec<i32>>, r: int, c1: int, c2: int) -> int
        decreases c2 - c1
    {
        if c1 >= c2 {
            0
        } else {
            mat[r][c1] as int + Self::row_sum_in(mat, r, c1 + 1, c2)
        }
    }

    pub open spec fn rect_sum(mat: Seq<Vec<i32>>, r1: int, r2: int, c1: int, c2: int) -> int
        decreases r2 - r1
    {
        if r1 >= r2 {
            0
        } else {
            Self::row_sum_in(mat, r1, c1, c2) + Self::rect_sum(mat, r1 + 1, r2, c1, c2)
        }
    }

    pub open spec fn spec_max(a: int, b: int) -> int {
        if a > b { a } else { b }
    }

    pub open spec fn spec_min(a: int, b: int) -> int {
        if a < b { a } else { b }
    }

    pub open spec fn block_sum(mat: Seq<Vec<i32>>, i: int, j: int, k: int, m: int, n: int) -> int {
        Self::rect_sum(
            mat,
            Self::spec_max(0, i - k),
            Self::spec_min(m, i + k + 1),
            Self::spec_max(0, j - k),
            Self::spec_min(n, j + k + 1),
        )
    }

    proof fn lemma_row_sum_split(mat: Seq<Vec<i32>>, r: int, c1: int, cm: int, c2: int)
        requires
            c1 <= cm <= c2,
        ensures
            Self::row_sum_in(mat, r, c1, c2) == Self::row_sum_in(mat, r, c1, cm) + Self::row_sum_in(mat, r, cm, c2),
        decreases cm - c1,
    {
        if c1 < cm {
            Self::lemma_row_sum_split(mat, r, c1 + 1, cm, c2);
        }
    }

    proof fn lemma_rect_sum_split_row(mat: Seq<Vec<i32>>, r1: int, rm: int, r2: int, c1: int, c2: int)
        requires
            r1 <= rm <= r2,
        ensures
            Self::rect_sum(mat, r1, r2, c1, c2) == Self::rect_sum(mat, r1, rm, c1, c2) + Self::rect_sum(mat, rm, r2, c1, c2),
        decreases rm - r1,
    {
        if r1 < rm {
            Self::lemma_rect_sum_split_row(mat, r1 + 1, rm, r2, c1, c2);
        }
    }

    proof fn lemma_rect_sum_split_col(mat: Seq<Vec<i32>>, r1: int, r2: int, c1: int, cm: int, c2: int)
        requires
            r1 <= r2,
            c1 <= cm <= c2,
        ensures
            Self::rect_sum(mat, r1, r2, c1, c2) == Self::rect_sum(mat, r1, r2, c1, cm) + Self::rect_sum(mat, r1, r2, cm, c2),
        decreases r2 - r1,
    {
        if r1 < r2 {
            Self::lemma_row_sum_split(mat, r1, c1, cm, c2);
            Self::lemma_rect_sum_split_col(mat, r1 + 1, r2, c1, cm, c2);
        }
    }

    proof fn lemma_rect_sum_empty_col(mat: Seq<Vec<i32>>, r1: int, r2: int, c: int)
        requires
            r1 <= r2,
        ensures
            Self::rect_sum(mat, r1, r2, c, c) == 0,
        decreases r2 - r1,
    {
        if r1 < r2 {
            Self::lemma_rect_sum_empty_col(mat, r1 + 1, r2, c);
        }
    }

    proof fn lemma_row_sum_bounds(mat: Seq<Vec<i32>>, r: int, c1: int, c2: int)
        requires
            0 <= r < mat.len(),
            0 <= c1 <= c2 <= mat[r].len(),
            forall |j: int| 0 <= j < mat[r].len() ==> 1 <= #[trigger] mat[r][j] <= 100,
        ensures
            0 <= Self::row_sum_in(mat, r, c1, c2) <= (c2 - c1) * 100,
        decreases c2 - c1,
    {
        if c1 < c2 {
            Self::lemma_row_sum_bounds(mat, r, c1 + 1, c2);
        }
    }

    proof fn lemma_rect_sum_bounds(mat: Seq<Vec<i32>>, r1: int, r2: int, c1: int, c2: int)
        requires
            0 <= r1 <= r2 <= mat.len(),
            forall |i: int| 0 <= i < mat.len() ==> #[trigger] mat[i].len() == mat[0].len(),
            0 <= c1 <= c2 <= mat[0].len(),
            forall |i: int, j: int| 0 <= i < mat.len() && 0 <= j < mat[0].len() ==> 1 <= #[trigger] mat[i][j] <= 100,
        ensures
            0 <= Self::rect_sum(mat, r1, r2, c1, c2) <= (r2 - r1) * (c2 - c1) * 100,
        decreases r2 - r1,
    {
        if r1 < r2 {
            assert(mat[r1].len() == mat[0].len());
            Self::lemma_row_sum_bounds(mat, r1, c1, c2);
            Self::lemma_rect_sum_bounds(mat, r1 + 1, r2, c1, c2);
            assert((c2 - c1) * 100 + (r2 - r1 - 1) * (c2 - c1) * 100 == (r2 - r1) * (c2 - c1) * 100) by (nonlinear_arith);
        }
    }

    pub fn matrix_block_sum(mat: Vec<Vec<i32>>, k: i32) -> (answer: Vec<Vec<i32>>)
        requires
            1 <= mat.len() <= 100,
            1 <= mat[0].len() <= 100,
            forall |i: int| 0 <= i < mat.len() ==> #[trigger] mat[i].len() == mat[0].len(),
            forall |i: int, j: int| 0 <= i < mat.len() && 0 <= j < mat[0].len() ==>
                1 <= #[trigger] mat[i][j] <= 100,
            1 <= k <= 100,
        ensures
            answer.len() == mat.len(),
            forall |i: int| 0 <= i < answer.len() ==> #[trigger] answer[i].len() == mat[0].len(),
            forall |i: int, j: int| 0 <= i < answer.len() && 0 <= j < mat[0].len() ==>
                (#[trigger] answer[i][j]) as int == Self::block_sum(
                    mat@, i, j, k as int, mat.len() as int, mat[0].len() as int,
                ),
    {
        let m = mat.len();
        let n = mat[0].len();
        let ku = k as usize;

        let mut prefix: Vec<Vec<i32>> = Vec::new();
        let mut i: usize = 0;
        while i < m
            invariant
                0 <= i <= m,
                m == mat.len(),
                n == mat[0].len(),
                1 <= m <= 100,
                1 <= n <= 100,
                forall |r: int| 0 <= r < m ==> #[trigger] mat[r].len() == n,
                forall |r: int, c: int| 0 <= r < m && 0 <= c < n ==> 1 <= #[trigger] mat[r][c] <= 100,
                prefix.len() == i,
                forall |r: int| 0 <= r < i as int ==> #[trigger] prefix[r].len() == n,
                forall |r: int, c: int| 0 <= r < i as int && 0 <= c < n as int ==>
                    (#[trigger] prefix[r][c]) as int == Self::rect_sum(mat@, 0, r + 1, 0, c + 1)
                    && 0 <= prefix[r][c] <= 1_000_000,
            decreases m - i,
        {
            proof {
                assert(mat[i as int].len() == n);
                if i > 0 {
                    assert(prefix[i as int - 1].len() == n);
                }
            }
            let mut row: Vec<i32> = Vec::new();
            let mut j: usize = 0;
            while j < n
                invariant
                    0 <= i < m,
                    0 <= j <= n,
                    m == mat.len(),
                    n == mat[0].len(),
                    1 <= m <= 100,
                    1 <= n <= 100,
                    mat[i as int].len() == n,
                    i > 0 ==> prefix[i as int - 1].len() == n,
                    forall |r: int| 0 <= r < m ==> #[trigger] mat[r].len() == n,
                    forall |r: int, c: int| 0 <= r < m && 0 <= c < n ==> 1 <= #[trigger] mat[r][c] <= 100,
                    prefix.len() == i,
                    forall |r: int| 0 <= r < i as int ==> #[trigger] prefix[r].len() == n,
                    forall |r: int, c: int| 0 <= r < i as int && 0 <= c < n as int ==>
                        (#[trigger] prefix[r][c]) as int == Self::rect_sum(mat@, 0, r + 1, 0, c + 1)
                        && 0 <= prefix[r][c] <= 1_000_000,
                    row.len() == j,
                    forall |c: int| 0 <= c < j as int ==>
                        (#[trigger] row[c]) as int == Self::rect_sum(mat@, 0, i as int + 1, 0, c + 1)
                        && 0 <= row[c] <= 1_000_000,
                decreases n - j,
            {
                let above: i32 = if i > 0 { prefix[i - 1][j] } else { 0 };
                let left: i32 = if j > 0 { row[j - 1] } else { 0 };
                let diag: i32 = if i > 0 && j > 0 { prefix[i - 1][j - 1] } else { 0 };
                proof {
                    Self::lemma_rect_sum_split_row(mat@, 0, i as int, i as int + 1, 0, j as int + 1);
                    Self::lemma_row_sum_split(mat@, i as int, 0, j as int, j as int + 1);
                    Self::lemma_rect_sum_split_row(mat@, 0, i as int, i as int + 1, 0, j as int);
                    Self::lemma_rect_sum_empty_col(mat@, 0, i as int + 1, 0);
                    Self::lemma_rect_sum_empty_col(mat@, 0, i as int, 0);
                    assert(Self::rect_sum(mat@, i as int + 1, i as int + 1, 0, j as int + 1) == 0);
                    assert(Self::rect_sum(mat@, i as int, i as int + 1, 0, j as int + 1) == Self::row_sum_in(mat@, i as int, 0, j as int + 1));
                    assert(Self::rect_sum(mat@, i as int + 1, i as int + 1, 0, j as int) == 0);
                    assert(Self::rect_sum(mat@, i as int, i as int + 1, 0, j as int) == Self::row_sum_in(mat@, i as int, 0, j as int));
                    assert(Self::row_sum_in(mat@, i as int, j as int + 1, j as int + 1) == 0);
                    assert(Self::row_sum_in(mat@, i as int, j as int, j as int + 1) == mat[i as int][j as int] as int);
                    assert(above as int == Self::rect_sum(mat@, 0, i as int, 0, j as int + 1));
                    assert(left as int == Self::rect_sum(mat@, 0, i as int + 1, 0, j as int));
                    assert(diag as int == Self::rect_sum(mat@, 0, i as int, 0, j as int));
                    Self::lemma_rect_sum_bounds(mat@, 0, i as int + 1, 0, j as int + 1);
                    assert((i as int + 1) * (j as int + 1) * 100 <= 1_000_000) by (nonlinear_arith)
                        requires 0 <= i < 100, 0 <= j < 100;
                }
                let val: i32 = mat[i][j] + above + left - diag;
                row.push(val);
                j += 1;
            }
            prefix.push(row);
            i += 1;
        }

        let mut answer: Vec<Vec<i32>> = Vec::new();
        i = 0;
        while i < m
            invariant
                0 <= i <= m,
                m == mat.len(),
                n == mat[0].len(),
                1 <= m <= 100,
                1 <= n <= 100,
                1 <= k <= 100,
                ku == k as usize,
                prefix.len() == m,
                forall |r: int| 0 <= r < m ==> #[trigger] prefix[r].len() == n,
                forall |r: int, c: int| 0 <= r < m && 0 <= c < n ==>
                    (#[trigger] prefix[r][c]) as int == Self::rect_sum(mat@, 0, r + 1, 0, c + 1)
                    && 0 <= prefix[r][c] <= 1_000_000,
                answer.len() == i,
                forall |r: int| 0 <= r < i as int ==> #[trigger] answer[r].len() == n,
                forall |r: int, c: int| 0 <= r < i as int && 0 <= c < n as int ==>
                    (#[trigger] answer[r][c]) as int == Self::block_sum(mat@, r, c, k as int, m as int, n as int),
            decreases m - i,
        {
            let mut row: Vec<i32> = Vec::new();
            let mut j: usize = 0;
            while j < n
                invariant
                    0 <= i < m,
                    0 <= j <= n,
                    m == mat.len(),
                    n == mat[0].len(),
                    1 <= m <= 100,
                    1 <= n <= 100,
                    1 <= k <= 100,
                    ku == k as usize,
                    prefix.len() == m,
                    forall |r: int| 0 <= r < m ==> #[trigger] prefix[r].len() == n,
                    forall |r: int, c: int| 0 <= r < m && 0 <= c < n ==>
                        (#[trigger] prefix[r][c]) as int == Self::rect_sum(mat@, 0, r + 1, 0, c + 1)
                        && 0 <= prefix[r][c] <= 1_000_000,
                    answer.len() == i,
                    forall |r: int| 0 <= r < i as int ==> #[trigger] answer[r].len() == n,
                    forall |r: int, c: int| 0 <= r < i as int && 0 <= c < n as int ==>
                        (#[trigger] answer[r][c]) as int == Self::block_sum(mat@, r, c, k as int, m as int, n as int),
                    row.len() == j,
                    forall |c: int| 0 <= c < j as int ==>
                        (#[trigger] row[c]) as int == Self::block_sum(mat@, i as int, c, k as int, m as int, n as int),
                decreases n - j,
            {
                let r1: usize = if i >= ku { i - ku } else { 0 };
                let r2: usize = if i + ku < m { i + ku } else { m - 1 };
                let c1: usize = if j >= ku { j - ku } else { 0 };
                let c2: usize = if j + ku < n { j + ku } else { n - 1 };

                proof {
                    assert(prefix[r2 as int].len() == n);
                    if r1 > 0 {
                        assert(prefix[r1 as int - 1].len() == n);
                    }
                }
                let top_right: i32 = if r1 > 0 { prefix[r1 - 1][c2] } else { 0 };
                let bottom_left: i32 = if c1 > 0 { prefix[r2][c1 - 1] } else { 0 };
                let top_left: i32 = if r1 > 0 && c1 > 0 { prefix[r1 - 1][c1 - 1] } else { 0 };
                proof {
                    assert(r1 as int == Self::spec_max(0, i as int - k as int));
                    assert(r2 as int + 1 == Self::spec_min(m as int, i as int + k as int + 1));
                    assert(c1 as int == Self::spec_max(0, j as int - k as int));
                    assert(c2 as int + 1 == Self::spec_min(n as int, j as int + k as int + 1));
                    Self::lemma_rect_sum_empty_col(mat@, 0, r2 as int + 1, 0);
                    Self::lemma_rect_sum_empty_col(mat@, 0, r1 as int, 0);
                    assert(Self::rect_sum(mat@, 0, 0, 0, c2 as int + 1) == 0);
                    assert(Self::rect_sum(mat@, 0, 0, 0, c1 as int) == 0);
                    assert(prefix[r2 as int][c2 as int] as int == Self::rect_sum(mat@, 0, r2 as int + 1, 0, c2 as int + 1));
                    assert(top_right as int == Self::rect_sum(mat@, 0, r1 as int, 0, c2 as int + 1));
                    assert(bottom_left as int == Self::rect_sum(mat@, 0, r2 as int + 1, 0, c1 as int));
                    assert(top_left as int == Self::rect_sum(mat@, 0, r1 as int, 0, c1 as int));
                    Self::lemma_rect_sum_split_row(mat@, 0, r1 as int, r2 as int + 1, 0, c2 as int + 1);
                    Self::lemma_rect_sum_split_row(mat@, 0, r1 as int, r2 as int + 1, 0, c1 as int);
                    Self::lemma_rect_sum_split_col(mat@, r1 as int, r2 as int + 1, 0, c1 as int, c2 as int + 1);
                }
                let val: i32 = prefix[r2][c2] - top_right - bottom_left + top_left;
                row.push(val);
                j += 1;
            }
            answer.push(row);
            i += 1;
        }

        answer
    }
}

}
