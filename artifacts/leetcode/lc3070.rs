use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn col_sum(grid: Seq<Vec<i32>>, rows: int, c: int) -> int
        decreases rows,
    {
        if rows <= 0 {
            0
        } else {
            Self::col_sum(grid, rows - 1, c) + grid[rows - 1][c] as int
        }
    }

    pub open spec fn rect_sum(grid: Seq<Vec<i32>>, rows: int, cols: int) -> int
        decreases cols,
    {
        if rows <= 0 || cols <= 0 {
            0
        } else {
            Self::rect_sum(grid, rows, cols - 1) + Self::col_sum(grid, rows, cols - 1)
        }
    }

    pub open spec fn row_count(grid: Seq<Vec<i32>>, k: int, r: int, cols: int) -> int
        decreases cols,
    {
        if cols <= 0 {
            0
        } else {
            Self::row_count(grid, k, r, cols - 1)
                + if Self::rect_sum(grid, r + 1, cols) <= k { 1int } else { 0int }
        }
    }

    pub open spec fn total_count(grid: Seq<Vec<i32>>, k: int, rows: int) -> int
        decreases rows,
    {
        if rows <= 0 {
            0
        } else {
            Self::total_count(grid, k, rows - 1)
                + Self::row_count(grid, k, rows - 1, grid[0].len() as int)
        }
    }

    pub open spec fn count_submatrices_spec(grid: Seq<Vec<i32>>, k: int) -> int {
        Self::total_count(grid, k, grid.len() as int)
    }

    pub fn count_submatrices(grid: Vec<Vec<i32>>, k: i32) -> (result: i32)
        requires
            1 <= grid.len() <= 1000,
            forall |r: int| 0 <= r < grid.len() ==> #[trigger] grid[r].len() == grid[0].len(),
            1 <= grid[0].len() <= 1000,
            forall |r: int, c: int| 0 <= r < grid.len() && 0 <= c < grid[r].len() ==> 0 <= #[trigger] grid[r][c] <= 1000,
            1 <= k <= 1_000_000_000,
        ensures
            result as int == Self::count_submatrices_spec(grid@, k as int),
    {
        let m = grid.len();
        let n = grid[0].len();
        let mut cols: Vec<i64> = Vec::new();
        let mut t: usize = 0;
        while t < n
            invariant
                0 <= t <= n,
                cols.len() == t,
                forall |c: int| 0 <= c < t ==> #[trigger] cols[c] == 0,
            decreases n - t,
        {
            cols.push(0);
            t = t + 1;
        }

        let mut ans: i64 = 0;
        let mut i: usize = 0;
        let k64 = k as i64;
        while i < m
            invariant
                m == grid.len(),
                n == grid[0].len(),
                1 <= m <= 1000,
                1 <= n <= 1000,
                k64 == k as i64,
                1 <= k <= 1_000_000_000,
                forall |r: int| 0 <= r < m ==> (#[trigger] grid@[r]).len() == n,
                forall |r: int, c: int| 0 <= r < m && 0 <= c < n ==> 0 <= #[trigger] grid@[r][c] <= 1000,
                0 <= i <= m,
                cols.len() == n,
                forall |c: int| 0 <= c < n ==> #[trigger] cols[c] as int == Self::col_sum(grid@, i as int, c),
                forall |c: int| 0 <= c < n ==> 0 <= #[trigger] cols[c] <= 1000 * (i as int),
                ans as int == Self::total_count(grid@, k as int, i as int),
                0 <= ans <= (i as int) * (n as int),
            decreases m - i,
        {
            let mut row_prefix: i64 = 0;
            let mut j: usize = 0;
            while j < n
                invariant
                    m == grid.len(),
                    n == grid[0].len(),
                    1 <= m <= 1000,
                    1 <= n <= 1000,
                    k64 == k as i64,
                    1 <= k <= 1_000_000_000,
                    forall |r: int| 0 <= r < m ==> (#[trigger] grid@[r]).len() == n,
                    forall |r: int, c: int| 0 <= r < m && 0 <= c < n ==> 0 <= #[trigger] grid@[r][c] <= 1000,
                    0 <= i < m,
                    0 <= j <= n,
                    cols.len() == n,
                    forall |c: int| 0 <= c < j ==> #[trigger] cols[c] as int == Self::col_sum(grid@, (i + 1) as int, c),
                    forall |c: int| j <= c < n ==> #[trigger] cols[c] as int == Self::col_sum(grid@, i as int, c),
                    forall |c: int| 0 <= c < j ==> 0 <= #[trigger] cols[c] <= 1000 * ((i + 1) as int),
                    forall |c: int| j <= c < n ==> 0 <= #[trigger] cols[c] <= 1000 * (i as int),
                    row_prefix as int == Self::rect_sum(grid@, (i + 1) as int, j as int),
                    0 <= row_prefix <= 1000 * ((i + 1) as int) * (j as int),
                    ans as int == Self::total_count(grid@, k as int, i as int) + Self::row_count(grid@, k as int, i as int, j as int),
                    0 <= ans <= (i as int) * (n as int) + (j as int),
                decreases n - j,
            {
                let old_col = cols[j];
                let new_col = old_col + grid[i][j] as i64;
                cols.set(j, new_col);
                proof {
                    assert(1000 * ((i + 1) as int) * (j as int) + 1000 * ((i + 1) as int)
                        == 1000 * ((i + 1) as int) * ((j + 1) as int)) by (nonlinear_arith);
                    assert(1000 * ((i + 1) as int) * ((j + 1) as int) <= 1_000_000_000) by (nonlinear_arith)
                        requires
                            0 <= i < m,
                            0 <= j < n,
                            m <= 1000,
                            n <= 1000,
                    ;
                    assert((i as int) * (n as int) + (j as int) <= 1_000_000) by (nonlinear_arith)
                        requires
                            0 <= i < m,
                            0 <= j < n,
                            m <= 1000,
                            n <= 1000,
                    ;
                }
                row_prefix = row_prefix + new_col;
                if row_prefix <= k64 {
                    ans = ans + 1;
                }
                j = j + 1;
            }
            proof {
                assert((i as int) * (n as int) + (n as int) == ((i + 1) as int) * (n as int)) by (nonlinear_arith);
            }
            i = i + 1;
        }

        proof {
            assert((m as int) * (n as int) <= 1_000_000) by (nonlinear_arith)
                requires
                    1 <= m <= 1000,
                    1 <= n <= 1000,
            ;
        }
        ans as i32
    }
}

}
