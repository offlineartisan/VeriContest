use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

proof fn lemma_row_ones_prefix_bound(grid: Seq<Vec<i32>>, row: int, upto: int)
    requires
        grid.len() > 0,
        0 <= row < grid.len(),
        0 <= upto <= grid[row].len(),
    ensures
        0 <= Solution::row_ones_prefix(grid, row, upto) <= upto,
    decreases upto,
{
    if upto > 0 {
        lemma_row_ones_prefix_bound(grid, row, upto - 1);
    }
}

proof fn lemma_row_ones_at_least_one(grid: Seq<Vec<i32>>, row: int, col: int, upto: int)
    requires
        grid.len() > 0,
        0 <= row < grid.len(),
        0 <= col < upto <= grid[row].len(),
        grid[row][col] == 1,
    ensures
        Solution::row_ones_prefix(grid, row, upto) >= 1,
    decreases upto,
{
    if col < upto - 1 {
        lemma_row_ones_at_least_one(grid, row, col, upto - 1);
    } else {
        lemma_row_ones_prefix_bound(grid, row, upto - 1);
    }
}

proof fn lemma_col_ones_prefix_bound(grid: Seq<Vec<i32>>, col: int, upto: int)
    requires
        grid.len() > 0,
        0 <= col < grid[0].len(),
        0 <= upto <= grid.len(),
        forall |r: int| 0 <= r < grid.len() ==> (#[trigger] grid[r]).len() == grid[0].len(),
    ensures
        0 <= Solution::col_ones_prefix(grid, col, upto) <= upto,
    decreases upto,
{
    if upto > 0 {
        lemma_col_ones_prefix_bound(grid, col, upto - 1);
    }
}

proof fn lemma_col_ones_at_least_one(grid: Seq<Vec<i32>>, row: int, col: int, upto: int)
    requires
        grid.len() > 0,
        0 <= col < grid[0].len(),
        0 <= row < upto <= grid.len(),
        forall |r: int| 0 <= r < grid.len() ==> (#[trigger] grid[r]).len() == grid[0].len(),
        grid[row][col] == 1,
    ensures
        Solution::col_ones_prefix(grid, col, upto) >= 1,
    decreases upto,
{
    if row < upto - 1 {
        lemma_col_ones_at_least_one(grid, row, col, upto - 1);
    } else {
        lemma_col_ones_prefix_bound(grid, col, upto - 1);
    }
}

impl Solution {
    pub open spec fn row_ones_prefix(grid: Seq<Vec<i32>>, row: int, upto: int) -> int
        recommends
            grid.len() > 0,
            0 <= row < grid.len(),
            0 <= upto <= grid[row].len(),
        decreases upto,
    {
        if upto <= 0 {
            0
        } else {
            Self::row_ones_prefix(grid, row, upto - 1)
                + if grid[row][upto - 1] == 1 { 1int } else { 0int }
        }
    }

    pub open spec fn row_ones(grid: Seq<Vec<i32>>, row: int) -> int
        recommends
            grid.len() > 0,
            0 <= row < grid.len(),
    {
        Self::row_ones_prefix(grid, row, grid[row].len() as int)
    }

    pub open spec fn col_ones_prefix(grid: Seq<Vec<i32>>, col: int, upto: int) -> int
        recommends
            grid.len() > 0,
            0 <= col < grid[0].len(),
            0 <= upto <= grid.len(),
            forall |r: int| 0 <= r < grid.len() ==> #[trigger] grid[r].len() == grid[0].len(),
        decreases upto,
    {
        if upto <= 0 {
            0
        } else {
            Self::col_ones_prefix(grid, col, upto - 1)
                + if grid[upto - 1][col] == 1 { 1int } else { 0int }
        }
    }

    pub open spec fn col_ones(grid: Seq<Vec<i32>>, col: int) -> int
        recommends
            grid.len() > 0,
            0 <= col < grid[0].len(),
            forall |r: int| 0 <= r < grid.len() ==> #[trigger] grid[r].len() == grid[0].len(),
    {
        Self::col_ones_prefix(grid, col, grid.len() as int)
    }

    pub open spec fn triangle_at(grid: Seq<Vec<i32>>, row: int, col: int) -> int
        recommends
            grid.len() > 0,
            grid[0].len() > 0,
            0 <= row < grid.len(),
            0 <= col < grid[0].len(),
            forall |r: int| 0 <= r < grid.len() ==> #[trigger] grid[r].len() == grid[0].len(),
    {
        if grid[row][col] == 1 {
            (Self::row_ones(grid, row) - 1) * (Self::col_ones(grid, col) - 1)
        } else {
            0
        }
    }

    pub open spec fn row_triangle_sum_prefix(grid: Seq<Vec<i32>>, row: int, upto: int) -> int
        recommends
            grid.len() > 0,
            grid[0].len() > 0,
            0 <= row < grid.len(),
            0 <= upto <= grid[0].len(),
            forall |r: int| 0 <= r < grid.len() ==> #[trigger] grid[r].len() == grid[0].len(),
        decreases upto,
    {
        if upto <= 0 {
            0
        } else {
            Self::row_triangle_sum_prefix(grid, row, upto - 1)
                + Self::triangle_at(grid, row, upto - 1)
        }
    }

    pub open spec fn total_triangle_sum_prefix(grid: Seq<Vec<i32>>, upto_rows: int) -> int
        recommends
            grid.len() > 0,
            grid[0].len() > 0,
            0 <= upto_rows <= grid.len(),
            forall |r: int| 0 <= r < grid.len() ==> #[trigger] grid[r].len() == grid[0].len(),
        decreases upto_rows,
    {
        if upto_rows <= 0 {
            0
        } else {
            Self::total_triangle_sum_prefix(grid, upto_rows - 1)
                + Self::row_triangle_sum_prefix(grid, upto_rows - 1, grid[0].len() as int)
        }
    }

    pub open spec fn right_triangles_spec(grid: Seq<Vec<i32>>) -> int
        recommends
            grid.len() > 0,
            grid[0].len() > 0,
            forall |r: int| 0 <= r < grid.len() ==> #[trigger] grid[r].len() == grid[0].len(),
    {
        Self::total_triangle_sum_prefix(grid, grid.len() as int)
    }

    pub fn number_of_right_triangles(grid: Vec<Vec<i32>>) -> (result: i64)
        requires
            1 <= grid.len() <= 1000,
            1 <= grid[0].len() <= 1000,
            forall |r: int| 0 <= r < grid.len() ==> #[trigger] grid[r].len() == grid[0].len(),
            forall |r: int, c: int| 0 <= r < grid.len() && 0 <= c < grid[r].len() ==> {
                let v = #[trigger] grid[r][c];
                v == 0 || v == 1
            },
        ensures
            result as int == Self::right_triangles_spec(grid@),
    {
        let m = grid.len();
        let n = grid[0].len();

        let mut row_counts: Vec<i64> = Vec::new();
        let mut i: usize = 0;
        while i < m
            invariant
                m == grid.len(),
                n == grid[0].len(),
                1 <= m <= 1000,
                1 <= n <= 1000,
                forall |r: int| 0 <= r < m ==> (#[trigger] grid@[r]).len() == n,
                0 <= i <= m,
                row_counts.len() == i,
                forall |r: int| 0 <= r < i ==> #[trigger] row_counts[r] as int == Self::row_ones(grid@, r),
                forall |r: int| 0 <= r < i ==> 0 <= #[trigger] row_counts[r] <= n,
            decreases m - i,
        {
            let mut row_sum: i64 = 0;
            let mut j: usize = 0;
            while j < n
                invariant
                    m == grid.len(),
                    n == grid[0].len(),
                    1 <= m <= 1000,
                    1 <= n <= 1000,
                    forall |r: int| 0 <= r < m ==> (#[trigger] grid@[r]).len() == n,
                    0 <= i < m,
                    0 <= j <= n,
                    row_sum as int == Self::row_ones_prefix(grid@, i as int, j as int),
                    0 <= row_sum <= j,
                decreases n - j,
            {
                if grid[i][j] == 1 {
                    row_sum = row_sum + 1;
                }
                j = j + 1;
            }
            row_counts.push(row_sum);
            i = i + 1;
        }

        let mut col_counts: Vec<i64> = Vec::new();
        let mut j: usize = 0;
        while j < n
            invariant
                m == grid.len(),
                n == grid[0].len(),
                1 <= m <= 1000,
                1 <= n <= 1000,
                forall |r: int| 0 <= r < m ==> (#[trigger] grid@[r]).len() == n,
                0 <= j <= n,
                col_counts.len() == j,
                forall |c: int| 0 <= c < j ==> #[trigger] col_counts[c] as int == Self::col_ones(grid@, c),
                forall |c: int| 0 <= c < j ==> 0 <= #[trigger] col_counts[c] <= m,
            decreases n - j,
        {
            let mut col_sum: i64 = 0;
            i = 0;
            while i < m
                invariant
                    m == grid.len(),
                    n == grid[0].len(),
                    1 <= m <= 1000,
                    1 <= n <= 1000,
                    forall |r: int| 0 <= r < m ==> (#[trigger] grid@[r]).len() == n,
                    0 <= j < n,
                    0 <= i <= m,
                    col_sum as int == Self::col_ones_prefix(grid@, j as int, i as int),
                    0 <= col_sum <= i,
                decreases m - i,
            {
                if grid[i][j] == 1 {
                    col_sum = col_sum + 1;
                }
                i = i + 1;
            }
            col_counts.push(col_sum);
            j = j + 1;
        }

        let mut ans: i64 = 0;
        i = 0;
        while i < m
            invariant
                m == grid.len(),
                n == grid[0].len(),
                1 <= m <= 1000,
                1 <= n <= 1000,
                forall |r: int| 0 <= r < m ==> (#[trigger] grid@[r]).len() == n,
                row_counts.len() == m,
                col_counts.len() == n,
                forall |r: int| 0 <= r < m ==> #[trigger] row_counts[r] as int == Self::row_ones(grid@, r),
                forall |r: int| 0 <= r < m ==> 0 <= #[trigger] row_counts[r] <= n,
                forall |c: int| 0 <= c < n ==> #[trigger] col_counts[c] as int == Self::col_ones(grid@, c),
                forall |c: int| 0 <= c < n ==> 0 <= #[trigger] col_counts[c] <= m,
                0 <= i <= m,
                ans as int == Self::total_triangle_sum_prefix(grid@, i as int),
                0 <= ans <= (i as int) * (n as int) * 1_000_000,
            decreases m - i,
        {
            j = 0;
            while j < n
                invariant
                    m == grid.len(),
                    n == grid[0].len(),
                    1 <= m <= 1000,
                    1 <= n <= 1000,
                    forall |r: int| 0 <= r < m ==> (#[trigger] grid@[r]).len() == n,
                    row_counts.len() == m,
                    col_counts.len() == n,
                    forall |r: int| 0 <= r < m ==> #[trigger] row_counts[r] as int == Self::row_ones(grid@, r),
                    forall |r: int| 0 <= r < m ==> 0 <= #[trigger] row_counts[r] <= n,
                    forall |c: int| 0 <= c < n ==> #[trigger] col_counts[c] as int == Self::col_ones(grid@, c),
                    forall |c: int| 0 <= c < n ==> 0 <= #[trigger] col_counts[c] <= m,
                    0 <= i < m,
                    0 <= j <= n,
                    ans as int == Self::total_triangle_sum_prefix(grid@, i as int)
                        + Self::row_triangle_sum_prefix(grid@, i as int, j as int),
                    0 <= ans <= ((i as int) * (n as int) + (j as int)) * 1_000_000,
                decreases n - j,
            {
                if grid[i][j] == 1 {
                    proof {
                        lemma_row_ones_at_least_one(grid@, i as int, j as int, n as int);
                        lemma_col_ones_at_least_one(grid@, i as int, j as int, m as int);
                        assert(0 <= (row_counts[i as int] - 1) * (col_counts[j as int] - 1) <= 1_000_000) by (nonlinear_arith)
                            requires
                                1 <= row_counts[i as int] <= n,
                                1 <= col_counts[j as int] <= m,
                                m <= 1000,
                                n <= 1000,
                        ;
                        assert(((i as int) * (n as int) + (j as int)) * 1_000_000 + 1_000_000
                            == ((i as int) * (n as int) + (j as int) + 1) * 1_000_000) by (nonlinear_arith);
                        assert(((i as int) * (n as int) + (j as int) + 1) * 1_000_000 <= 1_000_000_000_000) by (nonlinear_arith)
                            requires
                                0 <= i < m,
                                0 <= j < n,
                                m <= 1000,
                                n <= 1000,
                        ;
                    }
                    let add = (row_counts[i] - 1) * (col_counts[j] - 1);
                    ans = ans + add;
                }
                j = j + 1;
            }
            proof {
                assert(((i as int) * (n as int) + (n as int)) * 1_000_000
                    == ((i + 1) as int) * (n as int) * 1_000_000) by (nonlinear_arith);
            }
            i = i + 1;
        }

        ans
    }
}

}
