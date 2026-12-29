use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn max2(a: int, b: int) -> int {
        if a >= b { a } else { b }
    }

    
    
    pub open spec fn cherry_value(grid: Seq<Vec<i32>>, row: int, c1: int, c2: int) -> int {
        if c1 == c2 {
            grid[row][c1] as int
        } else {
            grid[row][c1] as int + grid[row][c2] as int
        }
    }

    
    
    
    
    
    
    
    
    pub open spec fn dp_val(grid: Seq<Vec<i32>>, row: int, c1: int, c2: int) -> int
        decreases grid.len() - row
    {
        let n = grid[0].len() as int;
        if row < 0 || row >= grid.len() || c1 < 0 || c1 >= n || c2 < 0 || c2 >= n {
            0
        } else if row >= grid.len() - 1 {
            Self::cherry_value(grid, row, c1, c2)
        } else {
            Self::cherry_value(grid, row, c1, c2) + Self::max2(
                Self::max2(
                    Self::max2(
                        Self::dp_val(grid, row + 1, c1 - 1, c2 - 1),
                        Self::dp_val(grid, row + 1, c1 - 1, c2)
                    ),
                    Self::max2(
                        Self::dp_val(grid, row + 1, c1 - 1, c2 + 1),
                        Self::dp_val(grid, row + 1, c1, c2 - 1)
                    )
                ),
                Self::max2(
                    Self::max2(
                        Self::dp_val(grid, row + 1, c1, c2),
                        Self::dp_val(grid, row + 1, c1, c2 + 1)
                    ),
                    Self::max2(
                        Self::dp_val(grid, row + 1, c1 + 1, c2 - 1),
                        Self::max2(
                            Self::dp_val(grid, row + 1, c1 + 1, c2),
                            Self::dp_val(grid, row + 1, c1 + 1, c2 + 1)
                        )
                    )
                )
            )
        }
    }

    fn max_i32(a: i32, b: i32) -> (res: i32)
        ensures
            res as int == Self::max2(a as int, b as int),
    {
        if a >= b { a } else { b }
    }

    pub fn cherry_pickup(grid: Vec<Vec<i32>>) -> (result: i32)
        requires
            2 <= grid.len() <= 70,
            2 <= grid[0].len() <= 70,
            forall |i: int| 0 <= i < grid.len() ==> #[trigger] grid[i].len() == grid[0].len(),
            forall |i: int, j: int|
                0 <= i < grid.len() && 0 <= j < grid[i].len() ==> 0 <= #[trigger] grid[i][j] <= 100,
        ensures
            result as int == Self::dp_val(grid@, 0, 0, grid[0].len() as int - 1),
    {
        let rows = grid.len();
        let cols = grid[0].len();
        let n = cols;
        let mut dp: Vec<Vec<i32>> = Vec::new();
        let mut c1: usize = 0;
        while c1 < n
            invariant
                rows == grid.len(),
                n == grid[0].len(),
                2 <= rows <= 70,
                2 <= n <= 70,
                forall |i: int| 0 <= i < rows ==> #[trigger] grid[i].len() == n,
                forall |i: int, j: int|
                    0 <= i < rows && 0 <= j < n ==> 0 <= #[trigger] grid[i][j] <= 100,
                0 <= c1 <= n,
                dp.len() == c1,
                forall |x: int| 0 <= x < c1 ==> #[trigger] dp[x].len() == n,
                forall |x: int, y: int| 0 <= x < c1 && 0 <= y < n ==>
                    #[trigger] dp[x][y] as int == Self::dp_val(grid@, rows as int - 1, x, y)
                    && 0 <= dp[x][y] <= 200,
            decreases n - c1,
        {
            let mut row_vec: Vec<i32> = Vec::new();
            let mut c2: usize = 0;
            while c2 < n
                invariant
                    rows == grid.len(),
                    n == grid[0].len(),
                    2 <= rows <= 70,
                    2 <= n <= 70,
                    forall |i: int| 0 <= i < rows ==> #[trigger] grid[i].len() == n,
                    forall |i: int, j: int|
                        0 <= i < rows && 0 <= j < n ==> 0 <= #[trigger] grid[i][j] <= 100,
                    0 <= c1 < n,
                    0 <= c2 <= n,
                    row_vec.len() == c2,
                    forall |y: int| 0 <= y < c2 ==>
                        #[trigger] row_vec[y] as int == Self::dp_val(grid@, rows as int - 1, c1 as int, y)
                        && 0 <= row_vec[y] <= 200,
                decreases n - c2,
            {
                proof {
                    assert(grid[rows as int - 1].len() == n);
                    assert(0 <= grid[rows as int - 1][c1 as int] <= 100);
                    assert(0 <= grid[rows as int - 1][c2 as int] <= 100);
                }
                let val: i32 = if c1 == c2 {
                    grid[rows - 1][c1]
                } else {
                    grid[rows - 1][c1] + grid[rows - 1][c2]
                };
                row_vec.push(val);
                c2 += 1;
            }
            dp.push(row_vec);
            c1 += 1;
        }
        let mut ri: usize = 1;
        while ri < rows
            invariant
                rows == grid.len(),
                n == grid[0].len(),
                2 <= rows <= 70,
                2 <= n <= 70,
                forall |i: int| 0 <= i < rows ==> #[trigger] grid[i].len() == n,
                forall |i: int, j: int|
                    0 <= i < rows && 0 <= j < n ==> 0 <= #[trigger] grid[i][j] <= 100,
                1 <= ri <= rows,
                dp.len() == n,
                forall |x: int| 0 <= x < n ==> #[trigger] dp[x].len() == n,
                forall |x: int, y: int| 0 <= x < n && 0 <= y < n ==>
                    #[trigger] dp[x][y] as int == Self::dp_val(grid@, (rows - ri) as int, x, y)
                    && 0 <= dp[x][y] as int <= (ri as int) * 200,
            decreases rows - ri,
        {
            let r = rows - 1 - ri;
            let mut new_dp: Vec<Vec<i32>> = Vec::new();
            let mut c1: usize = 0;
            while c1 < n
                invariant
                    rows == grid.len(),
                    n == grid[0].len(),
                    2 <= rows <= 70,
                    2 <= n <= 70,
                    forall |i: int| 0 <= i < rows ==> #[trigger] grid[i].len() == n,
                    forall |i: int, j: int|
                        0 <= i < rows && 0 <= j < n ==> 0 <= #[trigger] grid[i][j] <= 100,
                    1 <= ri < rows,
                    r == rows - 1 - ri,
                    dp.len() == n,
                    forall |x: int| 0 <= x < n ==> #[trigger] dp[x].len() == n,
                    forall |x: int, y: int| 0 <= x < n && 0 <= y < n ==>
                        #[trigger] dp[x][y] as int == Self::dp_val(grid@, (r + 1) as int, x, y)
                        && 0 <= dp[x][y] as int <= (ri as int) * 200,
                    0 <= c1 <= n,
                    new_dp.len() == c1,
                    forall |x: int| 0 <= x < c1 ==> #[trigger] new_dp[x].len() == n,
                    forall |x: int, y: int| 0 <= x < c1 && 0 <= y < n ==>
                        #[trigger] new_dp[x][y] as int == Self::dp_val(grid@, r as int, x, y)
                        && 0 <= new_dp[x][y] as int <= ((ri + 1) as int) * 200,
                decreases n - c1,
            {
                let mut row_vec: Vec<i32> = Vec::new();
                let mut c2: usize = 0;
                while c2 < n
                    invariant
                        rows == grid.len(),
                        n == grid[0].len(),
                        2 <= rows <= 70,
                        2 <= n <= 70,
                        forall |i: int| 0 <= i < rows ==> #[trigger] grid[i].len() == n,
                        forall |i: int, j: int|
                            0 <= i < rows && 0 <= j < n ==> 0 <= #[trigger] grid[i][j] <= 100,
                        1 <= ri < rows,
                        r == rows - 1 - ri,
                        dp.len() == n,
                        forall |x: int| 0 <= x < n ==> #[trigger] dp[x].len() == n,
                        forall |x: int, y: int| 0 <= x < n && 0 <= y < n ==>
                            #[trigger] dp[x][y] as int == Self::dp_val(grid@, (r + 1) as int, x, y)
                            && 0 <= dp[x][y] as int <= (ri as int) * 200,
                        0 <= c1 < n,
                        0 <= c2 <= n,
                        row_vec.len() == c2,
                        forall |y: int| 0 <= y < c2 ==>
                            #[trigger] row_vec[y] as int == Self::dp_val(grid@, r as int, c1 as int, y)
                            && 0 <= row_vec[y] as int <= ((ri + 1) as int) * 200,
                    decreases n - c2,
                {
                    proof {
                        assert(grid[r as int].len() == n);
                        assert(0 <= grid[r as int][c1 as int] <= 100);
                        assert(0 <= grid[r as int][c2 as int] <= 100);
                        assert(dp[c1 as int].len() == n);
                        if c1 > 0 {
                            assert(dp[c1 as int - 1].len() == n);
                        }
                        if c1 + 1 < n {
                            assert(dp[c1 as int + 1].len() == n);
                        }
                    }
                    let cherries: i32 = if c1 == c2 { grid[r][c1] } else { grid[r][c1] + grid[r][c2] };
                    let v_1_1 = if c1 > 0 && c2 > 0 { dp[c1 - 1][c2 - 1] } else { 0 };
                    let v_10 = if c1 > 0 { dp[c1 - 1][c2] } else { 0 };
                    let v_11 = if c1 > 0 && c2 + 1 < n { dp[c1 - 1][c2 + 1] } else { 0 };
                    let v0_1 = if c2 > 0 { dp[c1][c2 - 1] } else { 0 };
                    let v00 = dp[c1][c2];
                    let v01 = if c2 + 1 < n { dp[c1][c2 + 1] } else { 0 };
                    let v1_1 = if c1 + 1 < n && c2 > 0 { dp[c1 + 1][c2 - 1] } else { 0 };
                    let v10 = if c1 + 1 < n { dp[c1 + 1][c2] } else { 0 };
                    let v11 = if c1 + 1 < n && c2 + 1 < n { dp[c1 + 1][c2 + 1] } else { 0 };
                    proof {
                        assert(v_1_1 as int == Self::dp_val(grid@, (r + 1) as int, c1 as int - 1, c2 as int - 1));
                        assert(v_10 as int == Self::dp_val(grid@, (r + 1) as int, c1 as int - 1, c2 as int));
                        assert(v_11 as int == Self::dp_val(grid@, (r + 1) as int, c1 as int - 1, c2 as int + 1));
                        assert(v0_1 as int == Self::dp_val(grid@, (r + 1) as int, c1 as int, c2 as int - 1));
                        assert(v00 as int == Self::dp_val(grid@, (r + 1) as int, c1 as int, c2 as int));
                        assert(v01 as int == Self::dp_val(grid@, (r + 1) as int, c1 as int, c2 as int + 1));
                        assert(v1_1 as int == Self::dp_val(grid@, (r + 1) as int, c1 as int + 1, c2 as int - 1));
                        assert(v10 as int == Self::dp_val(grid@, (r + 1) as int, c1 as int + 1, c2 as int));
                        assert(v11 as int == Self::dp_val(grid@, (r + 1) as int, c1 as int + 1, c2 as int + 1));
                    }
                    let best = Self::max_i32(
                        Self::max_i32(
                            Self::max_i32(v_1_1, v_10),
                            Self::max_i32(v_11, v0_1)
                        ),
                        Self::max_i32(
                            Self::max_i32(v00, v01),
                            Self::max_i32(v1_1, Self::max_i32(v10, v11))
                        )
                    );
                    row_vec.push(cherries + best);
                    c2 += 1;
                }
                new_dp.push(row_vec);
                c1 += 1;
            }
            dp = new_dp;
            ri += 1;
        }
        proof {
            assert(dp[0].len() == n);
        }
        dp[0][n - 1]
    }
}

}
