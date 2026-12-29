use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn is_x_cell(i: int, j: int, n: int) -> bool {
        i == j || i + j == n - 1
    }

    pub open spec fn is_x_matrix(g: Seq<Vec<i32>>) -> bool {
        let n = g.len() as int;
        forall |i: int, j: int|
            0 <= i < n && 0 <= j < n ==>
                if Self::is_x_cell(i, j, n) {
                    #[trigger] g[i][j] != 0
                } else {
                    #[trigger] g[i][j] == 0
                }
    }

    pub fn check_x_matrix(grid: Vec<Vec<i32>>) -> (result: bool)
        requires
            3 <= grid.len() <= 100,
            forall |i: int| 0 <= i < grid.len() ==> #[trigger] grid[i].len() == grid.len(),
            forall |i: int, j: int| 0 <= i < grid.len() && 0 <= j < grid.len() ==>
                0 <= #[trigger] grid[i][j] <= 100000,
        ensures
            result == Self::is_x_matrix(grid@),
    {
        let n = grid.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == grid.len(),
                3 <= n <= 100,
                forall |r: int| 0 <= r < n ==> #[trigger] grid[r].len() == n,
                forall |r: int, c: int| 0 <= r < i && 0 <= c < n ==>
                    if Self::is_x_cell(r, c, n as int) {
                        #[trigger] grid[r][c] != 0
                    } else {
                        #[trigger] grid[r][c] == 0
                    },
            decreases n - i,
        {
            assert(grid[i as int].len() == n);
            let mut j: usize = 0;
            while j < n
                invariant
                    0 <= j <= n,
                    0 <= i < n,
                    n == grid.len(),
                    3 <= n <= 100,
                    grid[i as int].len() == n,
                    forall |r: int| 0 <= r < n ==> #[trigger] grid[r].len() == n,
                    forall |c: int| 0 <= c < j ==>
                        if Self::is_x_cell(i as int, c, n as int) {
                            #[trigger] grid[i as int][c] != 0
                        } else {
                            #[trigger] grid[i as int][c] == 0
                        },
                decreases n - j,
            {
                if i == j || i + j == n - 1 {
                    if grid[i][j] == 0 {
                        assert(Self::is_x_cell(i as int, j as int, n as int));
                        assert(grid@[i as int][j as int] == 0);
                        return false;
                    }
                } else {
                    if grid[i][j] != 0 {
                        assert(!Self::is_x_cell(i as int, j as int, n as int));
                        assert(grid@[i as int][j as int] != 0);
                        return false;
                    }
                }
                j = j + 1;
            }
            i = i + 1;
        }
        true
    }
}

}
