use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub fn satisfies_conditions(grid: Vec<Vec<i32>>) -> (result: bool)
        requires
            1 <= grid.len() <= 10,
            forall |i: int| 0 <= i < grid.len() ==> 1 <= #[trigger] grid[i].len() <= 10,
            forall |i: int| 0 <= i < grid.len() ==> #[trigger] grid[i].len() == grid[0].len(),
            forall |i: int, j: int| 0 <= i < grid.len() && 0 <= j < grid[0].len() ==> 0 <= #[trigger] grid[i][j] <= 9,
        ensures
            result == (
                (forall |i: int, j: int|
                    0 <= i && i + 1 < grid.len() && 0 <= j < grid[0].len() ==>
                    #[trigger] grid[i][j] == grid[i + 1][j])
                &&
                (forall |i: int, j: int|
                    0 <= i < grid.len() && 0 <= j && j + 1 < grid[0].len() ==>
                    #[trigger] grid[i][j] != grid[i][j + 1])
            ),
    {
        let rows = grid.len();
        let cols = grid[0].len();
        let mut i: usize = 0;
        while i < rows
            invariant
                0 <= i <= rows,
                rows == grid.len(),
                cols == grid[0].len(),
                1 <= rows <= 10,
                1 <= cols <= 10,
                forall |r: int| 0 <= r < rows ==> #[trigger] grid[r].len() == cols,
                forall |r: int, c: int|
                    0 <= r < i as int && r + 1 < rows as int && 0 <= c < cols as int ==>
                    #[trigger] grid[r][c] == grid[r + 1][c],
                forall |r: int, c: int|
                    0 <= r < i as int && 0 <= c && c + 1 < cols as int ==>
                    #[trigger] grid[r][c] != grid[r][c + 1],
            decreases rows - i,
        {
            proof {
                assert(grid[i as int].len() == cols);
                if i + 1 < rows {
                    assert(grid[i as int + 1].len() == cols);
                }
            }
            let mut j: usize = 0;
            while j < cols
                invariant
                    0 <= i < rows,
                    0 <= j <= cols,
                    rows == grid.len(),
                    cols == grid[0].len(),
                    1 <= rows <= 10,
                    1 <= cols <= 10,
                    grid[i as int].len() == cols,
                    i + 1 < rows ==> grid[i as int + 1].len() == cols,
                    forall |r: int| 0 <= r < rows ==> #[trigger] grid[r].len() == cols,
                    forall |r: int, c: int|
                        0 <= r < i as int && r + 1 < rows as int && 0 <= c < cols as int ==>
                        #[trigger] grid[r][c] == grid[r + 1][c],
                    forall |r: int, c: int|
                        0 <= r < i as int && 0 <= c && c + 1 < cols as int ==>
                        #[trigger] grid[r][c] != grid[r][c + 1],
                    forall |c: int|
                        0 <= c < j as int && i as int + 1 < rows as int ==>
                        #[trigger] grid[i as int][c] == grid[i as int + 1][c],
                    forall |c: int|
                        0 <= c < j as int && c + 1 < cols as int ==>
                        #[trigger] grid[i as int][c] != grid[i as int][c + 1],
                decreases cols - j,
            {
                if i + 1 < rows && grid[i][j] != grid[i + 1][j] {
                    proof {
                        assert(grid[i as int][j as int] != grid[i as int + 1][j as int]);
                    }
                    return false;
                }
                if j + 1 < cols && grid[i][j] == grid[i][j + 1] {
                    proof {
                        assert(grid[i as int][j as int] == grid[i as int][j as int + 1]);
                    }
                    return false;
                }
                j = j + 1;
            }
            i = i + 1;
        }
        true
    }
}

}
