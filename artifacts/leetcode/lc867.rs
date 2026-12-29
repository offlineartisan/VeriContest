use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub fn transpose(matrix: Vec<Vec<i32>>) -> (res: Vec<Vec<i32>>)
        requires
            1 <= matrix.len() <= 1_000,
            1 <= matrix[0].len() <= 1_000,
            forall |r: int| 0 <= r < matrix.len() ==> #[trigger] matrix[r].len() == matrix[0].len(),
            matrix.len() * matrix[0].len() <= 100_000,
            forall |r: int, c: int| 0 <= r < matrix.len() && 0 <= c < matrix[r].len() ==> -1_000_000_000 <= #[trigger] matrix[r][c] <= 1_000_000_000,
        ensures
            res.len() == matrix[0].len(),
            forall |c: int| 0 <= c < res.len() ==> #[trigger] res[c].len() == matrix.len(),
            forall |r: int, c: int| 0 <= r < matrix.len() && 0 <= c < matrix[0].len() ==> #[trigger] res[c][r] == matrix[r][c],
    {
        let rows = matrix.len();
        let cols = matrix[0].len();
        let mut result: Vec<Vec<i32>> = Vec::new();
        let mut c: usize = 0;
        while c < cols
            invariant
                1 <= rows <= 1_000,
                1 <= cols <= 1_000,
                rows == matrix.len(),
                cols == matrix[0].len(),
                forall |r: int| 0 <= r < matrix.len() ==> #[trigger] matrix[r].len() == matrix[0].len(),
                0 <= c <= cols,
                result.len() == c,
                forall |j: int| 0 <= j < c ==> #[trigger] result[j].len() == rows,
                forall |r: int, j: int| 0 <= r < rows && 0 <= j < c ==> #[trigger] result[j][r] == matrix[r][j],
            decreases cols - c,
        {
            let mut row: Vec<i32> = Vec::new();
            let mut r: usize = 0;
            while r < rows
                invariant
                    1 <= rows <= 1_000,
                    1 <= cols <= 1_000,
                    rows == matrix.len(),
                    cols == matrix[0].len(),
                    forall |rr: int| 0 <= rr < matrix.len() ==> #[trigger] matrix[rr].len() == matrix[0].len(),
                    0 <= r <= rows,
                    0 <= c < cols,
                    row.len() == r,
                    forall |i: int| 0 <= i < r ==> #[trigger] row[i] == matrix[i][c as int],
                decreases rows - r,
            {
                proof {
                    assert(matrix[r as int].len() == matrix[0].len());
                }
                row.push(matrix[r][c]);
                r += 1;
            }
            result.push(row);
            c += 1;
        }
        result
    }
}

}
