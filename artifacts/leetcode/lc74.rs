use vstd::prelude::*;
use vstd::arithmetic::*;

fn main() {}

verus! {

pub struct Solution;

spec fn flat_at(matrix: Seq<Vec<i32>>, cols: int, idx: int) -> i32 {
    matrix[idx / cols][idx % cols]
}

proof fn lemma_row_sorted(matrix: Seq<Vec<i32>>, r: int, c1: int, c2: int)
    requires
        0 <= r < matrix.len(),
        0 <= c1 <= c2 < matrix[r].len(),
        forall |i: int, j: int| 0 <= i < matrix.len() && 0 <= j < matrix[i].len() - 1 ==>
            #[trigger] matrix[i][j] <= matrix[i][j + 1],
    ensures
        matrix[r][c1] <= matrix[r][c2],
    decreases c2 - c1,
{
    if c1 < c2 {
        lemma_row_sorted(matrix, r, c1, c2 - 1);
        assert(matrix[r][c2 - 1] <= matrix[r][c2]);
    }
}

proof fn lemma_rows_strictly_increasing(matrix: Seq<Vec<i32>>, r1: int, r2: int)
    requires
        1 <= matrix.len(),
        1 <= matrix[0].len(),
        forall |i: int| 0 <= i < matrix.len() ==> #[trigger] matrix[i].len() == matrix[0].len(),
        forall |i: int, j: int| 0 <= i < matrix.len() && 0 <= j < matrix[i].len() - 1 ==>
            #[trigger] matrix[i][j] <= matrix[i][j + 1],
        forall |i: int| 1 <= i < matrix.len() ==>
            #[trigger] matrix[i][0] > matrix[i - 1][matrix[0].len() - 1],
        0 <= r1 < r2 < matrix.len(),
    ensures
        matrix[r1][matrix[0].len() - 1] < matrix[r2][0],
    decreases r2 - r1,
{
    if r1 + 1 < r2 {
        lemma_rows_strictly_increasing(matrix, r1, r2 - 1);
        lemma_row_sorted(matrix, r2 - 1, 0, matrix[0].len() - 1);
        assert(matrix[r2][0] > matrix[r2 - 1][matrix[0].len() - 1]);
    } else {
        assert(matrix[r2][0] > matrix[r2 - 1][matrix[0].len() - 1]);
    }
}

proof fn lemma_flat_sorted(matrix: Seq<Vec<i32>>, cols: int, a: int, b: int)
    requires
        1 <= matrix.len(),
        1 <= cols,
        cols == matrix[0].len(),
        forall |i: int| 0 <= i < matrix.len() ==> #[trigger] matrix[i].len() == matrix[0].len(),
        forall |i: int, j: int| 0 <= i < matrix.len() && 0 <= j < matrix[i].len() - 1 ==>
            #[trigger] matrix[i][j] <= matrix[i][j + 1],
        forall |i: int| 1 <= i < matrix.len() ==>
            #[trigger] matrix[i][0] > matrix[i - 1][matrix[0].len() - 1],
        0 <= a <= b < matrix.len() * cols,
    ensures
        0 <= a / cols < matrix.len(),
        0 <= a % cols < cols,
        0 <= b / cols < matrix.len(),
        0 <= b % cols < cols,
        matrix[a / cols][a % cols] <= matrix[b / cols][b % cols],
{
    let r1 = a / cols;
    let c1 = a % cols;
    let r2 = b / cols;
    let c2 = b % cols;
    assert(0 <= r1 < matrix.len() && 0 <= c1 < cols) by (nonlinear_arith)
        requires 0 <= a < matrix.len() * cols, cols >= 1, r1 == a / cols, c1 == a % cols;
    assert(0 <= r2 < matrix.len() && 0 <= c2 < cols) by (nonlinear_arith)
        requires 0 <= b < matrix.len() * cols, cols >= 1, r2 == b / cols, c2 == b % cols;
    assert(r1 <= r2 && (r1 == r2 ==> c1 <= c2)) by (nonlinear_arith)
        requires 0 <= a <= b, cols >= 1, r1 == a / cols, c1 == a % cols, r2 == b / cols, c2 == b % cols;
    if r1 == r2 {
        lemma_row_sorted(matrix, r1, c1, c2);
    } else {
        lemma_row_sorted(matrix, r1, c1, cols - 1);
        lemma_rows_strictly_increasing(matrix, r1, r2);
        lemma_row_sorted(matrix, r2, 0, c2);
    }
}

impl Solution {
    pub fn search_matrix(matrix: Vec<Vec<i32>>, target: i32) -> (res: bool) 
        requires
            1 <= matrix.len() <= 100, 
            1 <= matrix[0].len() <= 100, 
            forall |i: int| 0 <= i < matrix.len() ==> #[trigger] matrix[i].len() == matrix[0].len(),
            forall |i: int, j: int| 0 <= i < matrix.len() && 0 <= j < matrix[i].len()
                ==> -10_000 <= #[trigger] matrix[i][j] <= 10_000, 
            forall |i: int, j: int| 0 <= i < matrix.len() && 0 <= j < matrix[i].len() - 1 ==> 
                #[trigger] matrix[i][j] <= matrix[i][j + 1], 
            forall |i: int| 1 <= i < matrix.len() ==> 
                #[trigger] matrix[i][0] > matrix[i - 1][matrix[0].len() - 1],
            -10_000 <= target <= 10_000, 
        ensures
            res == (exists |i: int, j: int| 
                0 <= i < matrix.len() && 0 <= j < matrix[i].len() && matrix[i][j] == target),
    {
        let rows = matrix.len() as i32;
        let cols = matrix[0].len() as i32;

        proof {
            assert(1 <= rows * cols <= 10_000) by (nonlinear_arith)
                requires 1 <= rows <= 100, 1 <= cols <= 100;
        }
        let mut start = 0;
        let mut end = rows * cols - 1;

        while start <= end
            invariant
                rows as int == matrix.len(),
                cols as int == matrix[0].len(),
                1 <= rows <= 100,
                1 <= cols <= 100,
                1 <= rows * cols <= 10_000,
                forall |i: int| 0 <= i < matrix.len() ==> #[trigger] matrix[i].len() == matrix[0].len(),
                forall |i: int, j: int| 0 <= i < matrix.len() && 0 <= j < matrix[i].len() - 1 ==>
                    #[trigger] matrix[i][j] <= matrix[i][j + 1],
                forall |i: int| 1 <= i < matrix.len() ==>
                    #[trigger] matrix[i][0] > matrix[i - 1][matrix[0].len() - 1],
                0 <= start <= rows * cols,
                -1 <= end < rows * cols,
                forall |idx: int| 0 <= idx < start ==>
                    #[trigger] flat_at(matrix@, cols as int, idx) < target,
                forall |idx: int| end < idx < rows * cols ==>
                    #[trigger] flat_at(matrix@, cols as int, idx) > target,
            decreases end - start + 1,
        {
            let mid = start + (end - start) / 2;
            proof {
                assert(0 <= mid < rows * cols);
                assert(0 <= mid / cols < rows && 0 <= mid % cols < cols) by (nonlinear_arith)
                    requires 0 <= mid < rows * cols, 1 <= rows, 1 <= cols;
                assert(matrix[(mid / cols) as int].len() == matrix[0].len());
            }
            let mid_value = matrix[(mid / cols) as usize][(mid % cols) as usize];

            if mid_value == target {
                proof {
                    let r = (mid / cols) as int;
                    let c = (mid % cols) as int;
                    assert(0 <= r < matrix.len() && 0 <= c < matrix[r].len() && matrix[r][c] == target);
                }
                return true;
            } else if mid_value < target {
                proof {
                    assert forall |idx: int| 0 <= idx < mid + 1 implies
                        #[trigger] flat_at(matrix@, cols as int, idx) < target
                    by {
                        lemma_flat_sorted(matrix@, cols as int, idx, mid as int);
                    }
                }
                start = mid + 1;
            } else {
                proof {
                    assert forall |idx: int| mid - 1 < idx < rows * cols implies
                        #[trigger] flat_at(matrix@, cols as int, idx) > target
                    by {
                        lemma_flat_sorted(matrix@, cols as int, mid as int, idx);
                    }
                }
                end = mid - 1;
            }
        }

        proof {
            assert forall |i: int, j: int| 0 <= i < matrix.len() && 0 <= j < matrix[i].len() implies
                matrix[i][j] != target
            by {
                let idx = i * (cols as int) + j;
                assert(0 <= idx < rows * cols && idx / (cols as int) == i && idx % (cols as int) == j) by (nonlinear_arith)
                    requires 0 <= i < rows, 0 <= j < cols, cols >= 1, idx == i * (cols as int) + j;
                if idx < start {
                    assert(flat_at(matrix@, cols as int, idx) < target);
                } else {
                    assert(idx > end);
                    assert(flat_at(matrix@, cols as int, idx) > target);
                }
            }
        }
        false
    }
}

}
