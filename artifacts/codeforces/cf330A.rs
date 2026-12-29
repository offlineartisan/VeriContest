use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn row_has_strawberry(grid: Seq<Vec<u8>>, i: int, c: int) -> bool {
    exists|j: int| 0 <= j < c && #[trigger] grid[i]@[j] == 1u8
}

pub open spec fn col_has_strawberry(grid: Seq<Vec<u8>>, j: int, r: int) -> bool {
    exists|i: int| 0 <= i < r && #[trigger] grid[i]@[j] == 1u8
}

pub open spec fn count_clean_rows(grid: Seq<Vec<u8>>, k: int, c: int) -> int
    decreases k,
{
    if k <= 0 {
        0int
    } else if !row_has_strawberry(grid, k - 1, c) {
        count_clean_rows(grid, k - 1, c) + 1
    } else {
        count_clean_rows(grid, k - 1, c)
    }
}

pub open spec fn count_clean_cols(grid: Seq<Vec<u8>>, k: int, r: int) -> int
    decreases k,
{
    if k <= 0 {
        0int
    } else if !col_has_strawberry(grid, k - 1, r) {
        count_clean_cols(grid, k - 1, r) + 1
    } else {
        count_clean_cols(grid, k - 1, r)
    }
}

impl Solution {
    pub fn cakeminator(r: usize, c: usize, grid: Vec<Vec<u8>>) -> (result: u64)
        requires
            2 <= r <= 10,
            2 <= c <= 10,
            grid.len() == r,
            forall|i: int| 0 <= i < grid.len() ==> #[trigger] grid[i].len() == c,
            forall|i: int, j: int| 0 <= i < grid.len() && 0 <= j < grid[i].len() ==> #[trigger] grid[i][j] == 0u8 || grid[i][j] == 1u8,
        ensures
            result as int == count_clean_rows(grid@, r as int, c as int) * (c as int)
                + count_clean_cols(grid@, c as int, r as int) * (r as int)
                - count_clean_rows(grid@, r as int, c as int) * count_clean_cols(grid@, c as int, r as int),
    {
        let mut clean_rows: u64 = 0;
        let mut i: usize = 0;
        while i < r
            invariant
                0 <= i <= r,
                2 <= r <= 10,
                2 <= c <= 10,
                grid.len() == r,
                forall|ii: int| 0 <= ii < grid.len() ==> (#[trigger] grid@[ii]).len() == c,
                clean_rows <= i,
                clean_rows as int == count_clean_rows(grid@, i as int, c as int),
            decreases r - i,
        {
            let mut clean: bool = true;
            let mut j: usize = 0;
            while j < c
                invariant
                    0 <= j <= c,
                    0 <= i < r,
                    2 <= r <= 10,
                    2 <= c <= 10,
                    grid.len() == r,
                    forall|ii: int| 0 <= ii < grid.len() ==> (#[trigger] grid@[ii]).len() == c,
                    clean <==> !exists|jj: int| 0 <= jj < j && #[trigger] grid[i as int]@[jj] == 1u8,
                decreases c - j,
            {
                if grid[i][j] == 1 {
                    clean = false;
                    proof {
                        assert(0 <= j as int && (j as int) < (j + 1) as int && grid[i as int]@[j as int] == 1u8);
                    }
                }
                j = j + 1;
            }
            if clean {
                clean_rows = clean_rows + 1;
            }
            i = i + 1;
        }
        let mut clean_cols: u64 = 0;
        let mut j: usize = 0;
        while j < c
            invariant
                0 <= j <= c,
                2 <= r <= 10,
                2 <= c <= 10,
                grid.len() == r,
                forall|ii: int| 0 <= ii < grid.len() ==> (#[trigger] grid@[ii]).len() == c,
                clean_rows <= r,
                clean_rows as int == count_clean_rows(grid@, r as int, c as int),
                clean_cols <= j,
                clean_cols as int == count_clean_cols(grid@, j as int, r as int),
            decreases c - j,
        {
            let mut clean: bool = true;
            let mut i: usize = 0;
            while i < r
                invariant
                    0 <= i <= r,
                    0 <= j < c,
                    2 <= r <= 10,
                    2 <= c <= 10,
                    grid.len() == r,
                    forall|ii: int| 0 <= ii < grid.len() ==> (#[trigger] grid@[ii]).len() == c,
                    clean <==> !exists|ii: int| 0 <= ii < i && #[trigger] grid[ii]@[j as int] == 1u8,
                decreases r - i,
            {
                if grid[i][j] == 1 {
                    clean = false;
                    proof {
                        assert(0 <= i as int && (i as int) < (i + 1) as int && grid[i as int]@[j as int] == 1u8);
                    }
                }
                i = i + 1;
            }
            if clean {
                clean_cols = clean_cols + 1;
            }
            j = j + 1;
        }
        proof {
            assert(clean_rows as int * (c as int) <= 100
                && clean_cols as int * (r as int) <= 100
                && clean_rows as int * (clean_cols as int) <= clean_rows as int * (c as int))
                by(nonlinear_arith)
                requires
                    0 <= clean_rows <= r <= 10,
                    0 <= clean_cols <= c <= 10;
        }
        clean_rows * (c as u64) + clean_cols * (r as u64) - clean_rows * clean_cols
    }
}

}
