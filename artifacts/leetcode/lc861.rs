use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn cols(grid: Seq<Vec<i32>>) -> int {
        if grid.len() > 0 { grid[0].len() as int } else { 0 }
    }

    pub open spec fn pow2(exp: int) -> int
        decreases exp,
    {
        if exp <= 0 { 1 } else { 2 * Self::pow2(exp - 1) }
    }

    pub open spec fn normalized_bit(grid: Seq<Vec<i32>>, i: int, j: int) -> int
        recommends
            0 <= i < grid.len(),
            0 <= j < Self::cols(grid),
            forall|r: int| 0 <= r < grid.len() ==> #[trigger] grid[r].len() == Self::cols(grid),
    {
        if grid[i][0] == 0 {
            1 - grid[i][j] as int
        } else {
            grid[i][j] as int
        }
    }

    pub open spec fn normalized_ones_prefix(grid: Seq<Vec<i32>>, j: int, rows_end: int) -> int
        recommends
            0 <= j < Self::cols(grid),
            0 <= rows_end <= grid.len(),
            forall|r: int| 0 <= r < grid.len() ==> #[trigger] grid[r].len() == Self::cols(grid),
        decreases rows_end,
    {
        if rows_end <= 0 {
            0
        } else {
            Self::normalized_ones_prefix(grid, j, rows_end - 1)
                + if Self::normalized_bit(grid, rows_end - 1, j) == 1 { 1int } else { 0int }
        }
    }

    pub open spec fn max_int(a: int, b: int) -> int {
        if a >= b { a } else { b }
    }

    pub open spec fn best_ones_at(grid: Seq<Vec<i32>>, j: int) -> int
        recommends
            0 <= j < Self::cols(grid),
            forall|r: int| 0 <= r < grid.len() ==> #[trigger] grid[r].len() == Self::cols(grid),
    {
        let ones = Self::normalized_ones_prefix(grid, j, grid.len() as int);
        Self::max_int(ones, grid.len() - ones)
    }

    pub open spec fn score_rev_prefix(grid: Seq<Vec<i32>>, processed: int) -> int
        recommends
            0 <= processed <= Self::cols(grid),
            forall|r: int| 0 <= r < grid.len() ==> #[trigger] grid[r].len() == Self::cols(grid),
        decreases processed,
    {
        if processed <= 0 {
            0
        } else {
            Self::score_rev_prefix(grid, processed - 1)
                + Self::best_ones_at(grid, Self::cols(grid) - processed) * Self::pow2(processed - 1)
        }
    }

    proof fn lemma_pow2_pos(e: int)
        ensures
            Self::pow2(e) >= 1,
        decreases e,
    {
        if e > 0 {
            Self::lemma_pow2_pos(e - 1);
        }
    }

    proof fn lemma_pow2_mono(a: int, b: int)
        requires
            0 <= a <= b,
        ensures
            1 <= Self::pow2(a) <= Self::pow2(b),
        decreases b - a,
    {
        Self::lemma_pow2_pos(a);
        if a < b {
            Self::lemma_pow2_mono(a, b - 1);
            Self::lemma_pow2_pos(b - 1);
        }
    }

    pub fn matrix_score(grid: Vec<Vec<i32>>) -> (result: i32)
        requires
            1 <= grid.len() <= 20,
            1 <= grid[0].len() <= 20,
            forall|r: int| 0 <= r < grid.len() ==> #[trigger] grid[r].len() == grid[0].len(),
            forall|r: int, c: int|
                0 <= r < grid.len() && 0 <= c < grid[0].len() ==> 0 <= #[trigger] grid[r][c] <= 1,
        ensures
            result as int == Self::score_rev_prefix(grid@, Self::cols(grid@)),
    {
        let rows = grid.len();
        let cols = grid[0].len();
        let mut result: i32 = 0;
        let mut place: i32 = 1;
        let mut j: usize = cols;
        while j > 0
            invariant
                0 <= j <= cols,
                rows == grid.len(),
                cols == grid[0].len(),
                1 <= rows <= 20,
                1 <= cols <= 20,
                forall|r: int| 0 <= r < grid.len() ==> (#[trigger] grid@[r]).len() == cols,
                forall|r: int, c: int|
                    0 <= r < grid.len() && 0 <= c < cols ==> 0 <= (#[trigger] grid@[r]@[c]) <= 1,
                place as int == Self::pow2((cols - j) as int),
                0 <= result as int <= (rows as int) * (Self::pow2((cols - j) as int) - 1),
                result as int == Self::score_rev_prefix(grid@, (cols - j) as int),
            decreases j,
        {
            let col = j - 1;
            let mut ones: i32 = 0;
            let mut i: usize = 0;
            while i < rows
                invariant
                    0 <= i <= rows,
                    rows == grid.len(),
                    cols == grid[0].len(),
                    1 <= rows <= 20,
                    1 <= cols <= 20,
                    0 <= col < cols,
                    forall|r: int| 0 <= r < grid.len() ==> (#[trigger] grid@[r]).len() == cols,
                    forall|r: int, c: int|
                        0 <= r < grid.len() && 0 <= c < cols ==> 0 <= (#[trigger] grid@[r]@[c]) <= 1,
                    0 <= ones <= i,
                    ones as int == Self::normalized_ones_prefix(grid@, col as int, i as int),
                decreases rows - i,
            {
                proof {
                    assert(grid@[i as int].len() == cols);
                }
                let one = grid[i][col] == grid[i][0];
                if one {
                    ones = ones + 1;
                }
                i = i + 1;
            }
            let zeros = rows as i32 - ones;
            let best = if ones >= zeros { ones } else { zeros };
            proof {
                let proc = (cols - j) as int;
                Self::lemma_pow2_mono(proc, 19);
                assert(Self::pow2(19) == 524_288) by (compute);
                let p = place as int;
                let r_int = rows as int;
                let b_int = best as int;
                let res_int = result as int;
                assert(0 <= b_int * p <= r_int * p
                    && res_int + b_int * p <= r_int * (2 * p - 1)
                    && r_int * (2 * p - 1) <= 20 * (2 * 524_288 - 1)) by (nonlinear_arith)
                    requires
                        1 <= r_int <= 20,
                        0 <= b_int <= r_int,
                        1 <= p <= 524_288,
                        0 <= res_int <= r_int * (p - 1);
            }
            result = result + best * place;
            place = place * 2;
            j = j - 1;
        }
        result
    }
}

}
