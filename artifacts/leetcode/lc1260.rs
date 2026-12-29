use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn shifted_element(grid: Seq<Seq<i32>>, n: int, k: int, i: int, j: int) -> i32 {
        let total = (grid.len() as int) * n;
        let k_eff = k % total;
        let src = (i * n + j + total - k_eff) % total;
        grid[src / n][src % n]
    }

    pub fn shift_grid(grid: Vec<Vec<i32>>, k: i32) -> (result: Vec<Vec<i32>>)
        requires
            1 <= grid.deep_view().len() <= 50,
            forall|i: int|
                0 <= i < grid.deep_view().len() ==> 1 <= (#[trigger] grid.deep_view()[i]).len()
                    <= 50,
            forall|i: int|
                0 <= i < grid.deep_view().len() ==> (#[trigger] grid.deep_view()[i]).len()
                    == grid.deep_view()[0].len(),
            forall|i: int, j: int|
                0 <= i < grid.deep_view().len() && 0 <= j < grid.deep_view()[i].len() ==> -1000
                    <= #[trigger] grid.deep_view()[i][j] <= 1000,
            0 <= k <= 100,
        ensures
            result@.len() == grid.deep_view().len(),
            forall|i: int|
                0 <= i < result@.len() ==> (#[trigger] result@[i])@.len()
                    == grid.deep_view()[0].len(),
            forall|i: int, j: int|
                0 <= i < result@.len() && 0 <= j < result@[i]@.len() ==> (#[trigger] result@[i]@[j])
                    == Self::shifted_element(
                    grid.deep_view(),
                    grid.deep_view()[0].len() as int,
                    k as int,
                    i,
                    j,
                ),
    {
        let m: usize = grid.len();
        let n: usize = grid[0].len();
        assert(grid.deep_view()[0] == grid@[0]@);
        assert(1 <= (m as int) * (n as int) <= 2500) by (nonlinear_arith)
            requires
                1 <= m <= 50,
                1 <= n <= 50;
        let total: usize = m * n;
        let k_eff: usize = (k as usize) % total;
        let mut result: Vec<Vec<i32>> = Vec::new();
        let mut i: usize = 0;
        while i < m
            invariant
                0 <= i <= m,
                m == grid.deep_view().len(),
                m == grid.len(),
                1 <= m <= 50,
                n == grid.deep_view()[0].len(),
                1 <= n <= 50,
                total as int == (m as int) * (n as int),
                1 <= total <= 2500,
                0 <= k <= 100,
                k_eff as int == (k as int) % (total as int),
                0 <= k_eff < total,
                forall|r: int|
                    0 <= r < grid.deep_view().len() ==> (#[trigger] grid.deep_view()[r]).len() == n,
                result@.len() == i,
                forall|r: int| 0 <= r < i ==> (#[trigger] result@[r])@.len() == n,
                forall|r: int, c: int|
                    0 <= r < i && 0 <= c < n ==> (#[trigger] result@[r]@[c])
                        == Self::shifted_element(grid.deep_view(), n as int, k as int, r, c),
            decreases m - i,
        {
            let mut row: Vec<i32> = Vec::new();
            let mut j: usize = 0;
            while j < n
                invariant
                    0 <= j <= n,
                    0 <= i < m,
                    m == grid.deep_view().len(),
                    m == grid.len(),
                    1 <= m <= 50,
                    n == grid.deep_view()[0].len(),
                    1 <= n <= 50,
                    total as int == (m as int) * (n as int),
                    1 <= total <= 2500,
                    0 <= k <= 100,
                    k_eff as int == (k as int) % (total as int),
                    0 <= k_eff < total,
                    forall|r: int|
                        0 <= r < grid.deep_view().len() ==> (#[trigger] grid.deep_view()[r]).len() == n,
                    row@.len() == j,
                    forall|c: int|
                        0 <= c < j ==> (#[trigger] row@[c])
                            == Self::shifted_element(grid.deep_view(), n as int, k as int, i as int, c),
                decreases n - j,
            {
                assert(0 <= (i as int) * (n as int) + (j as int) < total as int) by (nonlinear_arith)
                    requires
                        0 <= i < m,
                        0 <= j < n,
                        total as int == (m as int) * (n as int);
                let linear: usize = i * n + j;
                let src: usize = (linear + total - k_eff) % total;
                assert(0 <= (src as int) / (n as int) < m as int && 0 <= (src as int) % (n as int) < n as int) by (nonlinear_arith)
                    requires
                        0 <= src < total,
                        total as int == (m as int) * (n as int),
                        1 <= n;
                let src_row: usize = src / n;
                let src_col: usize = src % n;
                assert(grid.deep_view()[src_row as int].len() == n);
                row.push(grid[src_row][src_col]);
                j = j + 1;
            }
            result.push(row);
            i = i + 1;
        }
        result
    }
}

}
