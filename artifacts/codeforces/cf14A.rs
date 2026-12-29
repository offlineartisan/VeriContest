use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub fn bounding_box(grid: &Vec<Vec<u8>>, n: usize, m: usize) -> (result: (usize, usize, usize, usize))
        requires
            1 <= n <= 50,
            1 <= m <= 50,
            grid.len() == n,
            forall|i: int| 0 <= i < grid.len() ==> #[trigger] grid[i].len() == m,
            forall|i: int, j: int| 0 <= i < grid.len() && 0 <= j < grid[i].len()
                ==> #[trigger] grid[i][j] == 0u8 || grid[i][j] == 1u8,
            exists|i: int, j: int| 0 <= i < n && 0 <= j < m && #[trigger] grid[i][j] == 1u8,
        ensures
            result.0 < n,
            result.1 < n,
            result.2 < m,
            result.3 < m,
            result.0 <= result.1,
            result.2 <= result.3,
            forall|i: int, j: int| 0 <= i < n && 0 <= j < m && #[trigger] grid@[i][j] == 1u8
                ==> result.0 as int <= i && i <= result.1 as int
                    && result.2 as int <= j && j <= result.3 as int,
            exists|j: int| 0 <= j < m && #[trigger] grid@[result.0 as int][j] == 1u8,
            exists|j: int| 0 <= j < m && #[trigger] grid@[result.1 as int][j] == 1u8,
            exists|i: int| 0 <= i < n && #[trigger] grid@[i][result.2 as int] == 1u8,
            exists|i: int| 0 <= i < n && #[trigger] grid@[i][result.3 as int] == 1u8,
    {
        let mut min_r: usize = n;
        let mut max_r: usize = 0;
        let mut min_c: usize = m;
        let mut max_c: usize = 0;
        let mut found: bool = false;
        let ghost mut min_r_c: int = 0;
        let ghost mut max_r_c: int = 0;
        let ghost mut min_c_r: int = 0;
        let ghost mut max_c_r: int = 0;
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                1 <= n <= 50,
                1 <= m <= 50,
                grid.len() == n,
                forall|r: int| 0 <= r < grid.len() ==> #[trigger] grid[r].len() == m,
                !found ==> forall|r: int, c: int| 0 <= r < i as int && 0 <= c < m as int ==> #[trigger] grid@[r][c] != 1u8,
                found ==> (
                    min_r <= max_r && max_r < i
                    && min_c <= max_c && max_c < m
                    && 0 <= min_r_c < m && grid@[min_r as int][min_r_c] == 1u8
                    && 0 <= max_r_c < m && grid@[max_r as int][max_r_c] == 1u8
                    && 0 <= min_c_r < n && grid@[min_c_r][min_c as int] == 1u8
                    && 0 <= max_c_r < n && grid@[max_c_r][max_c as int] == 1u8
                    && forall|r: int, c: int| 0 <= r < i as int && 0 <= c < m as int && #[trigger] grid@[r][c] == 1u8
                        ==> min_r as int <= r && r <= max_r as int && min_c as int <= c && c <= max_c as int
                ),
            decreases n - i,
        {
            let mut j: usize = 0;
            while j < m
                invariant
                    0 <= i < n,
                    0 <= j <= m,
                    1 <= n <= 50,
                    1 <= m <= 50,
                    grid.len() == n,
                    forall|r: int| 0 <= r < grid.len() ==> #[trigger] grid[r].len() == m,
                    !found ==> (
                        (forall|r: int, c: int| 0 <= r < i as int && 0 <= c < m as int ==> #[trigger] grid@[r][c] != 1u8)
                        && (forall|c: int| 0 <= c < j as int ==> #[trigger] grid@[i as int][c] != 1u8)
                    ),
                    found ==> (
                        min_r <= max_r && max_r <= i
                        && min_c <= max_c && max_c < m
                        && 0 <= min_r_c < m && grid@[min_r as int][min_r_c] == 1u8
                        && 0 <= max_r_c < m && grid@[max_r as int][max_r_c] == 1u8
                        && 0 <= min_c_r < n && grid@[min_c_r][min_c as int] == 1u8
                        && 0 <= max_c_r < n && grid@[max_c_r][max_c as int] == 1u8
                        && (forall|r: int, c: int| 0 <= r < i as int && 0 <= c < m as int && #[trigger] grid@[r][c] == 1u8
                            ==> min_r as int <= r && r <= max_r as int && min_c as int <= c && c <= max_c as int)
                        && (forall|c: int| 0 <= c < j as int && #[trigger] grid@[i as int][c] == 1u8
                            ==> min_r as int <= i as int && i as int <= max_r as int && min_c as int <= c && c <= max_c as int)
                    ),
                decreases m - j,
            {
                proof {
                    assert(grid[i as int].len() == m);
                }
                if grid[i][j] == 1u8 {
                    if !found {
                        min_r = i;
                        max_r = i;
                        min_c = j;
                        max_c = j;
                        found = true;
                        proof {
                            min_r_c = j as int;
                            max_r_c = j as int;
                            min_c_r = i as int;
                            max_c_r = i as int;
                        }
                    } else {
                        if i < min_r { min_r = i; proof { min_r_c = j as int; } }
                        if i > max_r { max_r = i; proof { max_r_c = j as int; } }
                        if j < min_c { min_c = j; proof { min_c_r = i as int; } }
                        if j > max_c { max_c = j; proof { max_c_r = i as int; } }
                    }
                }
                j = j + 1;
            }
            i = i + 1;
        }
        proof {
            assert(found);
            assert(0 <= min_r_c < m && grid@[min_r as int][min_r_c] == 1u8);
            assert(0 <= max_r_c < m && grid@[max_r as int][max_r_c] == 1u8);
            assert(0 <= min_c_r < n && grid@[min_c_r][min_c as int] == 1u8);
            assert(0 <= max_c_r < n && grid@[max_c_r][max_c as int] == 1u8);
        }
        (min_r, max_r, min_c, max_c)
    }
}

}
