use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub fn matrix_reshape(mat: Vec<Vec<i32>>, r: i32, c: i32) -> (res: Vec<Vec<i32>>)
        requires
            1 <= mat.len() <= 100,
            1 <= mat[0].len() <= 100,
            1 <= r <= 300,
            1 <= c <= 300,
            forall |k: int| 0 <= k < mat.len() ==> #[trigger] mat[k].len() == mat[0].len(),
            forall |i:int, j: int| 0 <= i < mat.len() && 0 <= j < mat[i].len() ==> -1_000 <= #[trigger] mat[i][j] <= 1_000,
            mat.len() * mat[0].len() <= usize::MAX,
            r * c <= usize::MAX,
        ensures
            ({
                let m = mat.len();
                let n = mat[0].len();
                if m * n != r as usize * c as usize {
                    res@ =~~= mat@
                } else {
                    res.len() == r as int
                    && (forall |i: int| 0 <= i < r ==> #[trigger] res[i].len() == c as int)
                    && (forall |i: int, j: int| 0 <= i < mat.len() && 0 <= j < mat[0].len() ==>
                        res[((i * n + j) / c as int) as int][((i * n + j) % c as int) as int] == mat[i][j])
                }
            }),
    {
        let m = mat.len();
        let n = mat[0].len();

        if m * n != r as usize * c as usize {
            return mat;
        }

        let mut result: Vec<Vec<i32>> = Vec::new();
        let mut ri: usize = 0;
        while ri < r as usize
            invariant
                0 <= ri <= r as usize,
                1 <= r <= 300,
                1 <= c <= 300,
                result.len() == ri,
                forall |k: int| 0 <= k < ri ==> #[trigger] result[k].len() == c as int,
            decreases r as usize - ri,
        {
            let mut row: Vec<i32> = Vec::new();
            let mut ci: usize = 0;
            while ci < c as usize
                invariant
                    1 <= c <= 300,
                    0 <= ci <= c as usize,
                    row.len() == ci,
                decreases c as usize - ci,
            {
                row.push(0i32);
                ci += 1;
            }
            result.push(row);
            ri += 1;
        }

        let mut i: usize = 0;
        while i < m
            invariant
                0 <= i <= m,
                m == mat.len(),
                n == mat[0].len(),
                1 <= m <= 100,
                1 <= n <= 100,
                1 <= r <= 300,
                1 <= c <= 300,
                m * n == r as usize * c as usize,
                forall |k: int| 0 <= k < m ==> #[trigger] mat[k].len() == n,
                result.len() == r as int,
                forall |k: int| 0 <= k < r ==> #[trigger] result[k].len() == c as int,
                forall |pi: int, pj: int| 0 <= pi < i && 0 <= pj < n ==>
                    result[((pi * n + pj) / c as int) as int][((pi * n + pj) % c as int) as int] == #[trigger] mat[pi][pj],
            decreases m - i,
        {
            let mut j: usize = 0;
            while j < n
                invariant
                    0 <= i < m,
                    0 <= j <= n,
                    m == mat.len(),
                    n == mat[0].len(),
                    1 <= m <= 100,
                    1 <= n <= 100,
                    1 <= r <= 300,
                    1 <= c <= 300,
                    m * n == r as usize * c as usize,
                    forall |k: int| 0 <= k < m ==> #[trigger] mat[k].len() == n,
                    result.len() == r as int,
                    forall |k: int| 0 <= k < r ==> #[trigger] result[k].len() == c as int,
                    forall |pi: int, pj: int| (0 <= pi < i && 0 <= pj < n) || (pi == i && 0 <= pj < j) ==>
                        result[((pi * n + pj) / c as int) as int][((pi * n + pj) % c as int) as int] == #[trigger] mat[pi][pj],
                decreases n - j,
            {
                proof {
                    assert(0 <= i * n <= m * n && i * n + j < m * n && m * n <= 10_000) by (nonlinear_arith)
                        requires 0 <= i < m, 0 <= j < n, 1 <= m <= 100, 1 <= n <= 100;
                }
                let flat: usize = i * n + j;
                let new_row: usize = flat / c as usize;
                let new_col: usize = flat % c as usize;

                proof {
                    assert(0 <= new_row < r as usize && 0 <= new_col < c as usize) by (nonlinear_arith)
                        requires
                            flat < r as usize * c as usize,
                            1 <= r,
                            1 <= c,
                            new_row == flat / c as usize,
                            new_col == flat % c as usize;
                }

                proof {
                    assert(mat[i as int].len() == n);
                }
                let val = mat[i][j];
                let mut row = result[new_row].clone();
                let ghost old_result = result@;
                proof {
                    assert(row@ =~= old_result[new_row as int]@);
                }
                row.set(new_col, val);
                result.set(new_row, row);

                proof {
                    assert forall |pi: int, pj: int|
                        (0 <= pi < i && 0 <= pj < n) || (pi == i && 0 <= pj < j + 1)
                    implies
                        result[((pi * n + pj) / c as int) as int][((pi * n + pj) % c as int) as int] == #[trigger] mat[pi][pj]
                    by {
                        if pi == i as int && pj == j as int {
                            assert(pi * n + pj == flat as int);
                        } else {
                            let pflat = pi * (n as int) + pj;
                            assert(0 <= pflat < flat as int) by (nonlinear_arith)
                                requires
                                    (0 <= pi < i && 0 <= pj < n) || (pi == i && 0 <= pj < j),
                                    pflat == pi * (n as int) + pj,
                                    flat as int == (i as int) * (n as int) + (j as int);
                            let pr = pflat / (c as int);
                            let pc = pflat % (c as int);
                            assert(0 <= pr < r as int && 0 <= pc < c as int) by (nonlinear_arith)
                                requires
                                    0 <= pflat < flat as int,
                                    flat < r as usize * c as usize,
                                    1 <= r,
                                    1 <= c,
                                    pr == pflat / (c as int),
                                    pc == pflat % (c as int);
                            assert(pr != new_row as int || pc != new_col as int) by (nonlinear_arith)
                                requires
                                    0 <= pflat < flat as int,
                                    c >= 1,
                                    pr == pflat / (c as int),
                                    pc == pflat % (c as int),
                                    new_row as int == (flat as int) / (c as int),
                                    new_col as int == (flat as int) % (c as int);
                            if pr == new_row as int {
                                assert(result@[pr]@[pc] == old_result[pr]@[pc]);
                            } else {
                                assert(result@[pr] == old_result[pr]);
                            }
                        }
                    }
                }

                j += 1;
            }
            i += 1;
        }

        result
    }
}

}
