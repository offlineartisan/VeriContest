use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn check_no_divisor(n: int, d: int) -> bool {
        n % d != 0
    }

    pub open spec fn prime_int(n: int) -> bool {
        n > 1 && forall|d: int| 2 <= d && d * d <= n ==> #[trigger] Self::check_no_divisor(n, d)
    }

    pub open spec fn is_candidate_prime(n: int) -> bool {
        n > 10 && Self::prime_int(n)
    }

    pub open spec fn row_delta(d: int) -> int {
        if d == 0 {
            0
        } else if d == 1 {
            1
        } else if d == 2 {
            1
        } else if d == 3 {
            1
        } else if d == 4 {
            0
        } else if d == 5 {
            -1
        } else if d == 6 {
            -1
        } else {
            -1
        }
    }

    pub open spec fn col_delta(d: int) -> int {
        if d == 0 {
            1
        } else if d == 1 {
            1
        } else if d == 2 {
            0
        } else if d == 3 {
            -1
        } else if d == 4 {
            -1
        } else if d == 5 {
            -1
        } else if d == 6 {
            0
        } else {
            1
        }
    }

    pub open spec fn row_at(r: int, d: int, step: int) -> int {
        r + step * Self::row_delta(d)
    }

    pub open spec fn col_at(c: int, d: int, step: int) -> int {
        c + step * Self::col_delta(d)
    }

    pub open spec fn in_bounds(mat: Seq<Vec<i32>>, rr: int, cc: int) -> bool {
        mat.len() > 0 && 0 <= rr < mat.len() && 0 <= cc < mat[0].len() as int
    }

    pub open spec fn path_valid(mat: Seq<Vec<i32>>, r: int, c: int, d: int, step: int) -> bool {
        0 <= step <= 5 && mat.len() > 0 && forall|t: int| 0 <= t <= step ==> Self::in_bounds(mat, Self::row_at(r, d, t), Self::col_at(c, d, t))
    }

    pub open spec fn number_on_path(mat: Seq<Vec<i32>>, r: int, c: int, d: int, step: int) -> int
        decreases step
    {
        if step <= 0 {
            mat[r][c] as int
        } else {
            Self::number_on_path(mat, r, c, d, step - 1) * 10 + mat[Self::row_at(r, d, step)][Self::col_at(c, d, step)] as int
        }
    }

    pub open spec fn direction_numbers_upto(mat: Seq<Vec<i32>>, r: int, c: int, d: int, step_bound: int) -> Seq<i32>
        decreases step_bound
    {
        if step_bound <= 0 {
            seq![]
        } else {
            let prev = Self::direction_numbers_upto(mat, r, c, d, step_bound - 1);
            if Self::path_valid(mat, r, c, d, step_bound) {
                prev.push(Self::number_on_path(mat, r, c, d, step_bound) as i32)
            } else {
                prev
            }
        }
    }

    pub open spec fn cell_numbers_upto(mat: Seq<Vec<i32>>, r: int, c: int, d_bound: int) -> Seq<i32>
        decreases d_bound
    {
        if d_bound <= 0 {
            seq![]
        } else {
            Self::cell_numbers_upto(mat, r, c, d_bound - 1) + Self::direction_numbers_upto(mat, r, c, d_bound - 1, 5)
        }
    }

    pub open spec fn all_numbers_upto(mat: Seq<Vec<i32>>, idx_bound: int) -> Seq<i32>
        decreases idx_bound
    {
        if idx_bound <= 0 || mat.len() == 0 || mat[0].len() == 0 {
            seq![]
        } else {
            let prev = Self::all_numbers_upto(mat, idx_bound - 1);
            let idx = idx_bound - 1;
            if 0 <= idx < (mat.len() * mat[0].len()) as int {
                prev + Self::cell_numbers_upto(mat, idx / (mat[0].len() as int), idx % (mat[0].len() as int), 8)
            } else {
                prev
            }
        }
    }

    pub open spec fn all_numbers(mat: Seq<Vec<i32>>) -> Seq<i32> {
        if mat.len() == 0 || mat[0].len() == 0 {
            seq![]
        } else {
            Self::all_numbers_upto(mat, (mat.len() * mat[0].len()) as int)
        }
    }

    pub open spec fn count_occurrences(s: Seq<i32>, value: i32) -> nat
        decreases s.len()
    {
        if s.len() == 0 {
            0
        } else {
            Self::count_occurrences(s.drop_last(), value) + if s.last() == value { 1 as nat } else { 0 as nat }
        }
    }

    fn get_dx(d: usize) -> (res: i32)
        requires 0 <= d < 8,
        ensures -1 <= res <= 1, res as int == Self::row_delta(d as int),
    {
        if d == 0 { 0 } else if d == 1 { 1 } else if d == 2 { 1 } else if d == 3 { 1 }
        else if d == 4 { 0 } else if d == 5 { -1 } else if d == 6 { -1 } else { -1 }
    }

    fn get_dy(d: usize) -> (res: i32)
        requires 0 <= d < 8,
        ensures -1 <= res <= 1, res as int == Self::col_delta(d as int),
    {
        if d == 0 { 1 } else if d == 1 { 1 } else if d == 2 { 0 } else if d == 3 { -1 }
        else if d == 4 { -1 } else if d == 5 { -1 } else if d == 6 { 0 } else { 1 }
    }

    fn is_prime(num: i32) -> (res: bool)
        requires
            num >= 0,
            num <= 999_999,
        ensures
            res == Self::prime_int(num as int),
    {
        if num <= 1 {
            return false;
        }
        let mut d = 2;
        while d * d <= num
            invariant
                2 <= num <= 999_999,
                2 <= d <= 1000,
                d * d <= 1_000_000,
                forall|k: int| 2 <= k < d as int ==> #[trigger] Self::check_no_divisor(num as int, k),
            decreases 1001 - d,
        {
            if num % d == 0 {
                proof {
                    assert(!Self::check_no_divisor(num as int, d as int));
                }
                return false;
            }
            proof {
                assert(d < 1000) by (nonlinear_arith)
                    requires
                        2 <= d <= 1000,
                        d * d <= num,
                        num <= 999_999;
                assert((d + 1) * (d + 1) <= 1_000_000) by (nonlinear_arith)
                    requires
                        2 <= d < 1000;
            }
            d += 1;
        }
        proof {
            assert forall|k: int| 2 <= k && k * k <= num as int implies #[trigger] Self::check_no_divisor(num as int, k) by {
                assert(k < d as int) by (nonlinear_arith)
                    requires
                        2 <= k,
                        k * k <= num as int,
                        d as int * d as int > num as int,
                        d >= 2;
            }
        }
        true
    }

    pub fn most_frequent_prime(mat: Vec<Vec<i32>>) -> (res: i32)
        requires
            1 <= mat.len() <= 6,
            forall|i: int| 0 <= i < mat.len() ==> 1 <= #[trigger] mat[i].len() <= 6,
            forall|i: int| 0 <= i < mat.len() ==> #[trigger] mat[i].len() == mat[0].len(),
            forall|i: int, j: int| 0 <= i < mat.len() && 0 <= j < mat[0].len() ==> 1 <= #[trigger] mat[i][j] <= 9,
        ensures
            (res == -1) <==> (forall|k: int| 0 <= k < Self::all_numbers(mat@).len() ==> !Self::is_candidate_prime(#[trigger] Self::all_numbers(mat@)[k] as int)),
            res != -1 ==> (Self::is_candidate_prime(res as int) &&
             forall|k: int| 0 <= k < Self::all_numbers(mat@).len() && Self::is_candidate_prime(#[trigger] Self::all_numbers(mat@)[k] as int) ==>
                 (Self::count_occurrences(Self::all_numbers(mat@), Self::all_numbers(mat@)[k]) < Self::count_occurrences(Self::all_numbers(mat@), res) ||
                  (Self::count_occurrences(Self::all_numbers(mat@), Self::all_numbers(mat@)[k]) == Self::count_occurrences(Self::all_numbers(mat@), res) && Self::all_numbers(mat@)[k] <= res))),
    {
        let m = mat.len();
        let n = mat[0].len();
        proof {
            assert(1 <= m <= 6);
            assert(1 <= mat[0].len() <= 6);
            assert(m * n <= 36) by (nonlinear_arith)
                requires 1 <= m <= 6, 1 <= n <= 6;
        }
        let total = m * n;

        let mut nums: Vec<i32> = Vec::new();
        let mut idx = 0;
        while idx < total
            invariant
                1 <= m <= 6,
                1 <= n <= 6,
                m == mat.len(),
                n == mat[0].len(),
                total == m * n,
                forall|i: int| 0 <= i < mat.len() ==> #[trigger] mat[i].len() == n,
                forall|i: int, j: int| 0 <= i < m && 0 <= j < n ==> 1 <= #[trigger] mat[i][j] <= 9,
                0 <= idx <= total,
                nums@.len() <= idx * 40,
                nums@ =~= Self::all_numbers_upto(mat@, idx as int),
                forall|k: int| 0 <= k < nums@.len() ==> 0 <= #[trigger] nums@[k] && nums@[k] <= 999_999,
            decreases total - idx,
        {
            let r = idx / n;
            let c = idx % n;
            proof {
                assert(r < m && c < n) by (nonlinear_arith)
                    requires 1 <= m <= 6, 1 <= n <= 6, total == m * n, 0 <= idx < total, r == idx / n, c == idx % n;
                assert(mat[r as int].len() == n);
            }
            let ghost idx_base = nums@;
            let mut d = 0;
            while d < 8
                invariant
                    1 <= m <= 6,
                    1 <= n <= 6,
                    m == mat.len(),
                    n == mat[0].len(),
                    total == m * n,
                    forall|i: int| 0 <= i < mat.len() ==> #[trigger] mat[i].len() == n,
                    forall|i: int, j: int| 0 <= i < m && 0 <= j < n ==> 1 <= #[trigger] mat[i][j] <= 9,
                    0 <= idx < total,
                    r == idx / n,
                    c == idx % n,
                    0 <= r < m,
                    0 <= c < n,
                    mat[r as int].len() == n,
                    1 <= mat[r as int][c as int] <= 9,
                    0 <= d <= 8,
                    idx_base =~= Self::all_numbers_upto(mat@, idx as int),
                    idx_base.len() <= idx * 40,
                    nums@.len() <= idx_base.len() + d * 5,
                    nums@ =~= idx_base + Self::cell_numbers_upto(mat@, r as int, c as int, d as int),
                    forall|k: int| 0 <= k < nums@.len() ==> 0 <= #[trigger] nums@[k] && nums@[k] <= 999_999,
                decreases 8 - d,
            {
                let mut rr = r as i32;
                let mut cc = c as i32;
                let mut cur = mat[r][c];
                let mut active = true;
                let ghost dir_base = nums@;
                let mut step = 1;
                while step <= 5
                    invariant
                        1 <= m <= 6,
                        1 <= n <= 6,
                        m == mat.len(),
                        n == mat[0].len(),
                        total == m * n,
                        forall|i: int| 0 <= i < mat.len() ==> #[trigger] mat[i].len() == n,
                        forall|i: int, j: int| 0 <= i < m && 0 <= j < n ==> 1 <= #[trigger] mat[i][j] <= 9,
                        0 <= r < m,
                        0 <= c < n,
                        0 <= d < 8,
                        1 <= step <= 6,
                        rr as int == Self::row_at(r as int, d as int, step as int - 1),
                        cc as int == Self::col_at(c as int, d as int, step as int - 1),
                        -10 <= rr <= 20,
                        -10 <= cc <= 20,
                        active == Self::path_valid(mat@, r as int, c as int, d as int, step as int - 1),
                        active ==> cur as int == Self::number_on_path(mat@, r as int, c as int, d as int, step as int - 1),
                        step == 1 ==> 1 <= cur <= 9,
                        step == 2 ==> 1 <= cur <= 99,
                        step == 3 ==> 1 <= cur <= 999,
                        step == 4 ==> 1 <= cur <= 9999,
                        step == 5 ==> 1 <= cur <= 99_999,
                        step == 6 ==> 1 <= cur <= 999_999,
                        dir_base =~= idx_base + Self::cell_numbers_upto(mat@, r as int, c as int, d as int),
                        dir_base.len() <= idx_base.len() + d * 5,
                        nums@.len() <= dir_base.len() + (step - 1),
                        nums@ =~= dir_base + Self::direction_numbers_upto(mat@, r as int, c as int, d as int, step as int - 1),
                        forall|k: int| 0 <= k < nums@.len() ==> 0 <= #[trigger] nums@[k] && nums@[k] <= 999_999,
                    decreases 6 - step,
                {
                    let dx_d = Self::get_dx(d);
                    let dy_d = Self::get_dy(d);
                    rr += dx_d;
                    cc += dy_d;
                    proof {
                        assert((step as int - 1) * (dx_d as int) + (dx_d as int) == (step as int) * (dx_d as int)) by (nonlinear_arith);
                        assert((step as int - 1) * (dy_d as int) + (dy_d as int) == (step as int) * (dy_d as int)) by (nonlinear_arith);
                        assert(rr as int == Self::row_at(r as int, d as int, step as int));
                        assert(cc as int == Self::col_at(c as int, d as int, step as int));
                        assert(Self::path_valid(mat@, r as int, c as int, d as int, step as int)
                            == (active && Self::in_bounds(mat@, rr as int, cc as int))) by {
                            if active && Self::in_bounds(mat@, rr as int, cc as int) {
                                assert forall|t: int| 0 <= t <= step as int implies Self::in_bounds(mat@, Self::row_at(r as int, d as int, t), Self::col_at(c as int, d as int, t)) by {
                                    if t < step as int {
                                        assert(0 <= t <= step as int - 1);
                                    }
                                }
                            } else if Self::path_valid(mat@, r as int, c as int, d as int, step as int) {
                                assert(Self::in_bounds(mat@, Self::row_at(r as int, d as int, step as int), Self::col_at(c as int, d as int, step as int)));
                                assert(Self::path_valid(mat@, r as int, c as int, d as int, step as int - 1));
                            }
                        }
                    }
                    if active && 0 <= rr && rr < m as i32 && 0 <= cc && cc < n as i32 {
                        proof {
                            assert(mat[rr as int].len() == n);
                            assert(1 <= mat[rr as int][cc as int] <= 9);
                        }
                        cur = cur * 10 + mat[rr as usize][cc as usize];
                        nums.push(cur);
                        proof {
                            let prev = Self::direction_numbers_upto(mat@, r as int, c as int, d as int, step as int - 1);
                            assert(dir_base.add(prev).push(cur) =~= dir_base.add(prev.push(cur)));
                        }
                    } else {
                        active = false;
                    }
                    step += 1;
                }
                proof {
                    assert(nums@ =~= idx_base + Self::cell_numbers_upto(mat@, r as int, c as int, (d + 1) as int));
                }
                d += 1;
            }
            proof {
                assert(nums@ =~= Self::all_numbers_upto(mat@, (idx + 1) as int));
            }
            idx += 1;
        }

        proof {
            assert(nums@ =~= Self::all_numbers(mat@));
        }

        let mut best = -1;
        let mut best_count: i32 = 0;
        let mut i = 0;
        while i < nums.len()
            invariant
                nums@ =~= Self::all_numbers(mat@),
                nums@.len() <= 1440,
                forall|k: int| 0 <= k < nums@.len() ==> 0 <= #[trigger] nums@[k] && nums@[k] <= 999_999,
                0 <= i <= nums.len(),
                (best == -1) <==> (forall|k: int| 0 <= k < i as int ==> !Self::is_candidate_prime(#[trigger] nums@[k] as int)),
                best == -1 ==> best_count == 0,
                best != -1 ==> (
                    Self::is_candidate_prime(best as int)
                    && best_count >= 1
                    && best_count as nat == Self::count_occurrences(nums@, best)
                ),
                best != -1 ==> forall|k: int| 0 <= k < i as int && Self::is_candidate_prime(#[trigger] nums@[k] as int) ==> (
                    Self::count_occurrences(nums@, nums@[k]) < Self::count_occurrences(nums@, best)
                    || (Self::count_occurrences(nums@, nums@[k]) == Self::count_occurrences(nums@, best) && nums@[k] <= best)
                ),
            decreases nums.len() - i,
        {
            let val = nums[i];
            if val > 10 && Self::is_prime(val) {
                let mut count: i32 = 0;
                let mut j = 0;
                while j < nums.len()
                    invariant
                        nums@.len() <= 1440,
                        0 <= i < nums.len(),
                        val == nums@[i as int],
                        0 <= j <= nums.len(),
                        0 <= count <= j as i32,
                        j > i ==> count >= 1,
                        count as nat == Self::count_occurrences(nums@.take(j as int), val),
                    decreases nums.len() - j,
                {
                    proof {
                        assert(nums@.take((j + 1) as int).drop_last() =~= nums@.take(j as int));
                        assert(nums@.take((j + 1) as int).last() == nums@[j as int]);
                    }
                    if nums[j] == val {
                        count += 1;
                    }
                    j += 1;
                }
                proof {
                    assert(nums@.take(nums@.len() as int) =~= nums@);
                }
                if count > best_count || (count == best_count && val > best) {
                    best_count = count;
                    best = val;
                }
            }
            i += 1;
        }

        best
    }
}

}
