use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn spec_gcd(a: nat, b: nat) -> nat
        decreases b
    {
        if b == 0 { a } else { Self::spec_gcd(b, a % b) }
    }

    pub open spec fn spec_divides_both(d: int, x: int, y: int) -> bool {
        x % d == 0 && y % d == 0
    }

    pub open spec fn spec_coprime_values(x: int, y: int) -> bool {
        x >= 1 && y >= 1 && Self::spec_gcd(x as nat, y as nat) == 1
    }

    pub open spec fn spec_last_pos_prefix(a: Seq<i32>, v: int, i: int) -> int
        decreases i
    {
        if i <= 0 {
            -1
        } else {
            let prev = Self::spec_last_pos_prefix(a, v, i - 1);
            if a[i - 1] as int == v {
                i
            } else {
                prev
            }
        }
    }

    pub open spec fn spec_last_pos(a: Seq<i32>, v: int) -> int {
        Self::spec_last_pos_prefix(a, v, a.len() as int)
    }

    pub open spec fn spec_pair_score(a: Seq<i32>, x: int, y: int) -> int {
        let px = Self::spec_last_pos(a, x);
        let py = Self::spec_last_pos(a, y);
        if px >= 1 && py >= 1 && Self::spec_coprime_values(x, y) {
            px + py
        } else {
            -1
        }
    }

    pub open spec fn spec_optimal_answer(a: Seq<i32>, res: int) -> bool {
        &&& forall|x: int, y: int|
            1 <= x <= 1000 && 1 <= y <= 1000 ==> Self::spec_pair_score(a, x, y) <= res
        &&& (res == -1 || exists|x: int, y: int|
            1 <= x <= 1000 && 1 <= y <= 1000 && Self::spec_pair_score(a, x, y) == res)
    }

    pub fn is_coprime_values(x: i32, y: i32) -> (res: bool)
        requires
            1 <= x <= 1000,
            1 <= y <= 1000,
        ensures
            res == Self::spec_coprime_values(x as int, y as int),
    {
        let mut a = x;
        let mut b = y;
        while b != 0
            invariant
                a >= 1,
                b >= 0,
                Self::spec_gcd(a as nat, b as nat) == Self::spec_gcd(x as nat, y as nat),
            decreases b,
        {
            let r = a % b;
            a = b;
            b = r;
        }
        a == 1
    }

    pub fn max_coprime_index_sum(a: Vec<i32>) -> (res: i32)
        requires
            2 <= a.len() <= 200000,
            forall|j: int| 0 <= j < a.len() as int ==> 1 <= #[trigger] a[j] <= 1000,
        ensures
            Self::spec_optimal_answer(a@, res as int),
    {
        let n = a.len();
        let mut last: Vec<i32> = Vec::new();
        let mut k: usize = 0;
        while k < 1001
            invariant
                0 <= k <= 1001,
                last.len() == k,
                forall|v: int| 0 <= v < k as int ==> #[trigger] last[v] == -1,
            decreases 1001 - k,
        {
            last.push(-1);
            k = k + 1;
        }

        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == a.len(),
                2 <= n <= 200000,
                last.len() == 1001,
                forall|j: int| 0 <= j < a.len() as int ==> 1 <= #[trigger] a[j] <= 1000,
                forall|v: int| 1 <= v <= 1000 ==> #[trigger] last[v] as int == Self::spec_last_pos_prefix(a@, v, i as int),
                forall|v: int| 1 <= v <= 1000 ==> last[v] == -1 || (1 <= #[trigger] last[v] <= i as i32),
            decreases n - i,
        {
            let v = a[i] as usize;
            last.set(v, i as i32 + 1);
            i = i + 1;
        }

        let mut ans: i32 = -1;
        let ghost mut best_x: int = 1;
        let ghost mut best_y: int = 1;
        let mut x: i32 = 1;
        while x <= 1000
            invariant
                1 <= x <= 1001,
                n == a.len(),
                2 <= n <= 200000,
                last.len() == 1001,
                forall|v: int| 1 <= v <= 1000 ==> #[trigger] last[v] as int == Self::spec_last_pos(a@, v),
                forall|v: int| 1 <= v <= 1000 ==> last[v] == -1 || (1 <= #[trigger] last[v] <= n as i32),
                ans >= -1,
                ans == -1 || (1 <= best_x <= 1000 && 1 <= best_y <= 1000 && Self::spec_pair_score(a@, best_x, best_y) == ans as int),
                forall|px: int, py: int|
                    1 <= px < x as int && 1 <= py <= 1000 ==> Self::spec_pair_score(a@, px, py) <= ans as int,
            decreases 1001 - x,
        {
            let mut y: i32 = 1;
            while y <= 1000
                invariant
                    1 <= x <= 1000,
                    1 <= y <= 1001,
                    n == a.len(),
                    2 <= n <= 200000,
                    last.len() == 1001,
                    forall|v: int| 1 <= v <= 1000 ==> #[trigger] last[v] as int == Self::spec_last_pos(a@, v),
                    forall|v: int| 1 <= v <= 1000 ==> last[v] == -1 || (1 <= #[trigger] last[v] <= n as i32),
                    ans >= -1,
                    ans == -1 || (1 <= best_x <= 1000 && 1 <= best_y <= 1000 && Self::spec_pair_score(a@, best_x, best_y) == ans as int),
                    forall|px: int, py: int|
                        1 <= px < x as int && 1 <= py <= 1000 ==> Self::spec_pair_score(a@, px, py) <= ans as int,
                    forall|py: int|
                        1 <= py < y as int ==> Self::spec_pair_score(a@, x as int, py) <= ans as int,
                decreases 1001 - y,
            {
                let cop = Self::is_coprime_values(x, y);
                let lx = last[x as usize];
                let ly = last[y as usize];
                if lx != -1 && ly != -1 && cop {
                    let cand = lx + ly;
                    if cand > ans {
                        ans = cand;
                        proof {
                            best_x = x as int;
                            best_y = y as int;
                        }
                    }
                }
                y = y + 1;
            }
            x = x + 1;
        }

        proof {
            if ans != -1 {
                assert(1 <= best_x <= 1000 && 1 <= best_y <= 1000
                    && Self::spec_pair_score(a@, best_x, best_y) == ans as int);
            }
        }

        ans
    }
}

}
