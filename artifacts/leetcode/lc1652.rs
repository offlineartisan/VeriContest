use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn circular_sum(code: Seq<i32>, n: int, start: int, count: int) -> int
        decreases count,
    {
        if count <= 0 || n <= 0 {
            0
        } else {
            code[start % n] as int + Self::circular_sum(code, n, start + 1, count - 1)
        }
    }

    pub open spec fn decrypt_val(code: Seq<i32>, n: int, k: int, i: int) -> int {
        if k > 0 {
            Self::circular_sum(code, n, i + 1, k)
        } else if k < 0 {
            Self::circular_sum(code, n, i + n + k, -k)
        } else {
            0
        }
    }

    proof fn lemma_circular_sum_snoc(code: Seq<i32>, n: int, start: int, count: int)
        requires
            n > 0,
            count >= 0,
        ensures
            Self::circular_sum(code, n, start, count + 1)
                == Self::circular_sum(code, n, start, count) + code[(start + count) % n] as int,
        decreases count,
    {
        if count == 0 {
            assert(Self::circular_sum(code, n, start + 1, 0) == 0);
        } else {
            Self::lemma_circular_sum_snoc(code, n, start + 1, count - 1);
        }
    }

    proof fn lemma_circular_sum_shift(code: Seq<i32>, n: int, start: int, count: int)
        requires
            n > 0,
            count >= 1,
        ensures
            Self::circular_sum(code, n, start + 1, count)
                == Self::circular_sum(code, n, start, count) - code[start % n] as int + code[(start + count) % n] as int,
    {
        Self::lemma_circular_sum_snoc(code, n, start + 1, count - 1);
    }

    proof fn lemma_circular_sum_bounds(code: Seq<i32>, n: int, start: int, count: int)
        requires
            n == code.len(),
            n > 0,
            count >= 0,
            forall|idx: int| 0 <= idx < n ==> 1 <= #[trigger] code[idx] <= 100,
        ensures
            0 <= Self::circular_sum(code, n, start, count) <= count * 100,
        decreases count,
    {
        if count > 0 {
            Self::lemma_circular_sum_bounds(code, n, start + 1, count - 1);
            assert(0 <= start % n < n);
        }
    }

    pub fn decrypt(code: Vec<i32>, k: i32) -> (result: Vec<i32>)
        requires
            1 <= code@.len() <= 100,
            forall|i: int| 0 <= i < code@.len() ==> 1 <= #[trigger] code@[i] <= 100,
            -(code@.len() as int - 1) <= k as int <= code@.len() as int - 1,
        ensures
            result@.len() == code@.len(),
            forall|i: int|
                0 <= i < code@.len() ==> (#[trigger] result@[i]) as int == Self::decrypt_val(
                    code@,
                    code@.len() as int,
                    k as int,
                    i,
                ),
    {
        let n = code.len();
        let mut result: Vec<i32> = Vec::new();
        if k == 0 {
            let mut i: usize = 0;
            while i < n
                invariant
                    0 <= i <= n,
                    n == code@.len(),
                    result@.len() == i,
                    k == 0,
                    forall|idx: int| 0 <= idx < i as int ==> (#[trigger] result@[idx]) as int == Self::decrypt_val(code@, n as int, k as int, idx),
                decreases n - i,
            {
                result.push(0);
                i = i + 1;
            }
            return result;
        }
        let mut sum: i32 = 0;
        if k > 0 {
            let mut j: usize = 0;
            while j < k as usize
                invariant
                    0 <= j <= k as usize,
                    n == code@.len(),
                    1 <= n <= 100,
                    1 <= k,
                    (k as int) < n as int,
                    forall|idx: int| 0 <= idx < n ==> 1 <= #[trigger] code@[idx] <= 100,
                    0 <= sum as int <= (j as int) * 100,
                    sum as int == Self::circular_sum(code@, n as int, 1, j as int),
                decreases k as usize - j,
            {
                proof {
                    Self::lemma_circular_sum_snoc(code@, n as int, 1, j as int);
                }
                sum = sum + code[(1 + j) % n];
                j = j + 1;
            }
            result.push(sum);
            let mut i: usize = 1;
            while i < n
                invariant
                    1 <= i <= n,
                    n == code@.len(),
                    1 <= n <= 100,
                    1 <= k,
                    (k as int) < n as int,
                    forall|idx: int| 0 <= idx < n ==> 1 <= #[trigger] code@[idx] <= 100,
                    result@.len() == i,
                    0 <= sum as int <= (k as int) * 100,
                    sum as int == Self::circular_sum(code@, n as int, i as int, k as int),
                    forall|idx: int| 0 <= idx < i as int ==> (#[trigger] result@[idx]) as int == Self::decrypt_val(code@, n as int, k as int, idx),
                decreases n - i,
            {
                proof {
                    Self::lemma_circular_sum_shift(code@, n as int, i as int, k as int);
                    Self::lemma_circular_sum_bounds(code@, n as int, i as int + 1, k as int);
                    assert(1 <= code@[(i as int) % (n as int)] <= 100);
                    assert(1 <= code@[(i as int + k as int) % (n as int)] <= 100);
                }
                sum = sum - code[i % n] + code[(i + k as usize) % n];
                result.push(sum);
                i = i + 1;
            }
        } else {
            let abs_k: usize = (-k) as usize;
            let mut j: usize = 0;
            while j < abs_k
                invariant
                    0 <= j <= abs_k,
                    n == code@.len(),
                    1 <= n <= 100,
                    -(n as int - 1) <= (k as int),
                    k < 0,
                    abs_k as int == -(k as int),
                    forall|idx: int| 0 <= idx < n ==> 1 <= #[trigger] code@[idx] <= 100,
                    0 <= sum as int <= (j as int) * 100,
                    sum as int == Self::circular_sum(code@, n as int, n as int - abs_k as int, j as int),
                decreases abs_k - j,
            {
                proof {
                    Self::lemma_circular_sum_snoc(code@, n as int, n as int - abs_k as int, j as int);
                }
                sum = sum + code[(n - abs_k + j) % n];
                j = j + 1;
            }
            result.push(sum);
            let mut i: usize = 1;
            while i < n
                invariant
                    1 <= i <= n,
                    n == code@.len(),
                    1 <= n <= 100,
                    -(n as int - 1) <= (k as int),
                    k < 0,
                    abs_k as int == -(k as int),
                    forall|idx: int| 0 <= idx < n ==> 1 <= #[trigger] code@[idx] <= 100,
                    result@.len() == i,
                    0 <= sum as int <= (abs_k as int) * 100,
                    sum as int == Self::circular_sum(code@, n as int, (i as int - 1) + n as int - abs_k as int, abs_k as int),
                    forall|idx: int| 0 <= idx < i as int ==> (#[trigger] result@[idx]) as int == Self::decrypt_val(code@, n as int, k as int, idx),
                decreases n - i,
            {
                proof {
                    let start: int = i as int + n as int - abs_k as int - 1;
                    Self::lemma_circular_sum_shift(code@, n as int, start, abs_k as int);
                    Self::lemma_circular_sum_bounds(code@, n as int, start + 1, abs_k as int);
                    assert(start + abs_k as int == i as int + n as int - 1);
                    assert(1 <= code@[start % (n as int)] <= 100);
                    assert(1 <= code@[(start + abs_k as int) % (n as int)] <= 100);
                }
                sum = sum - code[(i + n - abs_k - 1) % n] + code[(i + n - 1) % n];
                result.push(sum);
                i = i + 1;
            }
        }
        result
    }
}

}
