use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn table_value(n: int, i: int, j: int) -> int
    decreases i + j,
{
    if i < 0 || j < 0 || i >= n || j >= n {
        0int
    } else if i == 0 || j == 0 {
        1int
    } else {
        table_value(n, i - 1, j) + table_value(n, i, j - 1)
    }
}

proof fn lemma_table_bound(n: int, i: int, j: int)
    requires
        1 <= n <= 10,
        0 <= i < n,
        0 <= j < n,
    ensures
        1 <= table_value(n, i, j) <= vstd::arithmetic::power2::pow2((i + j) as nat),
    decreases i + j,
{
    if i == 0 || j == 0 {
        vstd::arithmetic::power2::lemma_pow2_pos((i + j) as nat);
    } else {
        lemma_table_bound(n, i - 1, j);
        lemma_table_bound(n, i, j - 1);
        vstd::arithmetic::power2::lemma_pow2_unfold((i + j) as nat);
    }
}

impl Solution {
    pub fn max_in_table(n: u32) -> (result: u32)
        requires
            1 <= n <= 10,
        ensures
            result as int == table_value(n as int, (n - 1) as int, (n - 1) as int),
    {
        let nu: usize = n as usize;
        let mut row: Vec<u32> = Vec::new();
        let mut k: usize = 0;
        while k < nu
            invariant
                nu == n as usize,
                1 <= n <= 10,
                0 <= k <= nu,
                row.len() == k,
                forall|t: int| 0 <= t < k ==> row[t] as int == table_value(n as int, 0, t),
            decreases nu - k,
        {
            row.push(1u32);
            k = k + 1;
        }
        let mut i: usize = 1;
        while i < nu
            invariant
                nu == n as usize,
                1 <= n <= 10,
                1 <= i <= nu,
                row.len() == nu,
                forall|t: int| 0 <= t < nu ==> row[t] as int == table_value(n as int, (i - 1) as int, t),
            decreases nu - i,
        {
            let mut j: usize = 1;
            while j < nu
                invariant
                    nu == n as usize,
                    1 <= n <= 10,
                    1 <= i < nu,
                    1 <= j <= nu,
                    row.len() == nu,
                    forall|t: int| 0 <= t < j ==> row[t] as int == table_value(n as int, i as int, t),
                    forall|t: int| j <= t < nu ==> row[t] as int == table_value(n as int, (i - 1) as int, t),
                decreases nu - j,
            {
                proof {
                    lemma_table_bound(n as int, i as int, j as int);
                    if i + j < 18 {
                        vstd::arithmetic::power2::lemma_pow2_strictly_increases((i + j) as nat, 18);
                    }
                    vstd::arithmetic::power2::lemma2_to64();
                }
                let v: u32 = row[j] + row[j - 1];
                row.set(j, v);
                j = j + 1;
            }
            i = i + 1;
        }
        row[nu - 1]
    }
}

}
