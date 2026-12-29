use vstd::prelude::*;

fn main() {}

verus! {

pub open spec fn is_co_growing(x: Seq<u32>, y: Seq<u32>, n: usize) -> bool {
    x.len() == n && y.len() == n &&
    forall|i: int| #![trigger x[i]] 0 <= i && i < n as int - 1 ==>
        (x[i] ^ y[i]) & (x[i + 1] ^ y[i + 1]) == (x[i] ^ y[i])
}

pub open spec fn lex_le_u32(a: Seq<u32>, b: Seq<u32>) -> bool {
    a.len() == b.len() && (
        a =~= b || exists|p: int|
            0 <= p < a.len()
            && a[p] < b[p]
            && forall|k: int| 0 <= k < p ==> a[k] == b[k]
    )
}

pub open spec fn y_valid(x: Seq<u32>, y: Seq<u32>, n: usize) -> bool {
    y.len() == n
    && (forall|i: int| 0 <= i < n as int ==> (y[i] as int) < 1073741824)
    && is_co_growing(x, y, n)
}

proof fn lemma_bv_step(old_z: u32, xi: u32)
    requires
        old_z < 1073741824u32,
        xi < 1073741824u32,
    ensures
        (old_z | xi) < 1073741824u32,
        ((old_z | xi) ^ xi) < 1073741824u32,
        (xi ^ ((old_z | xi) ^ xi)) == (old_z | xi),
        (old_z & (old_z | xi)) == old_z,
{
    assert((old_z | xi) < 1073741824u32) by (bit_vector)
        requires old_z < 1073741824u32, xi < 1073741824u32;
    assert(((old_z | xi) ^ xi) < 1073741824u32) by (bit_vector)
        requires old_z < 1073741824u32, xi < 1073741824u32;
    assert((xi ^ ((old_z | xi) ^ xi)) == (old_z | xi)) by (bit_vector);
    assert((old_z & (old_z | xi)) == old_z) by (bit_vector);
}

proof fn lemma_bv_init(x0: u32)
    ensures
        (x0 ^ x0) == 0u32,
        (x0 ^ 0u32) == x0,
{
    assert((x0 ^ x0) == 0u32) by (bit_vector);
    assert((x0 ^ 0u32) == x0) by (bit_vector);
}

proof fn lemma_bv_min(z_prev: u32, x_p: u32, alt_p: u32)
    requires
        (z_prev & (x_p ^ alt_p)) == z_prev,
    ensures
        ((z_prev | x_p) ^ x_p) <= alt_p,
{
    assert(((z_prev | x_p) ^ x_p) <= alt_p) by (bit_vector)
        requires (z_prev & (x_p ^ alt_p)) == z_prev;
}

proof fn lemma_first_diff(a: Seq<u32>, b: Seq<u32>, start: int) -> (p: int)
    requires
        a.len() == b.len(),
        0 <= start <= a.len(),
        forall|k: int| 0 <= k < start ==> a[k] == b[k],
        !(a =~= b),
    ensures
        start <= p < a.len(),
        a[p] != b[p],
        forall|k: int| 0 <= k < p ==> a[k] == b[k],
    decreases a.len() - start,
{
    if start == a.len() {
        assert(a =~= b);
        start
    } else if a[start] != b[start] {
        start
    } else {
        lemma_first_diff(a, b, start + 1)
    }
}

pub struct Solution;

impl Solution {
    pub fn co_growing(n: usize, x: Vec<u32>) -> (y: Vec<u32>)
        requires
            1 <= n && n <= 200000,
            x.len() == n,
            forall|i: int| 0 <= i && i < n ==> x@[i] < 1073741824,
        ensures
            y.len() == n,
            y_valid(x@, y@, n),
            forall|alt: Seq<u32>| y_valid(x@, alt, n) ==> lex_le_u32(y@, alt),
    {
        let mut y: Vec<u32> = Vec::new();
        let mut z: u32 = x[0];
        let y0 = z ^ x[0];
        proof {
            lemma_bv_init(x@[0]);
        }
        y.push(y0);
        let mut i: usize = 1;
        while i < n
            invariant
                1 <= i <= n,
                n <= 200000,
                x.len() == n,
                y.len() == i,
                forall|k: int| 0 <= k && k < n ==> x@[k] < 1073741824,
                z < 1073741824,
                z == (x@[i as int - 1] ^ y@[i as int - 1]),
                y@[0] == 0u32,
                forall|k: int| 0 <= k < i as int ==> (y@[k] as int) < 1073741824,
                forall|k: int| #![trigger x@[k]] 0 <= k < i as int - 1 ==>
                    (x@[k] ^ y@[k]) & (x@[k + 1] ^ y@[k + 1]) == (x@[k] ^ y@[k]),
                forall|k: int| #![trigger y@[k]] 1 <= k < i as int ==>
                    y@[k] == (((x@[k - 1] ^ y@[k - 1]) | x@[k]) ^ x@[k]),
            decreases n - i,
        {
            let old_z = z;
            z = z | x[i];
            let yi = z ^ x[i];
            proof {
                lemma_bv_step(old_z, x@[i as int]);
            }
            y.push(yi);
            i += 1;
        }
        proof {
            assert forall|alt: Seq<u32>| y_valid(x@, alt, n) implies lex_le_u32(y@, alt) by {
                if !(y@ =~= alt) {
                    let p = lemma_first_diff(y@, alt, 0);
                    if p == 0 {
                        assert(y@[0] < alt[0]);
                    } else {
                        assert(y@[p - 1] == alt[p - 1]);
                        assert((x@[p - 1] ^ alt[p - 1]) & (x@[p] ^ alt[p]) == (x@[p - 1] ^ alt[p - 1]));
                        let z_prev = x@[p - 1] ^ y@[p - 1];
                        assert(z_prev == (x@[p - 1] ^ alt[p - 1]));
                        lemma_bv_min(z_prev, x@[p], alt[p]);
                        assert(y@[p] == ((z_prev | x@[p]) ^ x@[p]));
                        assert(y@[p] < alt[p]);
                    }
                }
            };
        }
        y
    }
}

}
