use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn spec_prefix_count(s: Seq<i32>, i: int, v: int) -> int
    decreases i,
{
    if i <= 0 {
        0int
    } else {
        spec_prefix_count(s, i - 1, v) + if s[i - 1] as int == v {
            1int
        } else {
            0int
        }
    }
}

pub open spec fn spec_has_duplicate(s: Seq<i32>) -> bool {
    exists|vv: int|
        #![trigger spec_prefix_count(s, s.len() as int, vv)]
        0 <= vv && vv <= 100 && spec_prefix_count(s, s.len() as int, vv) >= 2
}

pub open spec fn spec_min_ops_answer(s: Seq<i32>) -> int {
    let n = s.len() as int;
    let z = spec_prefix_count(s, n, 0);
    if z > 0 {
        n - z
    } else if spec_has_duplicate(s) {
        n
    } else {
        n + 1
    }
}

impl Solution {
    pub fn min_ops_to_all_zero(a: Vec<i32>) -> (res: i32)
        requires
            2 <= a.len() <= 100,
            forall|t: int|
                #![trigger a[t]]
                0 <= t < a.len() ==> 0 <= (a[t] as int) <= 100,
        ensures
            (res as int) == spec_min_ops_answer(a@),
    {
        let n = a.len();
        let mut cnt: Vec<i32> = Vec::new();
        let mut t = 0usize;
        while t < 101
            invariant
                0 <= t <= 101,
                cnt.len() == t,
                forall|k: int| 0 <= k < t ==> cnt@[k] == 0,
            decreases 101 - t,
        {
            cnt.push(0i32);
            t = t + 1;
        }
        let mut i = 0usize;
        while i < n
            invariant
                0 <= i <= n,
                n == a.len(),
                2 <= n <= 100,
                cnt.len() == 101,
                forall|k: int| #![trigger a[k]] 0 <= k < a.len() ==> 0 <= (a[k] as int) <= 100,
                forall|v: int| 0 <= v <= 100 ==> cnt@[v] as int == spec_prefix_count(a@, i as int, v)
                    && 0 <= cnt@[v] <= i as i32,
            decreases n - i,
        {
            let x = a[i] as usize;
            let prev = cnt[x];
            cnt.set(x, prev + 1);
            i = i + 1;
        }
        let zc = cnt[0];
        if zc > 0 {
            return n as i32 - zc;
        }
        let mut v = 0usize;
        let mut dup = false;
        while v < 101
            invariant
                0 <= v <= 101,
                cnt.len() == 101,
                n == a.len(),
                2 <= n <= 100,
                forall|u: int| 0 <= u <= 100 ==> cnt@[u] as int == spec_prefix_count(a@, n as int, u),
                dup <==> exists|vv: int|
                    #![trigger spec_prefix_count(a@, n as int, vv)]
                    0 <= vv && vv < v as int && spec_prefix_count(a@, n as int, vv) >= 2,
            decreases 101 - v,
        {
            if cnt[v] >= 2 {
                dup = true;
            }
            v = v + 1;
        }
        if dup {
            return n as i32;
        }
        (n as i32) + 1
    }
}

}
