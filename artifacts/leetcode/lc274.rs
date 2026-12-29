use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

proof fn lemma_count_at_least_bounds(s: Seq<i32>, t: i32)
    ensures
        0 <= Solution::count_at_least(s, t) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_at_least_bounds(s.subrange(1, s.len() as int), t);
    }
}

proof fn lemma_count_at_least_snoc(s: Seq<i32>, t: i32)
    requires
        s.len() > 0,
    ensures
        Solution::count_at_least(s, t) ==
            Solution::count_at_least(s.subrange(0, s.len() - 1), t)
                + (if s[s.len() - 1] >= t { 1int } else { 0int }),
    decreases s.len(),
{
    if s.len() == 1 {
        assert(s.subrange(1, 1) =~= Seq::<i32>::empty());
        assert(s.subrange(0, 0) =~= Seq::<i32>::empty());
    } else {
        let tail = s.subrange(1, s.len() as int);
        lemma_count_at_least_snoc(tail, t);
        let init = s.subrange(0, s.len() - 1);
        assert(init.subrange(1, init.len() as int) =~= tail.subrange(0, tail.len() - 1));
    }
}

impl Solution {
    pub open spec fn count_at_least(citations: Seq<i32>, threshold: i32) -> int 
        decreases citations.len()
    {
        if citations.len() == 0 {
            0
        } else {
            (if citations[0] >= threshold { 1 as int } else { 0 }) + 
            Self::count_at_least(citations.subrange(1, citations.len() as int), threshold)
        }
    }

    pub fn h_index(citations: Vec<i32>) -> (res: i32) 
        requires
            1 <= citations.len() <= 5_000, 
            forall |i: int| 0 <= i < citations.len() ==> 0 <= #[trigger] citations[i] <= 1_000,
        ensures 
            0 <= res <= citations.len(),
            Self::count_at_least(citations@, res) >= res,
            forall |h: int| res < h <= citations.len() + 1 ==> 
                #[trigger] Self::count_at_least(citations@, h as i32) < h,
    {
        let n = citations.len();

        proof {
            lemma_count_at_least_bounds(citations@, (n + 1) as i32);
        }

        let mut h: usize = n;
        while h > 0 
            invariant
                n == citations.len(),
                1 <= n <= 5_000,
                0 <= h <= n,
                forall |x: int| h < x <= n + 1 ==>
                    #[trigger] Self::count_at_least(citations@, x as i32) < x,
            decreases h,
        {
            let mut count: usize = 0;
            let mut j: usize = 0;
            
            while j < n 
                invariant
                    n == citations.len(),
                    1 <= n <= 5_000,
                    1 <= h <= n,
                    0 <= j <= n,
                    count <= j,
                    count as int == Self::count_at_least(citations@.subrange(0, j as int), h as i32),
                decreases n - j,
            {
                proof {
                    let sub_next = citations@.subrange(0, (j + 1) as int);
                    lemma_count_at_least_snoc(sub_next, h as i32);
                    assert(sub_next.subrange(0, j as int) =~= citations@.subrange(0, j as int));
                }
                if citations[j] >= h as i32 {
                    count = count + 1;
                } 
                
                j = j + 1;
            }

            proof {
                assert(citations@.subrange(0, n as int) =~= citations@);
            }

            if count >= h 
            {
                return h as i32;
            }
            
            h = h - 1;
        }

        proof {
            lemma_count_at_least_bounds(citations@, 0);
        }
        0
    }
}

}
