use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn is_sorted(s: Seq<i32>) -> bool {
    forall |i: int, j: int| 0 <= i < j < s.len() ==> s[i] < s[j]
}

pub open spec fn max_of(a: int, b: int) -> int {
    if a >= b { a } else { b }
}

pub open spec fn min_of(a: int, b: int) -> int {
    if a <= b { a } else { b }
}

pub open spec fn same_multiset(left: Seq<i32>, right: Seq<i32>) -> bool {
    left.len() == right.len() && left.to_multiset() =~= right.to_multiset()
}

pub open spec fn compute_max_moves(s: Seq<i32>) -> int {
    let n = s.len() as int;
    max_of(
        (s[n - 1] as int) - (s[1] as int) - n + 2,
        (s[n - 2] as int) - (s[0] as int) - n + 2,
    )
}

pub open spec fn left_bound(s: Seq<i32>, j: int, start: int) -> int
    decreases j - start + 1
{
    if start > j {
        j
    } else if (s[j] as int) - (s[start] as int) < (s.len() as int) {
        start
    } else {
        left_bound(s, j, start + 1)
    }
}

pub open spec fn cost_at(s: Seq<i32>, j: int) -> int {
    let n = s.len() as int;
    let i = left_bound(s, j, 0);
    let count = j - i + 1;
    if count == n - 1 && (s[j] as int) - (s[i] as int) == n - 2 {
        2int
    } else {
        n - count
    }
}

pub open spec fn min_cost(s: Seq<i32>, j: int) -> int
    decreases j + 1
{
    if j < 0 {
        s.len() as int
    } else {
        min_of(cost_at(s, j), min_cost(s, j - 1))
    }
}

proof fn lemma_update_multiset(s: Seq<i32>, idx: int, v: i32)
    requires
        0 <= idx < s.len(),
    ensures
        s.update(idx, v).to_multiset() =~= s.to_multiset().remove(s[idx]).insert(v),
    decreases s.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    assert(s =~= s.drop_last().push(s.last()));
    if idx == s.len() - 1 {
        assert(s.update(idx, v) =~= s.drop_last().push(v));
        assert(s.to_multiset() =~= s.drop_last().to_multiset().insert(s.last()));
        assert(s.update(idx, v).to_multiset() =~= s.drop_last().to_multiset().insert(v));
    } else {
        assert(s.update(idx, v) =~= s.drop_last().update(idx, v).push(s.last()));
        lemma_update_multiset(s.drop_last(), idx, v);
        assert(s.to_multiset() =~= s.drop_last().to_multiset().insert(s.last()));
        assert(s.update(idx, v).to_multiset() =~= s.drop_last().update(idx, v).to_multiset().insert(s.last()));
    }
}

proof fn lemma_swap_multiset(s: Seq<i32>, i: int, j: int)
    requires
        0 <= i < s.len(),
        0 <= j < s.len(),
    ensures
        s.update(i, s[j]).update(j, s[i]).to_multiset() =~= s.to_multiset(),
{
    let s1 = s.update(i, s[j]);
    let s2 = s1.update(j, s[i]);
    lemma_update_multiset(s, i, s[j]);
    lemma_update_multiset(s1, j, s[i]);
    if i == j {
        assert(s2 =~= s);
    } else {
        assert(s1[j] == s[j]);
        assert(s2.to_multiset() =~= s.to_multiset().remove(s[i]).insert(s[j]).remove(s[j]).insert(s[i]));
        assert(s.to_multiset().count(s[i]) >= 1) by {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            s.to_multiset_ensures();
        };
    }
}

proof fn lemma_left_bound_shift(s: Seq<i32>, j: int, a: int, b: int)
    requires
        0 <= a <= b <= j < s.len(),
        forall |k: int| a <= k < b ==> (s[j] as int) - (s[k] as int) >= (s.len() as int),
    ensures
        left_bound(s, j, a) == left_bound(s, j, b),
    decreases b - a,
{
    if a < b {
        assert((s[j] as int) - (s[a] as int) >= (s.len() as int));
        lemma_left_bound_shift(s, j, a + 1, b);
    }
}

impl Solution {
    pub fn num_moves_stones_ii(stones: Vec<i32>) -> (result: Vec<i32>)
        requires
            stones@.len() >= 3,
            stones@.len() <= 10000,
            forall |i: int, j: int| 0 <= i < j < stones@.len() ==>
                stones@[i] != stones@[j],
            forall |i: int| 0 <= i < stones@.len() ==>
                1 <= #[trigger] stones[i] <= 1_000_000_000i32,
        ensures
            result@.len() == 2,
            exists |sorted_s: Seq<i32>|
                is_sorted(sorted_s)
                && same_multiset(sorted_s, stones@)
                && result[0] as int == min_cost(sorted_s, sorted_s.len() as int - 1)
                && result[1] as int == compute_max_moves(sorted_s),
    {
        let ghost orig = stones@;
        let mut stones = stones;
        let n = stones.len();

        let mut si: usize = 1;
        while si < n
            invariant
                1 <= si <= n,
                n == stones.len(),
                n == orig.len(),
                3 <= n <= 10000,
                same_multiset(stones@, orig),
                forall |a: int, b: int| 0 <= a < b < n ==> stones[a] != stones[b],
                forall |k: int| 0 <= k < n ==> 1 <= #[trigger] stones[k] <= 1_000_000_000i32,
                forall |a: int, b: int| 0 <= a < b < si ==> stones[a] < stones[b],
            decreases n - si,
        {
            let mut sj: usize = si;
            while sj > 0 && stones[sj - 1] > stones[sj]
                invariant
                    0 <= sj <= si < n,
                    n == stones.len(),
                    n == orig.len(),
                    3 <= n <= 10000,
                    same_multiset(stones@, orig),
                    forall |a: int, b: int| 0 <= a < b < n ==> stones[a] != stones[b],
                    forall |k: int| 0 <= k < n ==> 1 <= #[trigger] stones[k] <= 1_000_000_000i32,
                    forall |a: int, b: int| 0 <= a < b <= si && a != sj && b != sj ==> stones[a] < stones[b],
                    forall |b: int| sj < b <= si ==> stones[sj as int] < stones[b],
                decreases sj,
            {
                let ghost before_swap = stones@;
                let tmp = stones[sj];
                stones.set(sj, stones[sj - 1]);
                stones.set(sj - 1, tmp);
                proof {
                    assert(stones@ =~= before_swap.update(sj as int, before_swap[sj - 1]).update(sj - 1, before_swap[sj as int]));
                    lemma_swap_multiset(before_swap, sj as int, sj - 1);
                }
                sj = sj - 1;
            }
            proof {
                assert forall |a: int, b: int| 0 <= a < b <= si implies stones[a] < stones[b] by {
                    if a == sj as int {
                        assert(stones[a] < stones[b]);
                    } else if b == sj as int {
                        if a < sj - 1 {
                            assert(stones[a] < stones[sj - 1]);
                        }
                        assert(stones[sj - 1] <= stones[sj as int]);
                        assert(stones[sj - 1] != stones[sj as int]);
                    }
                };
            }
            si = si + 1;
        }

        proof {
            assert(is_sorted(stones@));
        }

        let max_left = stones[n - 1] - stones[1] - n as i32 + 2;
        let max_right = stones[n - 2] - stones[0] - n as i32 + 2;
        let max_moves = if max_left >= max_right { max_left } else { max_right };

        let mut min_moves: i32 = n as i32;
        let mut i: usize = 0;
        let mut j: usize = 0;

        while j < n
            invariant
                0 <= i <= j <= n,
                n == stones.len(),
                3 <= n <= 10000,
                is_sorted(stones@),
                forall |k: int| 0 <= k < n ==> 1 <= #[trigger] stones[k] <= 1_000_000_000i32,
                j < n ==> forall |k: int| 0 <= k < i ==> (stones[j as int] as int) - (#[trigger] stones[k] as int) >= n as int,
                min_moves as int == min_cost(stones@, (j as int) - 1),
                0 <= min_moves <= n as i32,
            decreases n - j,
        {
            while stones[j] - stones[i] >= n as i32
                invariant
                    0 <= i <= j < n,
                    n == stones.len(),
                    3 <= n <= 10000,
                    is_sorted(stones@),
                    forall |k: int| 0 <= k < n ==> 1 <= #[trigger] stones[k] <= 1_000_000_000i32,
                    forall |k: int| 0 <= k < i ==> (stones[j as int] as int) - (#[trigger] stones[k] as int) >= n as int,
                decreases j - i,
            {
                i = i + 1;
            }
            proof {
                lemma_left_bound_shift(stones@, j as int, 0, i as int);
                assert(left_bound(stones@, j as int, i as int) == i as int);
                assert(left_bound(stones@, j as int, 0) == i as int);
            }
            let count = (j - i + 1) as i32;
            if count == n as i32 - 1 && stones[j] - stones[i] == n as i32 - 2 {
                if 2 < min_moves {
                    min_moves = 2;
                }
            } else {
                let cost = n as i32 - count;
                if cost < min_moves {
                    min_moves = cost;
                }
            }
            proof {
                if j + 1 < n {
                    assert forall |k: int| 0 <= k < i implies (stones[(j + 1) as int] as int) - (#[trigger] stones[k] as int) >= n as int by {
                        assert(stones[j as int] < stones[(j + 1) as int]);
                    };
                }
            }
            j = j + 1;
        }

        let mut result = Vec::new();
        result.push(min_moves);
        result.push(max_moves);
        proof {
            assert(is_sorted(stones@)
                && same_multiset(stones@, orig)
                && result[0] as int == min_cost(stones@, stones@.len() as int - 1)
                && result[1] as int == compute_max_moves(stones@));
        }
        result
    }
}

}
