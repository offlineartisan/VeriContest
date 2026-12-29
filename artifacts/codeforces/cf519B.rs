use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn all_errors_valid(s: Seq<i64>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> 1 <= #[trigger] s[i] <= 1_000_000_000
}

pub open spec fn count_value(s: Seq<i64>, value: i64) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        (if s[0] == value { 1int } else { 0int }) + count_value(s.subrange(1, s.len() as int), value)
    }
}

pub open spec fn single_deletion(from: Seq<i64>, to: Seq<i64>, deleted: i64) -> bool {
    from.len() == to.len() + 1
        && forall|v: i64| #[trigger] count_value(from, v) == count_value(to, v) + if v == deleted { 1int } else { 0int }
}

spec fn seq_sum(s: Seq<i64>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0int
    } else {
        s[0] as int + seq_sum(s.subrange(1, s.len() as int))
    }
}

proof fn lemma_count_value_nonneg(s: Seq<i64>, v: i64)
    ensures
        count_value(s, v) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_value_nonneg(s.subrange(1, s.len() as int), v);
    }
}

proof fn lemma_find_element(s: Seq<i64>, v: i64) -> (idx: int)
    requires
        count_value(s, v) > 0,
    ensures
        0 <= idx < s.len(),
        s[idx] == v,
    decreases s.len(),
{
    if s[0] == v {
        0int
    } else {
        let sub_idx = lemma_find_element(s.subrange(1, s.len() as int), v);
        sub_idx + 1
    }
}

proof fn lemma_count_value_remove(s: Seq<i64>, idx: int, v: i64)
    requires
        0 <= idx < s.len(),
    ensures
        count_value(s, v) == count_value(s.remove(idx), v) + if s[idx] == v { 1int } else { 0int },
    decreases idx,
{
    if idx == 0 {
        assert(s.remove(0) =~= s.subrange(1, s.len() as int));
    } else {
        let tail = s.subrange(1, s.len() as int);
        lemma_count_value_remove(tail, idx - 1, v);
        assert(s.remove(idx).len() == s.len() - 1);
        assert(s.remove(idx)[0] == s[0]);
        assert(s.remove(idx).subrange(1, s.remove(idx).len() as int) =~= tail.remove(idx - 1));
    }
}

proof fn lemma_seq_sum_remove(s: Seq<i64>, idx: int)
    requires
        0 <= idx < s.len(),
    ensures
        seq_sum(s) == seq_sum(s.remove(idx)) + s[idx] as int,
    decreases idx,
{
    if idx == 0 {
        assert(s.remove(0) =~= s.subrange(1, s.len() as int));
    } else {
        let tail = s.subrange(1, s.len() as int);
        lemma_seq_sum_remove(tail, idx - 1);
        assert(s.remove(idx).len() == s.len() - 1);
        assert(s.remove(idx)[0] == s[0]);
        assert(s.remove(idx).subrange(1, s.remove(idx).len() as int) =~= tail.remove(idx - 1));
    }
}

proof fn lemma_single_deletion_sum(from: Seq<i64>, to: Seq<i64>, deleted: i64)
    requires
        single_deletion(from, to, deleted),
    ensures
        seq_sum(from) == seq_sum(to) + deleted as int,
    decreases to.len(),
{
    if to.len() == 0 {
        assert(from.len() == 1);
        let x = from[0];
        assert(from.subrange(1, 1).len() == 0);
        assert(count_value(from.subrange(1, 1), x) == 0);
        assert(seq_sum(from.subrange(1, 1)) == 0);
        assert(count_value(from, x) == 1);
        assert(count_value(to, x) == 0);
        assert(x == deleted);
    } else {
        let x = to[0];
        let to_tail = to.subrange(1, to.len() as int);
        lemma_count_value_nonneg(to_tail, x);
        assert(count_value(to, x) >= 1);
        assert(count_value(from, x) >= 1);
        let idx = lemma_find_element(from, x);
        let from_rem = from.remove(idx);
        assert forall|v: i64| #[trigger] count_value(from_rem, v) == count_value(to_tail, v) + if v == deleted { 1int } else { 0int } by {
            lemma_count_value_remove(from, idx, v);
            assert(count_value(from, v) == count_value(to, v) + if v == deleted { 1int } else { 0int });
        }
        assert(single_deletion(from_rem, to_tail, deleted));
        lemma_single_deletion_sum(from_rem, to_tail, deleted);
        lemma_seq_sum_remove(from, idx);
    }
}

proof fn lemma_seq_sum_take_step(s: Seq<i64>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        seq_sum(s.take(i + 1)) == seq_sum(s.take(i)) + s[i] as int,
{
    let t = s.take(i + 1);
    lemma_seq_sum_remove(t, i);
    assert(t.remove(i) =~= s.take(i));
}

impl Solution {
    pub fn find_compilation_errors(first: Vec<i64>, second: Vec<i64>, third: Vec<i64>) -> (result: (i64, i64))
        requires
            3 <= first.len() <= 100_000,
            all_errors_valid(first@),
            all_errors_valid(second@),
            all_errors_valid(third@),
            exists|x: i64| single_deletion(first@, second@, x),
            exists|y: i64| single_deletion(second@, third@, y),
        ensures
            single_deletion(first@, second@, result.0),
            single_deletion(second@, third@, result.1),
    {
        let ghost del1 = choose|x: i64| single_deletion(first@, second@, x);
        let ghost del2 = choose|y: i64| single_deletion(second@, third@, y);

        let mut sum_first: i64 = 0;
        let mut i: usize = 0;
        while i < first.len()
            invariant
                3 <= first.len() <= 100_000,
                all_errors_valid(first@),
                0 <= i <= first.len(),
                0 <= sum_first <= (i as i64) * 1_000_000_000,
                sum_first as int == seq_sum(first@.take(i as int)),
            decreases first.len() - i,
        {
            proof {
                lemma_seq_sum_take_step(first@, i as int);
            }
            sum_first = sum_first + first[i];
            i = i + 1;
        }

        let mut sum_second: i64 = 0;
        let mut j: usize = 0;
        while j < second.len()
            invariant
                second.len() == first.len() - 1,
                3 <= first.len() <= 100_000,
                all_errors_valid(second@),
                0 <= j <= second.len(),
                0 <= sum_second <= (j as i64) * 1_000_000_000,
                sum_second as int == seq_sum(second@.take(j as int)),
            decreases second.len() - j,
        {
            proof {
                lemma_seq_sum_take_step(second@, j as int);
            }
            sum_second = sum_second + second[j];
            j = j + 1;
        }

        let mut sum_third: i64 = 0;
        let mut k: usize = 0;
        while k < third.len()
            invariant
                third.len() == second.len() - 1,
                second.len() == first.len() - 1,
                3 <= first.len() <= 100_000,
                all_errors_valid(third@),
                0 <= k <= third.len(),
                0 <= sum_third <= (k as i64) * 1_000_000_000,
                sum_third as int == seq_sum(third@.take(k as int)),
            decreases third.len() - k,
        {
            proof {
                lemma_seq_sum_take_step(third@, k as int);
            }
            sum_third = sum_third + third[k];
            k = k + 1;
        }

        proof {
            assert(first@.take(first.len() as int) =~= first@);
            assert(second@.take(second.len() as int) =~= second@);
            assert(third@.take(third.len() as int) =~= third@);
            lemma_single_deletion_sum(first@, second@, del1);
            lemma_single_deletion_sum(second@, third@, del2);
        }

        let deleted_first = sum_first - sum_second;
        let deleted_second = sum_second - sum_third;
        (deleted_first, deleted_second)
    }
}

}
