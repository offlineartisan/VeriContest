use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn is_inc_subseq_ending_at(nums: Seq<i32>, s: Seq<int>, end_idx: int) -> bool {
    &&& s.len() >= 1
    &&& 0 <= end_idx < nums.len()
    &&& s[s.len() - 1] == end_idx
    &&& (forall |k: int| 0 <= k < s.len() ==> 0 <= (#[trigger] s[k]) < nums.len())
    &&& (forall |k: int| 0 <= k < s.len() - 1 ==> (#[trigger] s[k]) < s[k + 1] && nums[s[k]] < nums[s[k + 1]])
}

pub open spec fn is_dec_subseq_starting_at(nums: Seq<i32>, s: Seq<int>, start_idx: int) -> bool {
    &&& s.len() >= 1
    &&& 0 <= start_idx < nums.len()
    &&& s[0] == start_idx
    &&& (forall |k: int| 0 <= k < s.len() ==> 0 <= (#[trigger] s[k]) < nums.len())
    &&& (forall |k: int| 0 <= k < s.len() - 1 ==> (#[trigger] s[k]) < s[k + 1] && nums[s[k]] > nums[s[k + 1]])
}

pub open spec fn has_inc_witness(nums: Seq<i32>, p: int, len: int) -> bool {
    exists |s: Seq<int>| #[trigger] is_inc_subseq_ending_at(nums, s, p) && s.len() == len
}

pub open spec fn has_dec_witness(nums: Seq<i32>, p: int, len: int) -> bool {
    exists |s: Seq<int>| #[trigger] is_dec_subseq_starting_at(nums, s, p) && s.len() == len
}

proof fn lemma_inc_subseq_upper(nums: Seq<i32>, s: Seq<int>, end_idx: int)
    requires
        is_inc_subseq_ending_at(nums, s, end_idx),
    ensures
        forall |k: int| 0 <= k < s.len() ==> s[k] <= end_idx - (s.len() - 1 - k),
        s.len() <= end_idx + 1,
    decreases s.len(),
{
    if s.len() > 1 {
        let prefix = s.subrange(0, s.len() - 1);
        let prev_end = s[s.len() - 2];
        assert(prev_end < end_idx);
        assert(is_inc_subseq_ending_at(nums, prefix, prev_end)) by {
            assert forall |k: int| 0 <= k < prefix.len() - 1 implies
                (#[trigger] prefix[k]) < prefix[k + 1] && nums[prefix[k]] < nums[prefix[k + 1]] by {
                assert(prefix[k] == s[k]);
                assert(prefix[k + 1] == s[k + 1]);
            }
        }
        lemma_inc_subseq_upper(nums, prefix, prev_end);
        assert forall |k: int| 0 <= k < s.len() implies s[k] <= end_idx - (s.len() - 1 - k) by {
            if k < s.len() - 1 {
                assert(prefix[k] == s[k]);
            }
        }
    }
}

proof fn lemma_dec_subseq_upper(nums: Seq<i32>, s: Seq<int>, start_idx: int)
    requires
        is_dec_subseq_starting_at(nums, s, start_idx),
    ensures
        forall |k: int| 0 <= k < s.len() ==> s[k] >= start_idx + k,
        s.len() <= nums.len() - start_idx,
    decreases s.len(),
{
    if s.len() > 1 {
        let suffix = s.subrange(1, s.len() as int);
        let next_start = s[1];
        assert(start_idx < next_start);
        assert(is_dec_subseq_starting_at(nums, suffix, next_start)) by {
            assert forall |k: int| 0 <= k < suffix.len() - 1 implies
                (#[trigger] suffix[k]) < suffix[k + 1] && nums[suffix[k]] > nums[suffix[k + 1]] by {
                assert(suffix[k] == s[k + 1]);
                assert(suffix[k + 1] == s[k + 2]);
            }
        }
        lemma_dec_subseq_upper(nums, suffix, next_start);
        assert forall |k: int| 0 <= k < s.len() implies s[k] >= start_idx + k by {
            if k > 0 {
                assert(suffix[k - 1] == s[k]);
            }
        }
    }
}

proof fn lemma_combine_mountain(nums: Seq<i32>, s_inc: Seq<int>, s_dec: Seq<int>, mid: int)
    requires
        is_inc_subseq_ending_at(nums, s_inc, mid),
        is_dec_subseq_starting_at(nums, s_dec, mid),
        s_inc.len() >= 2,
        s_dec.len() >= 2,
    ensures
        exists |indices: Seq<int>, peak: int|
            Solution::is_mountain_subseq(nums, indices, peak)
            && indices.len() == s_inc.len() + s_dec.len() - 1,
{
    let tail = s_dec.subrange(1, s_dec.len() as int);
    let indices = s_inc + tail;
    let peak = s_inc.len() - 1;
    assert(indices.len() == s_inc.len() + s_dec.len() - 1);
    assert forall |k: int| 0 <= k < indices.len() implies 0 <= (#[trigger] indices[k]) < nums.len() by {
        if k < s_inc.len() {
            assert(indices[k] == s_inc[k]);
        } else {
            assert(indices[k] == s_dec[k - peak]);
        }
    }
    assert forall |k: int| 0 <= k < peak implies
        indices[k] < indices[k + 1] && (#[trigger] nums[indices[k]]) < nums[indices[k + 1]] by {
        assert(indices[k] == s_inc[k]);
        assert(indices[k + 1] == s_inc[k + 1]);
        assert(s_inc[k] < s_inc[k + 1] && nums[s_inc[k]] < nums[s_inc[k + 1]]);
    }
    assert forall |k: int| peak <= k < indices.len() - 1 implies
        indices[k] < indices[k + 1] && (#[trigger] nums[indices[k]]) > nums[indices[k + 1]] by {
        let j = k - peak;
        if k == peak {
            assert(indices[k] == s_inc[peak]);
            assert(indices[k] == mid);
            assert(s_dec[0] == mid);
            assert(indices[k + 1] == s_dec[1]);
            assert(s_dec[0] < s_dec[1] && nums[s_dec[0]] > nums[s_dec[1]]);
        } else {
            assert(indices[k] == s_dec[j]);
            assert(indices[k + 1] == s_dec[j + 1]);
            assert(s_dec[j] < s_dec[j + 1] && nums[s_dec[j]] > nums[s_dec[j + 1]]);
        }
    }
    assert(Solution::is_mountain_subseq(nums, indices, peak));
}

proof fn lemma_split_mountain(nums: Seq<i32>, indices: Seq<int>, peak: int)
    requires
        Solution::is_mountain_subseq(nums, indices, peak),
    ensures
        is_inc_subseq_ending_at(nums, indices.subrange(0, peak + 1), indices[peak]),
        is_dec_subseq_starting_at(nums, indices.subrange(peak, indices.len() as int), indices[peak]),
{
    let s_inc = indices.subrange(0, peak + 1);
    let s_dec = indices.subrange(peak, indices.len() as int);
    assert forall |k: int| 0 <= k < s_inc.len() - 1 implies
        (#[trigger] s_inc[k]) < s_inc[k + 1] && nums[s_inc[k]] < nums[s_inc[k + 1]] by {
        assert(s_inc[k] == indices[k]);
        assert(s_inc[k + 1] == indices[k + 1]);
        assert(nums[indices[k]] < nums[indices[k + 1]]);
    }
    assert forall |k: int| 0 <= k < s_dec.len() - 1 implies
        (#[trigger] s_dec[k]) < s_dec[k + 1] && nums[s_dec[k]] > nums[s_dec[k + 1]] by {
        assert(s_dec[k] == indices[peak + k]);
        assert(s_dec[k + 1] == indices[peak + k + 1]);
        assert(nums[indices[peak + k]] > nums[indices[peak + k + 1]]);
    }
}

impl Solution {
    pub open spec fn is_mountain_subseq(nums: Seq<i32>, indices: Seq<int>, peak: int) -> bool {
        &&& indices.len() >= 3
        &&& 0 < peak < indices.len() - 1
        &&& (forall |k: int| 0 <= k < indices.len() ==> 0 <= (#[trigger] indices[k]) < nums.len())
        &&& (forall |k: int| 0 <= k < peak ==>
            indices[k] < indices[k + 1] && (#[trigger] nums[indices[k]]) < nums[indices[k + 1]])
        &&& (forall |k: int| peak <= k < indices.len() - 1 ==>
            indices[k] < indices[k + 1] && (#[trigger] nums[indices[k]]) > nums[indices[k + 1]])
    }

    pub fn minimum_mountain_removals(nums: Vec<i32>) -> (result: i32)
        requires
            3 <= nums.len() <= 1000,
            forall |i: int| 0 <= i < nums.len() ==> 1 <= #[trigger] nums[i] <= 1_000_000_000i32,
            exists |a: int, b: int, c: int| 0 <= a < b < c < nums.len() as int
                && nums[a] < nums[b] && nums[b] > nums[c],
        ensures
            result >= 0,
            exists |indices: Seq<int>, peak: int| Self::is_mountain_subseq(nums@, indices, peak)
                && indices.len() == nums.len() - result as int,
            forall |indices: Seq<int>, peak: int| Self::is_mountain_subseq(nums@, indices, peak)
                ==> indices.len() <= nums.len() - result as int,
    {
        let n = nums.len();

        let mut lis: Vec<i32> = Vec::new();
        let mut idx: usize = 0;
        while idx < n
            invariant
                n == nums.len(),
                3 <= n <= 1000,
                0 <= idx <= n,
                lis.len() == idx,
                forall |p: int| 0 <= p < idx ==> lis[p] == 1,
            decreases n - idx,
        {
            lis.push(1i32);
            idx = idx + 1;
        }

        proof {
            assert forall |p: int| 0 <= p < n implies has_inc_witness(nums@, p, (#[trigger] lis[p]) as int) by {
                let s = seq![p];
                assert(is_inc_subseq_ending_at(nums@, s, p));
            }
            assert forall |s: Seq<int>| #[trigger] is_inc_subseq_ending_at(nums@, s, 0) implies s.len() <= lis[0] as int by {
                lemma_inc_subseq_upper(nums@, s, 0);
            }
        }

        let mut i: usize = 1;
        while i < n
            invariant
                n == nums.len(),
                3 <= n <= 1000,
                1 <= i <= n,
                lis.len() == n,
                forall |p: int| 0 <= p < n ==> 1 <= lis[p] && lis[p] <= p + 1,
                forall |p: int| 0 <= p < n ==> has_inc_witness(nums@, p, (#[trigger] lis[p]) as int),
                forall |p: int, s: Seq<int>| 0 <= p < i && #[trigger] is_inc_subseq_ending_at(nums@, s, p)
                    ==> s.len() <= lis[p] as int,
            decreases n - i,
        {
            let mut j: usize = 0;
            while j < i
                invariant
                    n == nums.len(),
                    3 <= n <= 1000,
                    1 <= i < n,
                    0 <= j <= i,
                    lis.len() == n,
                    forall |p: int| 0 <= p < n ==> 1 <= lis[p] && lis[p] <= p + 1,
                    forall |p: int| 0 <= p < n ==> has_inc_witness(nums@, p, (#[trigger] lis[p]) as int),
                    forall |p: int, s: Seq<int>| 0 <= p < i && #[trigger] is_inc_subseq_ending_at(nums@, s, p)
                        ==> s.len() <= lis[p] as int,
                    forall |s: Seq<int>| #[trigger] is_inc_subseq_ending_at(nums@, s, i as int)
                        && (s.len() == 1 || s[s.len() - 2] < j as int)
                        ==> s.len() <= lis[i as int] as int,
                decreases i - j,
            {
                if nums[j] < nums[i] {
                    if lis[j] + 1 > lis[i] {
                        let ghost old_lis = lis@;
                        let ghost sj = choose |s: Seq<int>| is_inc_subseq_ending_at(nums@, s, j as int) && s.len() == old_lis[j as int] as int;
                        lis.set(i, lis[j] + 1);
                        proof {
                            let si = sj.push(i as int);
                            assert(is_inc_subseq_ending_at(nums@, si, i as int)) by {
                                assert(si[si.len() - 1] == i as int);
                                assert forall |t: int| 0 <= t < si.len() - 1 implies
                                    (#[trigger] si[t]) < si[t + 1] && nums[si[t]] < nums[si[t + 1]] by {
                                    if t < sj.len() - 1 {
                                        assert(si[t] == sj[t]);
                                        assert(si[t + 1] == sj[t + 1]);
                                    } else {
                                        assert(si[t] == sj[sj.len() - 1]);
                                        assert(si[t] == j as int);
                                        assert(si[t + 1] == i as int);
                                    }
                                }
                            }
                            assert(si.len() == lis[i as int] as int);
                            assert(has_inc_witness(nums@, i as int, lis[i as int] as int));
                        }
                    }
                }
                proof {
                    assert forall |s: Seq<int>| #[trigger] is_inc_subseq_ending_at(nums@, s, i as int)
                        && (s.len() == 1 || s[s.len() - 2] < (j + 1) as int)
                        implies s.len() <= lis[i as int] as int by {
                        if s.len() >= 2 && s[s.len() - 2] == j as int {
                            let prefix = s.subrange(0, s.len() - 1);
                            assert(is_inc_subseq_ending_at(nums@, prefix, j as int)) by {
                                assert forall |t: int| 0 <= t < prefix.len() - 1 implies
                                    (#[trigger] prefix[t]) < prefix[t + 1] && nums[prefix[t]] < nums[prefix[t + 1]] by {
                                    assert(prefix[t] == s[t]);
                                    assert(prefix[t + 1] == s[t + 1]);
                                }
                            }
                            assert(nums[j as int] < nums[i as int]);
                            assert(prefix.len() <= lis[j as int] as int);
                            assert(lis[j as int] + 1 <= lis[i as int]);
                        }
                    }
                }
                j = j + 1;
            }
            proof {
                assert forall |s: Seq<int>| #[trigger] is_inc_subseq_ending_at(nums@, s, i as int)
                    implies s.len() <= lis[i as int] as int by {
                    if s.len() >= 2 {
                        assert(s[s.len() - 2] < s[s.len() - 1]);
                        assert(s[s.len() - 2] < i as int);
                    }
                }
            }
            i = i + 1;
        }

        let mut lds: Vec<i32> = Vec::new();
        idx = 0;
        while idx < n
            invariant
                n == nums.len(),
                3 <= n <= 1000,
                0 <= idx <= n,
                lds.len() == idx,
                forall |p: int| 0 <= p < idx ==> lds[p] == 1,
            decreases n - idx,
        {
            lds.push(1i32);
            idx = idx + 1;
        }

        proof {
            assert forall |p: int| 0 <= p < n implies has_dec_witness(nums@, p, (#[trigger] lds[p]) as int) by {
                let s = seq![p];
                assert(is_dec_subseq_starting_at(nums@, s, p));
            }
            assert forall |s: Seq<int>| #[trigger] is_dec_subseq_starting_at(nums@, s, (n - 1) as int) implies s.len() <= lds[(n - 1) as int] as int by {
                lemma_dec_subseq_upper(nums@, s, (n - 1) as int);
            }
        }

        let mut k: usize = 1;
        while k < n
            invariant
                n == nums.len(),
                3 <= n <= 1000,
                1 <= k <= n,
                lds.len() == n,
                forall |p: int| 0 <= p < n ==> 1 <= lds[p] && lds[p] <= n - p,
                forall |p: int| 0 <= p < n ==> has_dec_witness(nums@, p, (#[trigger] lds[p]) as int),
                forall |p: int, s: Seq<int>| (n - k) as int <= p < n && #[trigger] is_dec_subseq_starting_at(nums@, s, p)
                    ==> s.len() <= lds[p] as int,
            decreases n - k,
        {
            let i_idx: usize = n - 1 - k;
            let mut j: usize = i_idx + 1;
            while j < n
                invariant
                    n == nums.len(),
                    3 <= n <= 1000,
                    1 <= k < n,
                    i_idx == n - 1 - k,
                    i_idx + 1 <= j <= n,
                    lds.len() == n,
                    forall |p: int| 0 <= p < n ==> 1 <= lds[p] && lds[p] <= n - p,
                    forall |p: int| 0 <= p < n ==> has_dec_witness(nums@, p, (#[trigger] lds[p]) as int),
                    forall |p: int, s: Seq<int>| (n - k) as int <= p < n && #[trigger] is_dec_subseq_starting_at(nums@, s, p)
                        ==> s.len() <= lds[p] as int,
                    forall |s: Seq<int>| #[trigger] is_dec_subseq_starting_at(nums@, s, i_idx as int)
                        && (s.len() == 1 || s[1] < j as int)
                        ==> s.len() <= lds[i_idx as int] as int,
                decreases n - j,
            {
                if nums[j] < nums[i_idx] {
                    if lds[j] + 1 > lds[i_idx] {
                        let ghost old_lds = lds@;
                        let ghost sj = choose |s: Seq<int>| is_dec_subseq_starting_at(nums@, s, j as int) && s.len() == old_lds[j as int] as int;
                        lds.set(i_idx, lds[j] + 1);
                        proof {
                            let si = seq![i_idx as int] + sj;
                            assert(is_dec_subseq_starting_at(nums@, si, i_idx as int)) by {
                                assert(si[0] == i_idx as int);
                                assert forall |t: int| 0 <= t < si.len() - 1 implies
                                    (#[trigger] si[t]) < si[t + 1] && nums[si[t]] > nums[si[t + 1]] by {
                                    if t == 0 {
                                        assert(si[0] == i_idx as int);
                                        assert(si[1] == sj[0]);
                                        assert(si[1] == j as int);
                                    } else {
                                        assert(si[t] == sj[t - 1]);
                                        assert(si[t + 1] == sj[t]);
                                    }
                                }
                            }
                            assert(si.len() == lds[i_idx as int] as int);
                            assert(has_dec_witness(nums@, i_idx as int, lds[i_idx as int] as int));
                        }
                    }
                }
                proof {
                    assert forall |s: Seq<int>| #[trigger] is_dec_subseq_starting_at(nums@, s, i_idx as int)
                        && (s.len() == 1 || s[1] < (j + 1) as int)
                        implies s.len() <= lds[i_idx as int] as int by {
                        if s.len() >= 2 && s[1] == j as int {
                            let suffix = s.subrange(1, s.len() as int);
                            assert(is_dec_subseq_starting_at(nums@, suffix, j as int)) by {
                                assert forall |t: int| 0 <= t < suffix.len() - 1 implies
                                    (#[trigger] suffix[t]) < suffix[t + 1] && nums[suffix[t]] > nums[suffix[t + 1]] by {
                                    assert(suffix[t] == s[t + 1]);
                                    assert(suffix[t + 1] == s[t + 2]);
                                }
                            }
                            assert(nums[j as int] < nums[i_idx as int]);
                            assert(suffix.len() <= lds[j as int] as int);
                            assert(lds[j as int] + 1 <= lds[i_idx as int]);
                        }
                    }
                }
                j = j + 1;
            }
            proof {
                assert forall |s: Seq<int>| #[trigger] is_dec_subseq_starting_at(nums@, s, i_idx as int)
                    implies s.len() <= lds[i_idx as int] as int by {
                    if s.len() >= 2 {
                        assert(s[1] < n);
                    }
                }
            }
            k = k + 1;
        }

        let mut result: i32 = n as i32;
        let mut i2: usize = 0;
        while i2 < n
            invariant
                n == nums.len(),
                3 <= n <= 1000,
                0 <= i2 <= n,
                lis.len() == n,
                lds.len() == n,
                forall |p: int| 0 <= p < n ==> 1 <= lis[p] && lis[p] <= p + 1,
                forall |p: int| 0 <= p < n ==> 1 <= lds[p] && lds[p] <= n - p,
                forall |p: int| 0 <= p < n ==> has_inc_witness(nums@, p, (#[trigger] lis[p]) as int),
                forall |p: int| 0 <= p < n ==> has_dec_witness(nums@, p, (#[trigger] lds[p]) as int),
                forall |p: int, s: Seq<int>| 0 <= p < n && #[trigger] is_inc_subseq_ending_at(nums@, s, p)
                    ==> s.len() <= lis[p] as int,
                forall |p: int, s: Seq<int>| 0 <= p < n && #[trigger] is_dec_subseq_starting_at(nums@, s, p)
                    ==> s.len() <= lds[p] as int,
                0 <= result <= n as i32,
                result < n as i32 ==> exists |indices: Seq<int>, peak: int|
                    Self::is_mountain_subseq(nums@, indices, peak)
                    && indices.len() == n - result as int,
                forall |p: int| 0 <= p < i2 && lis[p] > 1 && lds[p] > 1
                    ==> lis[p] + lds[p] - 1 <= n - result as int,
            decreases n - i2,
        {
            if lis[i2] > 1 && lds[i2] > 1 {
                let mountain_len: i32 = lis[i2] + lds[i2] - 1;
                let removals: i32 = n as i32 - mountain_len;
                if removals < result {
                    proof {
                        assert(has_inc_witness(nums@, i2 as int, lis[i2 as int] as int));
                        assert(has_dec_witness(nums@, i2 as int, lds[i2 as int] as int));
                        let s_inc = choose |s: Seq<int>| is_inc_subseq_ending_at(nums@, s, i2 as int) && s.len() == lis[i2 as int] as int;
                        let s_dec = choose |s: Seq<int>| is_dec_subseq_starting_at(nums@, s, i2 as int) && s.len() == lds[i2 as int] as int;
                        lemma_combine_mountain(nums@, s_inc, s_dec, i2 as int);
                    }
                    result = removals;
                }
            }
            i2 = i2 + 1;
        }

        proof {
            let (a, b, c) = choose |a: int, b: int, c: int|
                0 <= a < b < c < n as int && nums[a] < nums[b] && nums[b] > nums[c];
            let s_inc_0 = seq![a, b];
            let s_dec_0 = seq![b, c];
            assert(is_inc_subseq_ending_at(nums@, s_inc_0, b));
            assert(is_dec_subseq_starting_at(nums@, s_dec_0, b));
            assert(lis[b] >= 2 && lds[b] >= 2);
            assert(result < n as i32);

            assert forall |indices: Seq<int>, peak: int|
                Self::is_mountain_subseq(nums@, indices, peak)
                implies indices.len() <= nums.len() - result as int by {
                lemma_split_mountain(nums@, indices, peak);
                let p = indices[peak];
                let s_inc = indices.subrange(0, peak + 1);
                let s_dec = indices.subrange(peak, indices.len() as int);
                assert(s_inc.len() <= lis[p] as int);
                assert(s_dec.len() <= lds[p] as int);
                assert(lis[p] > 1 && lds[p] > 1);
                assert(lis[p] + lds[p] - 1 <= n - result as int);
            }
        }

        result
    }
}

}
