use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

spec fn count_placed(s: Seq<i32>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        count_placed(s, k - 1) + if s[k - 1] as int == k { 1nat } else { 0nat }
    }
}

proof fn lemma_count_placed_bound(s: Seq<i32>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        count_placed(s, k) <= k as nat,
    decreases k,
{
    if k > 0 {
        lemma_count_placed_bound(s, k - 1);
    }
}

proof fn lemma_count_placed_swap(s: Seq<i32>, s2: Seq<i32>, i: int, j: int, k: int)
    requires
        0 <= k <= s.len(),
        s.len() == s2.len(),
        0 <= i < s.len(),
        0 <= j < s.len(),
        i != j,
        s[i] as int == j + 1,
        s[j] as int != j + 1,
        s2 == s.update(j, s[i]).update(i, s[j]),
    ensures
        count_placed(s2, k) >= count_placed(s, k) + if j < k { 1nat } else { 0nat },
    decreases k,
{
    if k > 0 {
        lemma_count_placed_swap(s, s2, i, j, k - 1);
        let p = k - 1;
        if p == j {
            assert(s2[j] as int == j + 1);
            assert(s[j] as int != j + 1);
        } else if p == i {
            assert(s[i] as int == j + 1 && s[i] as int != i + 1);
        } else {
            assert(s2[p] == s[p]);
        }
    }
}

impl Solution {
    pub open spec fn contains_value(nums: Seq<i32>, v: int) -> bool {
        exists|i: int| 0 <= i < nums.len() && nums[i] as int == v
    }

    pub fn first_missing_positive(nums: Vec<i32>) -> (result: i32)
        requires
            nums.len() >= 1,
            nums.len() <= 100_000,
        ensures
            result >= 1,
            !Self::contains_value(nums@, result as int),
            forall|v: int| 1 <= v < result as int ==> Self::contains_value(nums@, v),
    {
        let ghost orig: Seq<i32> = nums@;
        let n = nums.len();
        let mut arr = nums;
        let n_i32 = n as i32;
        let mut i: usize = 0;
        while i < n
            invariant
                orig == nums@,
                n == orig.len(),
                1 <= n <= 100_000,
                n_i32 == n as i32,
                arr.len() == n,
                0 <= i <= n,
                forall|v: int| Self::contains_value(arr@, v) <==> Self::contains_value(orig, v),
                forall|p: int| 0 <= p < i && 1 <= #[trigger] arr@[p] as int <= n ==> arr@[(arr@[p] as int) - 1] == arr@[p],
            decreases n - i,
        {
            while arr[i] >= 1 && arr[i] <= n_i32
                && arr[(arr[i] as usize) - 1] != arr[i]
                invariant
                    n == orig.len(),
                    1 <= n <= 100_000,
                    n_i32 == n as i32,
                    arr.len() == n,
                    0 <= i < n,
                    forall|v: int| Self::contains_value(arr@, v) <==> Self::contains_value(orig, v),
                    forall|p: int| 0 <= p < i && 1 <= #[trigger] arr@[p] as int <= n ==> arr@[(arr@[p] as int) - 1] == arr@[p],
                decreases n - count_placed(arr@, n as int),
            {
                let ghost prev = arr@;
                let j = (arr[i] as usize) - 1;
                let vi = arr[i];
                let vj = arr[j];
                arr.set(j, vi);
                arr.set(i, vj);
                proof {
                    lemma_count_placed_bound(prev, n as int);
                    lemma_count_placed_bound(arr@, n as int);
                    assert(arr@ == prev.update(j as int, prev[i as int]).update(i as int, prev[j as int]));
                    lemma_count_placed_swap(prev, arr@, i as int, j as int, n as int);
                    assert forall|v: int| Self::contains_value(arr@, v) <==> Self::contains_value(prev, v) by {
                        if Self::contains_value(arr@, v) {
                            let idx = choose|idx: int| 0 <= idx < arr@.len() && arr@[idx] as int == v;
                            if idx == i as int {
                                assert(prev[j as int] as int == v);
                            } else if idx == j as int {
                                assert(prev[i as int] as int == v);
                            } else {
                                assert(prev[idx] as int == v);
                            }
                        }
                        if Self::contains_value(prev, v) {
                            let idx = choose|idx: int| 0 <= idx < prev.len() && prev[idx] as int == v;
                            if idx == i as int {
                                assert(arr@[j as int] as int == v);
                            } else if idx == j as int {
                                assert(arr@[i as int] as int == v);
                            } else {
                                assert(arr@[idx] as int == v);
                            }
                        }
                    };
                    assert forall|p: int| 0 <= p < i && 1 <= #[trigger] arr@[p] as int <= n implies arr@[(arr@[p] as int) - 1] == arr@[p] by {
                        if p == j as int {
                            assert(arr@[j as int] as int == (j as int) + 1);
                        } else {
                            assert(arr@[p] == prev[p]);
                            let q = (prev[p] as int) - 1;
                            assert(prev[q] == prev[p]);
                            assert(q != j as int);
                            assert(q != i as int);
                            assert(arr@[q] == prev[q]);
                        }
                    };
                }
            }
            i += 1;
        }
        let mut k: usize = 0;
        while k < n
            invariant
                orig == nums@,
                n == orig.len(),
                1 <= n <= 100_000,
                arr.len() == n,
                0 <= k <= n,
                forall|v: int| Self::contains_value(arr@, v) <==> Self::contains_value(orig, v),
                forall|p: int| 0 <= p < n && 1 <= #[trigger] arr@[p] as int <= n ==> arr@[(arr@[p] as int) - 1] == arr@[p],
                forall|p: int| 0 <= p < k ==> arr@[p] as int == p + 1,
            decreases n - k,
        {
            if arr[k] != (k as i32) + 1 {
                proof {
                    if Self::contains_value(arr@, (k as int) + 1) {
                        let idx = choose|idx: int| 0 <= idx < arr@.len() && arr@[idx] as int == (k as int) + 1;
                        assert(arr@[(arr@[idx] as int) - 1] == arr@[idx]);
                        assert(false);
                    }
                    assert forall|v: int| 1 <= v < (k as int) + 1 implies Self::contains_value(orig, v) by {
                        assert(arr@[v - 1] as int == v);
                        assert(Self::contains_value(arr@, v));
                    };
                }
                return (k as i32) + 1;
            }
            k += 1;
        }
        proof {
            if Self::contains_value(arr@, (n as int) + 1) {
                let idx = choose|idx: int| 0 <= idx < arr@.len() && arr@[idx] as int == (n as int) + 1;
                assert(arr@[idx] as int == idx + 1);
                assert(false);
            }
            assert forall|v: int| 1 <= v < (n as int) + 1 implies Self::contains_value(orig, v) by {
                assert(arr@[v - 1] as int == v);
                assert(Self::contains_value(arr@, v));
            };
        }
        (n as i32) + 1
    }
}

}
