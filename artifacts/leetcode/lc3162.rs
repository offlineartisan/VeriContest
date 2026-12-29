use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn inner_count(nums1: Seq<i32>, nums2: Seq<i32>, k: int, i: int, j: int) -> int
        decreases nums2.len() - j,
    {
        if j >= nums2.len() {
            0
        } else {
            (if nums1[i] as int % (nums2[j] as int * k) == 0 { 1int } else { 0int })
                + Self::inner_count(nums1, nums2, k, i, j + 1)
        }
    }

    pub open spec fn good_pair_count(nums1: Seq<i32>, nums2: Seq<i32>, k: int, i: int) -> int
        decreases nums1.len() - i,
    {
        if i >= nums1.len() {
            0
        } else {
            Self::inner_count(nums1, nums2, k, i, 0) + Self::good_pair_count(nums1, nums2, k, i + 1)
        }
    }

    pub fn number_of_pairs(nums1: Vec<i32>, nums2: Vec<i32>, k: i32) -> (res: i32)
        requires
            1 <= nums1.len() <= 50,
            1 <= nums2.len() <= 50,
            forall|i: int| 0 <= i < nums1.len() ==> 1 <= #[trigger] nums1[i] <= 50,
            forall|j: int| 0 <= j < nums2.len() ==> 1 <= #[trigger] nums2[j] <= 50,
            1 <= k <= 50,
        ensures
            res as int == Self::good_pair_count(nums1@, nums2@, k as int, 0),
            0 <= res <= nums1.len() * nums2.len(),
    {
        let mut count: i32 = 0;
        let n = nums1.len();
        let m = nums2.len();
        for i in 0..n
            invariant
                n == nums1.len(),
                m == nums2.len(),
                1 <= n <= 50,
                1 <= m <= 50,
                1 <= k <= 50,
                forall|idx: int| 0 <= idx < n ==> 1 <= #[trigger] nums1[idx] <= 50,
                forall|idx: int| 0 <= idx < m ==> 1 <= #[trigger] nums2[idx] <= 50,
                0 <= count <= i * m,
                count as int + Self::good_pair_count(nums1@, nums2@, k as int, i as int)
                    == Self::good_pair_count(nums1@, nums2@, k as int, 0),
        {
            let mut inner: i32 = 0;
            for j in 0..m
                invariant
                    n == nums1.len(),
                    m == nums2.len(),
                    1 <= n <= 50,
                    1 <= m <= 50,
                    1 <= k <= 50,
                    0 <= i < n,
                    forall|idx: int| 0 <= idx < n ==> 1 <= #[trigger] nums1[idx] <= 50,
                    forall|idx: int| 0 <= idx < m ==> 1 <= #[trigger] nums2[idx] <= 50,
                    0 <= inner <= j,
                    inner as int + Self::inner_count(nums1@, nums2@, k as int, i as int, j as int)
                        == Self::inner_count(nums1@, nums2@, k as int, i as int, 0),
            {
                assert(1 <= (nums2[j as int] as int) * (k as int) <= 2500) by (nonlinear_arith)
                    requires
                        1 <= nums2[j as int] <= 50,
                        1 <= k <= 50;
                if nums1[i] % (nums2[j] * k) == 0 {
                    inner += 1;
                }
            }
            assert(0 <= (i as int) * (m as int) + (m as int) == (i as int + 1) * (m as int) && (i as int + 1) * (m as int) <= 2500) by (nonlinear_arith)
                requires
                    0 <= i < n,
                    1 <= n <= 50,
                    1 <= m <= 50;
            count += inner;
        }
        count
    }
}

}
