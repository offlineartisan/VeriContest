use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub fn get_common(nums1: Vec<i32>, nums2: Vec<i32>) -> (res: i32)
        requires
            1 <= nums1.len() <= 100_000,
            1 <= nums2.len() <= 100_000,
            forall |i: int| 0 <= i < nums1.len() ==> 1 <= #[trigger] nums1[i] <= 1_000_000_000,
            forall |i: int| 0 <= i < nums2.len() ==> 1 <= #[trigger] nums2[i] <= 1_000_000_000,
            forall |i: int, j: int| 0 <= i < j < nums1.len() ==> nums1[i] <= nums1[j],
            forall |i: int, j: int| 0 <= i < j < nums2.len() ==> nums2[i] <= nums2[j],
        ensures
            res == -1 <==> forall |x: i32| #[trigger] nums1@.contains(x) ==> !nums2@.contains(x),
            res != -1 ==> nums1@.contains(res) && nums2@.contains(res),
            res != -1 ==> forall |x: i32| nums1@.contains(x) && nums2@.contains(x) ==> res <= x,
    {
        let n1 = nums1.len();
        let n2 = nums2.len();
        let mut i: usize = 0;
        let mut j: usize = 0;

        while i < n1 && j < n2
            invariant
                n1 == nums1.len(),
                n2 == nums2.len(),
                0 <= i <= n1,
                0 <= j <= n2,
                forall |k: int| 0 <= k < n1 ==> 1 <= #[trigger] nums1[k] <= 1_000_000_000,
                forall |a: int, b: int| 0 <= a < b < n1 ==> nums1[a] <= nums1[b],
                forall |a: int, b: int| 0 <= a < b < n2 ==> nums2[a] <= nums2[b],
                forall |a: int, b: int| 0 <= a < i && 0 <= b < n2 ==> nums1[a] != nums2[b],
                forall |a: int, b: int| 0 <= a < n1 && 0 <= b < j ==> nums1[a] != nums2[b],
            decreases (n1 - i) + (n2 - j),
        {
            if nums1[i] == nums2[j] {
                proof {
                    let r = nums1[i as int];
                    assert(nums1@[i as int] == r);
                    assert(nums2@[j as int] == r);
                    assert(nums1@.contains(r));
                    assert(nums2@.contains(r));
                    assert forall |x: i32| nums1@.contains(x) && nums2@.contains(x) implies r <= x by {
                        let a = choose |a: int| 0 <= a < n1 && nums1@[a] == x;
                        let b = choose |b: int| 0 <= b < n2 && nums2@[b] == x;
                        assert(a >= i as int);
                        if a > i as int {
                            assert(nums1[i as int] <= nums1[a]);
                        }
                    }
                }
                return nums1[i];
            } else if nums1[i] < nums2[j] {
                proof {
                    assert forall |b: int| 0 <= b < n2 implies nums1[i as int] != nums2[b] by {
                        if b >= j as int {
                            if b > j as int {
                                assert(nums2[j as int] <= nums2[b]);
                            }
                            assert(nums1[i as int] < nums2[b]);
                        }
                    }
                }
                i = i + 1;
            } else {
                proof {
                    assert forall |a: int| 0 <= a < n1 implies nums1[a] != nums2[j as int] by {
                        if a >= i as int {
                            if a > i as int {
                                assert(nums1[i as int] <= nums1[a]);
                            }
                            assert(nums2[j as int] < nums1[a]);
                        }
                    }
                }
                j = j + 1;
            }
        }

        proof {
            assert forall |x: i32| #[trigger] nums1@.contains(x) implies !nums2@.contains(x) by {
                if nums2@.contains(x) {
                    let a = choose |a: int| 0 <= a < n1 && nums1@[a] == x;
                    let b = choose |b: int| 0 <= b < n2 && nums2@[b] == x;
                    assert(nums1[a] != nums2[b]);
                }
            }
        }
        -1
    }
}

}
