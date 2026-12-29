use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn max_diag_val(nums: Seq<Vec<i32>>, i: int) -> int
        decreases nums.len() - i
    {
        if i >= nums.len() {
            0int
        } else {
            let d = i + nums[i].len() - 1;
            let rest = Self::max_diag_val(nums, i + 1);
            if d > rest { d } else { rest }
        }
    }

    pub open spec fn diag_seg(nums: Seq<Vec<i32>>, d: int, hi: int, lo: int) -> Seq<i32>
        decreases (if hi >= lo && hi >= 0 { hi - lo + 1 } else { 0 }) as nat
    {
        if hi < lo || hi < 0 {
            Seq::<i32>::empty()
        } else {
            let j = d - hi;
            let head = if hi < nums.len() && 0 <= j && j < nums[hi].len() {
                seq![nums[hi][j]]
            } else {
                Seq::<i32>::empty()
            };
            head + Self::diag_seg(nums, d, hi - 1, lo)
        }
    }

    pub open spec fn total_len(nums: Seq<Vec<i32>>, i: int) -> int
        decreases i
    {
        if i <= 0 { 0int } else { Self::total_len(nums, i - 1) + nums[i - 1].len() as int }
    }

    pub open spec fn diag_order(nums: Seq<Vec<i32>>, max_d: int) -> Seq<i32>
        decreases (if max_d >= 0 { max_d + 1 } else { 0 }) as nat
    {
        if max_d < 0 {
            Seq::<i32>::empty()
        } else {
            let m = nums.len() as int;
            let start_i = if max_d < m { max_d } else { m - 1 };
            Self::diag_order(nums, max_d - 1) + Self::diag_seg(nums, max_d, start_i, 0)
        }
    }

    proof fn lemma_max_diag_val_props(nums: Seq<Vec<i32>>, i: int)
        requires
            0 <= i <= nums.len(),
            nums.len() <= 100000,
            forall |r: int| 0 <= r < nums.len() ==> 1 <= (#[trigger] nums[r]).len() <= 100000,
        ensures
            0 <= Self::max_diag_val(nums, i) <= 200000,
            forall |r: int| i <= r < nums.len() ==> r + (#[trigger] nums[r]).len() - 1 <= Self::max_diag_val(nums, i),
        decreases nums.len() - i,
    {
        if i < nums.len() {
            Self::lemma_max_diag_val_props(nums, i + 1);
        }
    }

    proof fn lemma_diag_seg_trim_hi(nums: Seq<Vec<i32>>, d: int, hi: int)
        requires
            0 <= d,
            hi >= if d < nums.len() { d } else { nums.len() as int - 1 },
        ensures
            Self::diag_seg(nums, d, hi, 0)
                == Self::diag_seg(nums, d, if d < nums.len() { d } else { nums.len() as int - 1 }, 0),
        decreases (if hi >= 0 { hi + 1 } else { 0 }) as nat,
    {
        let start_i = if d < nums.len() { d } else { nums.len() as int - 1 };
        if hi > start_i {
            Self::lemma_diag_seg_trim_hi(nums, d, hi - 1);
            assert(Self::diag_seg(nums, d, hi, 0) =~= Self::diag_seg(nums, d, hi - 1, 0));
        }
    }

    proof fn lemma_diag_seg_subrange(nums: Seq<Vec<i32>>, k: int, d: int, hi: int)
        requires
            0 <= k <= nums.len(),
            hi < k,
        ensures
            Self::diag_seg(nums.subrange(0, k), d, hi, 0) == Self::diag_seg(nums, d, hi, 0),
        decreases (if hi >= 0 { hi + 1 } else { 0 }) as nat,
    {
        if hi >= 0 {
            Self::lemma_diag_seg_subrange(nums, k, d, hi - 1);
            assert(nums.subrange(0, k)[hi] == nums[hi]);
        }
    }

    proof fn lemma_diag_order_empty(k: int)
        ensures
            Self::diag_order(Seq::<Vec<i32>>::empty(), k).len() == 0,
        decreases (if k >= 0 { k + 1 } else { 0 }) as nat,
    {
        if k >= 0 {
            Self::lemma_diag_order_empty(k - 1);
            assert(Self::diag_seg(Seq::<Vec<i32>>::empty(), k, -1, 0).len() == 0);
        }
    }

    proof fn lemma_diag_order_add_row(nums: Seq<Vec<i32>>, i: int, k: int)
        requires
            0 <= i < nums.len(),
            k >= -1,
        ensures
            Self::diag_order(nums.subrange(0, i + 1), k).len()
                - Self::diag_order(nums.subrange(0, i), k).len()
                == if k < i { 0int } else if k < i + nums[i].len() { k - i + 1 } else { nums[i].len() as int },
        decreases (if k >= 0 { k + 1 } else { 0 }) as nat,
    {
        if k >= 0 {
            Self::lemma_diag_order_add_row(nums, i, k - 1);
            let sub1 = nums.subrange(0, i + 1);
            let sub0 = nums.subrange(0, i);
            let s1 = if k < i + 1 { k } else { i };
            let s0 = if k < i { k } else { i - 1 };
            Self::lemma_diag_seg_trim_hi(sub1, k, i);
            Self::lemma_diag_seg_trim_hi(sub0, k, i - 1);
            Self::lemma_diag_seg_subrange(nums, i + 1, k, i - 1);
            Self::lemma_diag_seg_subrange(nums, i, k, i - 1);
            assert(Self::diag_seg(sub1, k, s1, 0) == Self::diag_seg(sub1, k, i, 0));
            assert(Self::diag_seg(sub0, k, s0, 0) == Self::diag_seg(sub0, k, i - 1, 0));
            assert(Self::diag_seg(sub1, k, i - 1, 0) == Self::diag_seg(sub0, k, i - 1, 0));
            assert(sub1[i] == nums[i]);
        }
    }

    proof fn lemma_diag_order_len_le_total(nums: Seq<Vec<i32>>, i: int, k: int)
        requires
            0 <= i <= nums.len(),
            k >= -1,
        ensures
            Self::diag_order(nums.subrange(0, i), k).len() <= Self::total_len(nums, i),
        decreases i,
    {
        if i == 0 {
            assert(nums.subrange(0, 0) =~= Seq::<Vec<i32>>::empty());
            Self::lemma_diag_order_empty(k);
        } else {
            Self::lemma_diag_order_len_le_total(nums, i - 1, k);
            Self::lemma_diag_order_add_row(nums, i - 1, k);
        }
    }

    proof fn lemma_diag_order_len_mono(nums: Seq<Vec<i32>>, d1: int, d2: int)
        requires
            -1 <= d1 <= d2,
        ensures
            Self::diag_order(nums, d1).len() <= Self::diag_order(nums, d2).len(),
        decreases d2 - d1,
    {
        if d1 < d2 {
            Self::lemma_diag_order_len_mono(nums, d1, d2 - 1);
        }
    }

    proof fn lemma_diag_seg_len_mono(nums: Seq<Vec<i32>>, d: int, hi1: int, hi2: int)
        requires
            hi1 <= hi2,
        ensures
            Self::diag_seg(nums, d, hi1, 0).len() <= Self::diag_seg(nums, d, hi2, 0).len(),
        decreases (if hi2 >= hi1 { hi2 - hi1 } else { 0 }) as nat,
    {
        if hi1 < hi2 {
            Self::lemma_diag_seg_len_mono(nums, d, hi1, hi2 - 1);
        }
    }

    proof fn lemma_reconstruct_diag_order(nums: Seq<Vec<i32>>, result: Seq<i32>, offset: Seq<usize>, k: int)
        requires
            -1 <= k,
            k + 1 < offset.len(),
            forall |d: int| 0 <= d <= k + 1 ==> #[trigger] offset[d] as int == Self::diag_order(nums, d - 1).len(),
            offset[k + 1] <= result.len(),
            forall |d: int| 0 <= d <= k ==>
                result.subrange(offset[d] as int, offset[d + 1] as int)
                    == #[trigger] Self::diag_seg(nums, d, nums.len() as int - 1, 0),
        ensures
            result.subrange(0, offset[k + 1] as int) == Self::diag_order(nums, k),
        decreases (if k >= 0 { k + 1 } else { 0 }) as nat,
    {
        if k < 0 {
            assert(offset[0] == 0);
            assert(result.subrange(0, 0) =~= Seq::<i32>::empty());
        } else {
            Self::lemma_diag_order_len_mono(nums, k - 1, k);
            assert(offset[k] <= offset[k + 1]);
            Self::lemma_reconstruct_diag_order(nums, result, offset, k - 1);
            Self::lemma_diag_seg_trim_hi(nums, k, nums.len() as int - 1);
            let s_k = Self::diag_seg(nums, k, nums.len() as int - 1, 0);
            assert(result.subrange(offset[k] as int, offset[k + 1] as int) == s_k);
            assert(result.subrange(0, offset[k + 1] as int)
                =~= result.subrange(0, offset[k] as int) + result.subrange(offset[k] as int, offset[k + 1] as int));
        }
    }

    pub fn find_diagonal_order(nums: Vec<Vec<i32>>) -> (result: Vec<i32>)
        requires
            1 <= nums@.len() <= 100000,
            forall |i: int| 0 <= i < nums@.len() ==>
                1 <= (#[trigger] nums@[i]).len() <= 100000,
            forall |i: int, j: int| 0 <= i < nums@.len() && 0 <= j < nums@[i].len() ==>
                1 <= (#[trigger] nums@[i][j]) <= 100000,
            1 <= Self::total_len(nums@, nums@.len() as int) <= 100000,
        ensures
            result@ == Self::diag_order(nums@, Self::max_diag_val(nums@, 0)),
    {
        let m = nums.len();

        let mut max_d: usize = 0;
        let mut i: usize = m;
        while i > 0
            invariant
                m == nums@.len(),
                1 <= m <= 100000,
                forall |r: int| 0 <= r < nums@.len() ==> 1 <= (#[trigger] nums@[r]).len() <= 100000,
                0 <= i <= m,
                max_d as int == Self::max_diag_val(nums@, i as int),
            decreases i,
        {
            i = i - 1;
            let d = i + nums[i].len() - 1;
            if d > max_d {
                max_d = d;
            }
        }

        proof {
            Self::lemma_max_diag_val_props(nums@, 0);
        }

        let mut count: Vec<usize> = Vec::new();
        let mut k: usize = 0;
        while k <= max_d
            invariant
                0 <= max_d <= 200000,
                0 <= k <= max_d + 1,
                count.len() == k,
                forall |d: int| 0 <= d < k ==> #[trigger] count[d] == 0,
            decreases max_d + 1 - k,
        {
            count.push(0);
            k = k + 1;
        }

        let mut i2: usize = 0;
        while i2 < m
            invariant
                m == nums@.len(),
                1 <= m <= 100000,
                forall |r: int| 0 <= r < nums@.len() ==> 1 <= (#[trigger] nums@[r]).len() <= 100000,
                0 <= max_d <= 200000,
                forall |r: int| 0 <= r < nums@.len() ==> r + (#[trigger] nums@[r]).len() - 1 <= max_d,
                count.len() == max_d + 1,
                0 <= i2 <= m,
                forall |d: int| 0 <= d <= max_d ==>
                    #[trigger] count[d] as int == Self::diag_seg(nums@, d, i2 as int - 1, 0).len(),
                forall |d: int| 0 <= d <= max_d ==> #[trigger] count[d] <= i2,
            decreases m - i2,
        {
            let row_len = nums[i2].len();
            let mut j: usize = 0;
            while j < row_len
                invariant
                    m == nums@.len(),
                    1 <= m <= 100000,
                    forall |r: int| 0 <= r < nums@.len() ==> 1 <= (#[trigger] nums@[r]).len() <= 100000,
                    0 <= max_d <= 200000,
                    forall |r: int| 0 <= r < nums@.len() ==> r + (#[trigger] nums@[r]).len() - 1 <= max_d,
                    count.len() == max_d + 1,
                    0 <= i2 < m,
                    row_len == nums@[i2 as int].len(),
                    0 <= j <= row_len,
                    forall |d: int| 0 <= d <= max_d ==>
                        #[trigger] count[d] as int == if i2 as int <= d < i2 as int + j as int {
                            Self::diag_seg(nums@, d, i2 as int, 0).len()
                        } else {
                            Self::diag_seg(nums@, d, i2 as int - 1, 0).len()
                        },
                    forall |d: int| 0 <= d <= max_d ==>
                        #[trigger] count[d] <= if i2 as int <= d < i2 as int + j as int { i2 + 1 } else { i2 as int },
                decreases row_len - j,
            {
                let d = i2 + j;
                proof {
                    assert(d <= i2 + row_len - 1);
                    assert(i2 + nums@[i2 as int].len() - 1 <= max_d);
                    assert(Self::diag_seg(nums@, d as int, i2 as int, 0).len()
                        == 1 + Self::diag_seg(nums@, d as int, i2 as int - 1, 0).len());
                }
                count[d] = count[d] + 1;
                j = j + 1;
            }
            proof {
                assert forall |d: int| 0 <= d <= max_d implies
                    #[trigger] count[d] as int == Self::diag_seg(nums@, d, i2 as int, 0).len() by {
                    if !(i2 as int <= d < i2 as int + row_len as int) {
                        assert(Self::diag_seg(nums@, d, i2 as int, 0)
                            =~= Self::diag_seg(nums@, d, i2 as int - 1, 0));
                    }
                };
            }
            i2 = i2 + 1;
        }

        proof {
            assert forall |d: int| 0 <= d <= max_d implies
                #[trigger] count[d] as int
                    == Self::diag_seg(nums@, d, if d < m as int { d } else { m as int - 1 }, 0).len() by {
                Self::lemma_diag_seg_trim_hi(nums@, d, m as int - 1);
            };
        }

        let mut offset: Vec<usize> = Vec::new();
        offset.push(0);
        let mut k2: usize = 0;
        while k2 <= max_d
            invariant
                m == nums@.len(),
                1 <= m <= 100000,
                1 <= Self::total_len(nums@, m as int) <= 100000,
                0 <= max_d <= 200000,
                count.len() == max_d + 1,
                forall |d: int| 0 <= d <= max_d ==>
                    #[trigger] count[d] as int
                        == Self::diag_seg(nums@, d, if d < m as int { d } else { m as int - 1 }, 0).len(),
                0 <= k2 <= max_d + 1,
                offset.len() == k2 + 1,
                forall |d: int| 0 <= d <= k2 ==>
                    #[trigger] offset[d] as int == Self::diag_order(nums@, d - 1).len(),
                forall |d: int| 0 <= d <= k2 ==> #[trigger] offset[d] <= 100000,
            decreases max_d + 1 - k2,
        {
            proof {
                assert(nums@.subrange(0, m as int) =~= nums@);
                Self::lemma_diag_order_len_le_total(nums@, m as int, k2 as int);
                assert(Self::diag_order(nums@, k2 as int).len()
                    == Self::diag_order(nums@, k2 as int - 1).len()
                        + Self::diag_seg(nums@, k2 as int, if (k2 as int) < m as int { k2 as int } else { m as int - 1 }, 0).len());
            }
            let next = offset[k2] + count[k2];
            offset.push(next);
            k2 = k2 + 1;
        }

        let total = offset[max_d + 1];

        let mut result: Vec<i32> = Vec::new();
        let mut z: usize = 0;
        while z < total
            invariant
                0 <= total <= 100000,
                0 <= z <= total,
                result.len() == z,
            decreases total - z,
        {
            result.push(0);
            z = z + 1;
        }

        let mut cursor: Vec<usize> = Vec::new();
        let mut k3: usize = 0;
        while k3 <= max_d
            invariant
                0 <= max_d <= 200000,
                offset.len() == max_d + 2,
                0 <= k3 <= max_d + 1,
                cursor.len() == k3,
                forall |d: int| 0 <= d < k3 ==> #[trigger] cursor[d] == offset[d + 1],
            decreases max_d + 1 - k3,
        {
            cursor.push(offset[k3 + 1]);
            k3 = k3 + 1;
        }

        proof {
            assert forall |d: int| 0 <= d <= max_d + 1 implies #[trigger] offset[d] <= total by {
                Self::lemma_diag_order_len_mono(nums@, d - 1, max_d as int);
            };
            assert forall |d: int| 0 <= d <= max_d implies
                offset[d] <= #[trigger] cursor[d] <= offset[d + 1]
                && result@.subrange(cursor[d] as int, offset[d + 1] as int)
                    == Self::diag_seg(nums@, d, -1, 0) by {
                Self::lemma_diag_order_len_mono(nums@, d - 1, d);
                assert(offset[d + 1] <= total);
                assert(result@.subrange(cursor[d] as int, offset[d + 1] as int)
                    =~= Self::diag_seg(nums@, d, -1, 0));
            };
        }

        let mut i3: usize = 0;
        while i3 < m
            invariant
                m == nums@.len(),
                1 <= m <= 100000,
                forall |r: int| 0 <= r < nums@.len() ==> 1 <= (#[trigger] nums@[r]).len() <= 100000,
                0 <= max_d <= 200000,
                forall |r: int| 0 <= r < nums@.len() ==> r + (#[trigger] nums@[r]).len() - 1 <= max_d,
                offset.len() == max_d + 2,
                result.len() == total,
                total == offset[max_d as int + 1],
                forall |d: int| 0 <= d <= max_d + 1 ==>
                    #[trigger] offset[d] as int == Self::diag_order(nums@, d - 1).len(),
                forall |d: int| 0 <= d <= max_d + 1 ==> #[trigger] offset[d] <= total,
                cursor.len() == max_d + 1,
                0 <= i3 <= m,
                forall |d: int| 0 <= d <= max_d ==>
                    offset[d] <= #[trigger] cursor[d] <= offset[d + 1],
                forall |d: int| 0 <= d <= max_d ==>
                    offset[d + 1] - #[trigger] cursor[d] == Self::diag_seg(nums@, d, i3 as int - 1, 0).len(),
                forall |d: int| 0 <= d <= max_d ==>
                    result@.subrange(#[trigger] cursor[d] as int, offset[d + 1] as int)
                        == Self::diag_seg(nums@, d, i3 as int - 1, 0),
            decreases m - i3,
        {
            let row_len3 = nums[i3].len();
            let mut j3: usize = 0;
            while j3 < row_len3
                invariant
                    m == nums@.len(),
                    1 <= m <= 100000,
                    forall |r: int| 0 <= r < nums@.len() ==> 1 <= (#[trigger] nums@[r]).len() <= 100000,
                    0 <= max_d <= 200000,
                    forall |r: int| 0 <= r < nums@.len() ==> r + (#[trigger] nums@[r]).len() - 1 <= max_d,
                    offset.len() == max_d + 2,
                    result.len() == total,
                    total == offset[max_d as int + 1],
                    forall |d: int| 0 <= d <= max_d + 1 ==>
                        #[trigger] offset[d] as int == Self::diag_order(nums@, d - 1).len(),
                    forall |d: int| 0 <= d <= max_d + 1 ==> #[trigger] offset[d] <= total,
                    cursor.len() == max_d + 1,
                    0 <= i3 < m,
                    row_len3 == nums@[i3 as int].len(),
                    0 <= j3 <= row_len3,
                    forall |d: int| 0 <= d <= max_d ==>
                        offset[d] <= #[trigger] cursor[d] <= offset[d + 1],
                    forall |d: int| 0 <= d <= max_d ==>
                        offset[d + 1] - #[trigger] cursor[d] == if i3 as int <= d < i3 as int + j3 as int {
                            Self::diag_seg(nums@, d, i3 as int, 0).len()
                        } else {
                            Self::diag_seg(nums@, d, i3 as int - 1, 0).len()
                        },
                    forall |d: int| 0 <= d <= max_d ==>
                        result@.subrange(#[trigger] cursor[d] as int, offset[d + 1] as int)
                            == if i3 as int <= d < i3 as int + j3 as int {
                                Self::diag_seg(nums@, d, i3 as int, 0)
                            } else {
                                Self::diag_seg(nums@, d, i3 as int - 1, 0)
                            },
                decreases row_len3 - j3,
            {
                let d = i3 + j3;
                proof {
                    assert(i3 + nums@[i3 as int].len() - 1 <= max_d);
                    assert(d <= max_d);
                    Self::lemma_diag_seg_trim_hi(nums@, d as int, m as int - 1);
                    Self::lemma_diag_seg_len_mono(nums@, d as int, i3 as int, m as int - 1);
                    Self::lemma_diag_order_len_mono(nums@, d as int, max_d as int);
                    assert(offset[d as int + 1] - offset[d as int]
                        == Self::diag_seg(nums@, d as int, m as int - 1, 0).len());
                    assert(Self::diag_seg(nums@, d as int, i3 as int, 0)
                        == seq![nums@[i3 as int][j3 as int]] + Self::diag_seg(nums@, d as int, i3 as int - 1, 0));
                    assert(offset[d as int] < cursor[d as int]);
                    assert(offset[d as int + 1] <= total);
                }
                let old_cursor_d = cursor[d];
                cursor[d] = cursor[d] - 1;
                let val = nums[i3][j3];
                let ghost prev_result = result@;
                result.set(cursor[d], val);
                proof {
                    let pos = cursor[d as int] as int;
                    assert(offset[d as int] <= pos < offset[d as int + 1]);
                    assert(result@.subrange(pos, offset[d as int + 1] as int)
                        =~= seq![val] + prev_result.subrange(pos + 1, offset[d as int + 1] as int));
                    assert forall |d2: int| 0 <= d2 <= max_d && d2 != d as int implies
                        result@.subrange(#[trigger] cursor[d2] as int, offset[d2 + 1] as int)
                            == prev_result.subrange(cursor[d2] as int, offset[d2 + 1] as int) by {
                        if d2 < d as int {
                            Self::lemma_diag_order_len_mono(nums@, d2, d as int - 1);
                            assert(offset[d2 + 1] <= offset[d as int]);
                        } else {
                            Self::lemma_diag_order_len_mono(nums@, d as int, d2 - 1);
                            assert(offset[d as int + 1] <= offset[d2]);
                        }
                        assert(offset[d2 + 1] <= total);
                        assert(result@.subrange(cursor[d2] as int, offset[d2 + 1] as int)
                            =~= prev_result.subrange(cursor[d2] as int, offset[d2 + 1] as int));
                    };
                }
                j3 = j3 + 1;
            }
            proof {
                assert forall |d: int| 0 <= d <= max_d && !(i3 as int <= d < i3 as int + row_len3 as int) implies
                    #[trigger] Self::diag_seg(nums@, d, i3 as int, 0) == Self::diag_seg(nums@, d, i3 as int - 1, 0) by {
                    assert(Self::diag_seg(nums@, d, i3 as int, 0)
                        =~= Self::diag_seg(nums@, d, i3 as int - 1, 0));
                };
            }
            i3 = i3 + 1;
        }

        proof {
            assert forall |d: int| 0 <= d <= max_d implies
                result@.subrange(offset[d] as int, offset[d + 1] as int)
                    == #[trigger] Self::diag_seg(nums@, d, nums@.len() as int - 1, 0) by {
                Self::lemma_diag_seg_trim_hi(nums@, d, m as int - 1);
                assert(offset[d + 1] - offset[d] == Self::diag_seg(nums@, d, m as int - 1, 0).len());
                assert(cursor[d] == offset[d]);
            };
            Self::lemma_reconstruct_diag_order(nums@, result@, offset@, max_d as int);
            assert(result@.subrange(0, result@.len() as int) =~= result@);
        }

        result
    }
}

}
