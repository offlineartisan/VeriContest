use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub open spec fn common_divisor(cnt: Seq<i32>, d: int) -> bool
        recommends
            cnt.len() == 30,
    {
        &&& 1 <= d
        &&& forall|b: int| 0 <= b < 30 ==> #[trigger] ((cnt[b] as int) % d) == 0
    }

    pub open spec fn valid_answer(n: int, cnt: Seq<i32>, ans: Seq<i32>) -> bool
        recommends
            cnt.len() == 30,
            n >= 1,
    {
        &&& forall|idx: int| 0 <= idx < ans.len() ==> 1 <= ans[idx] as int <= n && Self::common_divisor(cnt, ans[idx] as int)
        &&& forall|d: int| 1 <= d <= n && Self::common_divisor(cnt, d) ==> exists|idx: int| 0 <= idx < ans.len() && ans[idx] as int == d
        &&& forall|i: int, j: int| 0 <= i < j < ans.len() ==> #[trigger] ans[i] < #[trigger] ans[j]
    }

    pub fn valid_k_values(n: usize, cnt: Vec<i32>) -> (ans: Vec<i32>)
        requires
            1 <= n <= 200_000,
            cnt.len() == 30,
            forall|i: int| 0 <= i < 30 ==> 0 <= #[trigger] cnt[i] <= n,
        ensures
            Self::valid_answer(n as int, cnt@, ans@),
    {
        let mut ans: Vec<i32> = Vec::new();
        let mut k: usize = 1;

        while k <= n
            invariant
                1 <= n <= 200_000,
                cnt.len() == 30,
                forall|i: int| 0 <= i < 30 ==> 0 <= #[trigger] cnt[i] <= n,
                1 <= k <= n + 1,
                forall|idx: int| 0 <= idx < ans.len() ==> 1 <= ans[idx] as int && (ans[idx] as int) < k && Self::common_divisor(cnt@, ans[idx] as int),
                forall|d: int| 1 <= d < k && Self::common_divisor(cnt@, d) ==> exists|idx: int| 0 <= idx < ans.len() && ans[idx] as int == d,
                forall|i: int, j: int| 0 <= i < j < ans.len() ==> #[trigger] ans[i] < #[trigger] ans[j],
            decreases n + 1 - k,
        {
            let k_i32: i32 = k as i32;
            let mut b: usize = 0;
            let mut bad_idx: i32 = -1;

            while b < 30
                invariant
                    1 <= k <= n,
                    n <= 200_000,
                    k_i32 == k as i32,
                    cnt.len() == 30,
                    forall|i: int| 0 <= i < 30 ==> 0 <= #[trigger] cnt[i] <= n,
                    0 <= b <= 30,
                    bad_idx == -1 ==> forall|t: int| 0 <= t < b ==> #[trigger] ((cnt@[t] as int) % (k as int)) == 0,
                    bad_idx != -1 ==> 0 <= bad_idx < b && ((cnt@[bad_idx as int] as int) % (k as int)) != 0,
                decreases 30 - b,
            {
                if bad_idx == -1 && cnt[b] % k_i32 != 0 {
                    bad_idx = b as i32;
                }
                b = b + 1;
            }

            if bad_idx == -1 {
                let ghost prev_ans = ans@;
                ans.push(k as i32);
                proof {
                    assert forall|d: int| 1 <= d < k + 1 && Self::common_divisor(cnt@, d) implies exists|idx: int| 0 <= idx < ans@.len() && ans@[idx] as int == d by {
                        if d == k as int {
                            assert(ans@[ans@.len() - 1] as int == d);
                        } else {
                            let idx = choose|idx: int| 0 <= idx < prev_ans.len() && prev_ans[idx] as int == d;
                            assert(ans@[idx] as int == d);
                        }
                    };
                }
            } else {
                proof {
                    assert((cnt@[bad_idx as int] as int) % (k as int) != 0);
                    assert(!Self::common_divisor(cnt@, k as int));
                }
            }

            k = k + 1;
        }

        ans
    }
}

}
