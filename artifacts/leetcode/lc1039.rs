use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;





pub enum SplitTree {
    Leaf,
    Node(int, Box<SplitTree>, Box<SplitTree>),
}



pub open spec fn split_tree_valid(tree: SplitTree, i: int, j: int) -> bool
    decreases tree,
{
    match tree {
        SplitTree::Leaf => j - i < 2,
        SplitTree::Node(k, left, right) =>
            j - i >= 2 && i < k < j
            && split_tree_valid(*left, i, k)
            && split_tree_valid(*right, k, j),
    }
}



pub open spec fn split_tree_score(
    values: Seq<i32>, tree: SplitTree, i: int, j: int,
) -> int
    decreases tree,
{
    match tree {
        SplitTree::Leaf => 0,
        SplitTree::Node(k, left, right) =>
            split_tree_score(values, *left, i, k)
            + values[i] as int * values[k] as int * values[j] as int
            + split_tree_score(values, *right, k, j),
    }
}

proof fn lemma_triple_bound(a: int, b: int, c: int)
    requires
        1 <= a <= 100,
        1 <= b <= 100,
        1 <= c <= 100,
    ensures
        1 <= a * b * c <= 1_000_000,
{
    assert(1 <= a * b * c <= 1_000_000) by (nonlinear_arith)
        requires
            1 <= a <= 100,
            1 <= b <= 100,
            1 <= c <= 100,
    ;
}

proof fn lemma_min_score_bound(values: Seq<i32>, i: int, j: int)
    requires
        0 <= i <= j < values.len(),
        forall|t: int| 0 <= t < values.len() ==> 1 <= #[trigger] values[t] <= 100,
    ensures
        0 <= Solution::min_score(values, i, j) <= (if j - i >= 2 { (j - i - 1) * 1_000_000 } else { 0 }),
    decreases j - i,
{
    if j - i >= 2 {
        lemma_min_score_k_bound(values, i, j, i + 1);
    }
}

proof fn lemma_min_score_k_bound(values: Seq<i32>, i: int, j: int, k: int)
    requires
        0 <= i < k < j < values.len(),
        forall|t: int| 0 <= t < values.len() ==> 1 <= #[trigger] values[t] <= 100,
    ensures
        0 <= Solution::min_score_k(values, i, j, k) <= (j - i - 1) * 1_000_000,
    decreases j - i, j - k,
{
    lemma_min_score_bound(values, i, k);
    lemma_min_score_bound(values, k, j);
    lemma_triple_bound(values[i] as int, values[k] as int, values[j] as int);
    if k + 1 < j {
        lemma_min_score_k_bound(values, i, j, k + 1);
    }
}

proof fn lemma_min_score_k_le(values: Seq<i32>, i: int, j: int, k0: int, k: int)
    requires
        0 <= i < k0 <= k < j < values.len(),
    ensures
        Solution::min_score_k(values, i, j, k0)
            <= Solution::min_score(values, i, k) + Solution::min_score(values, k, j)
                + values[i] as int * values[k] as int * values[j] as int,
    decreases k - k0,
{
    if k0 < k {
        lemma_min_score_k_le(values, i, j, k0 + 1, k);
    }
}

proof fn lemma_min_score_k_ge(values: Seq<i32>, i: int, j: int, k0: int, b: int)
    requires
        0 <= i < k0 < j < values.len(),
        forall|t: int| k0 <= t < j ==> b <= Solution::min_score(values, i, t) + Solution::min_score(values, t, j)
            + values[i] as int * values[t] as int * values[j] as int,
    ensures
        b <= Solution::min_score_k(values, i, j, k0),
    decreases j - k0,
{
    assert(b <= Solution::min_score(values, i, k0) + Solution::min_score(values, k0, j)
        + values[i] as int * values[k0] as int * values[j] as int);
    if k0 + 1 < j {
        lemma_min_score_k_ge(values, i, j, k0 + 1, b);
    }
}

proof fn lemma_min_score_achievable(values: Seq<i32>, i: int, j: int)
    requires
        0 <= i <= j < values.len(),
    ensures
        exists|tree: SplitTree|
            #[trigger] split_tree_valid(tree, i, j)
            && split_tree_score(values, tree, i, j) == Solution::min_score(values, i, j),
    decreases j - i, j - i,
{
    if j - i < 2 {
        let leaf = SplitTree::Leaf;
        assert(split_tree_valid(leaf, i, j));
        assert(split_tree_score(values, leaf, i, j) == 0);
    } else {
        lemma_min_score_k_achievable(values, i, j, i + 1);
    }
}

proof fn lemma_min_score_k_achievable(values: Seq<i32>, i: int, j: int, k: int)
    requires
        0 <= i < k < j < values.len(),
    ensures
        exists|tree: SplitTree|
            #[trigger] split_tree_valid(tree, i, j)
            && split_tree_score(values, tree, i, j) == Solution::min_score_k(values, i, j, k),
    decreases j - i, j - k,
{
    let cur = Solution::min_score(values, i, k) + Solution::min_score(values, k, j)
        + values[i] as int * values[k] as int * values[j] as int;
    if k + 1 >= j || cur <= Solution::min_score_k(values, i, j, k + 1) {
        lemma_min_score_achievable(values, i, k);
        lemma_min_score_achievable(values, k, j);
        let tl = choose|t: SplitTree| #[trigger] split_tree_valid(t, i, k)
            && split_tree_score(values, t, i, k) == Solution::min_score(values, i, k);
        let tr = choose|t: SplitTree| #[trigger] split_tree_valid(t, k, j)
            && split_tree_score(values, t, k, j) == Solution::min_score(values, k, j);
        let node = SplitTree::Node(k, Box::new(tl), Box::new(tr));
        assert(split_tree_valid(node, i, j));
        assert(split_tree_score(values, node, i, j) == cur);
    } else {
        lemma_min_score_k_achievable(values, i, j, k + 1);
    }
}

proof fn lemma_min_score_lower_bound(values: Seq<i32>, tree: SplitTree, i: int, j: int)
    requires
        0 <= i <= j < values.len(),
        split_tree_valid(tree, i, j),
    ensures
        Solution::min_score(values, i, j) <= split_tree_score(values, tree, i, j),
    decreases tree,
{
    match tree {
        SplitTree::Leaf => {},
        SplitTree::Node(k, left, right) => {
            lemma_min_score_lower_bound(values, *left, i, k);
            lemma_min_score_lower_bound(values, *right, k, j);
            lemma_min_score_k_le(values, i, j, i + 1, k);
        }
    }
}

impl Solution {
    pub open spec fn min2(a: int, b: int) -> int {
        if a <= b { a } else { b }
    }

    pub open spec fn min_score(values: Seq<i32>, i: int, j: int) -> int
        decreases j - i, j - i,
    {
        if j - i < 2 {
            0
        } else {
            Self::min_score_k(values, i, j, i + 1)
        }
    }

    pub open spec fn min_score_k(values: Seq<i32>, i: int, j: int, k: int) -> int
        decreases j - i, j - k,
    {
        if k >= j || k <= i || j - i < 2 {
            i32::MAX as int
        } else {
            let cur = Self::min_score(values, i, k) + Self::min_score(values, k, j)
                + values[i] as int * values[k] as int * values[j] as int;
            if k + 1 >= j {
                cur
            } else {
                Self::min2(cur, Self::min_score_k(values, i, j, k + 1))
            }
        }
    }

    fn triple_product(a: i32, b: i32, c: i32) -> (r: i32)
        requires 1 <= a <= 100, 1 <= b <= 100, 1 <= c <= 100,
        ensures r as int == a as int * b as int * c as int,
                1 <= r <= 1_000_000,
    {
        proof {
            assert(1 <= (a as int) * (b as int) <= 10_000) by (nonlinear_arith)
                requires 1 <= a <= 100, 1 <= b <= 100;
        }
        let ab = a * b;
        proof {
            assert(1 <= (ab as int) * (c as int) <= 1_000_000) by (nonlinear_arith)
                requires 1 <= ab <= 10_000, 1 <= c <= 100;
        }
        ab * c
    }

    pub fn min_score_triangulation(values: Vec<i32>) -> (res: i32)
        requires
            3 <= values.len() <= 50,
            forall|i: int| 0 <= i < values.len() ==> 1 <= #[trigger] values[i] <= 100,
        ensures
            exists|tree: SplitTree|
                #[trigger] split_tree_valid(tree, 0, (values.len() - 1) as int)
                && split_tree_score(values@, tree, 0, (values.len() - 1) as int) == res as int,
            forall|tree: SplitTree|
                split_tree_valid(tree, 0, (values.len() - 1) as int)
                ==> res as int <= #[trigger] split_tree_score(
                    values@, tree, 0, (values.len() - 1) as int),
    {
        let n = values.len();
        proof {
            assert((n as int) * (n as int) <= 2500) by (nonlinear_arith)
                requires 3 <= n <= 50;
        }
        let nn = n * n;
        let mut dp: Vec<i32> = Vec::new();
        let mut idx = 0usize;
        while idx < nn
            invariant
                n == values.len(),
                3 <= n <= 50,
                nn == n * n,
                0 <= idx <= nn,
                dp.len() == idx,
                forall|p: int| 0 <= p < idx ==> #[trigger] dp[p] == 0i32,
            decreases nn - idx,
        {
            dp.push(0i32);
            idx = idx + 1;
        }
        let mut gap = 2usize;
        proof {
            assert forall|a: int, b: int| 0 <= a <= b < n && b - a < 2
            implies #[trigger] dp[a * (n as int) + b] as int == Self::min_score(values@, a, b) by {
                assert(0 <= a * (n as int) + b < nn) by (nonlinear_arith)
                    requires 0 <= a <= b < n, nn == n * n;
            }
        }
        while gap < n
            invariant
                n == values.len(),
                3 <= n <= 50,
                nn == n * n,
                dp.len() == nn,
                2 <= gap <= n,
                forall|t: int| 0 <= t < n ==> 1 <= #[trigger] values[t] <= 100,
                forall|a: int, b: int| 0 <= a <= b < n && b - a < gap ==>
                    #[trigger] dp[a * (n as int) + b] as int == Self::min_score(values@, a, b),
            decreases n - gap,
        {
            let mut i = 0usize;
            while i + gap < n
                invariant
                    n == values.len(),
                    3 <= n <= 50,
                    nn == n * n,
                    dp.len() == nn,
                    2 <= gap < n,
                    0 <= i <= n - gap,
                    forall|t: int| 0 <= t < n ==> 1 <= #[trigger] values[t] <= 100,
                    forall|a: int, b: int| 0 <= a <= b < n && (b - a < gap || (b - a == gap && a < i)) ==>
                        #[trigger] dp[a * (n as int) + b] as int == Self::min_score(values@, a, b),
                decreases n - gap - i,
            {
                let j = i + gap;
                let k_first: usize = i + 1;
                proof {
                    assert(0 <= i * n + k_first < nn) by (nonlinear_arith)
                        requires 0 <= i < k_first < n, nn == n * n;
                    assert(0 <= k_first * n + j < nn) by (nonlinear_arith)
                        requires 0 <= k_first < j < n, nn == n * n;
                    lemma_min_score_bound(values@, i as int, k_first as int);
                    lemma_min_score_bound(values@, k_first as int, j as int);
                }
                let dl = dp[i * n + k_first];
                let dr = dp[k_first * n + j];
                let prod = Self::triple_product(values[i], values[k_first], values[j]);
                let score_first = dl + dr + prod;
                let mut best: i32 = score_first;
                let mut k: usize = i + 2;
                while k < j
                    invariant
                        n == values.len(),
                        3 <= n <= 50,
                        nn == n * n,
                        dp.len() == nn,
                        2 <= gap < n,
                        0 <= i,
                        j == i + gap,
                        j < n,
                        i + 2 <= k <= j,
                        forall|t: int| 0 <= t < n ==> 1 <= #[trigger] values[t] <= 100,
                        forall|a: int, b: int| 0 <= a <= b < n && (b - a < gap || (b - a == gap && a < i)) ==>
                            #[trigger] dp[a * (n as int) + b] as int == Self::min_score(values@, a, b),
                        exists|t: int| i < t < k && best as int == Self::min_score(values@, i as int, t)
                            + Self::min_score(values@, t, j as int)
                            + values[i as int] as int * values[t] as int * values[j as int] as int,
                        forall|t: int| i < t < k ==> best as int <= Self::min_score(values@, i as int, t)
                            + Self::min_score(values@, t, j as int)
                            + values[i as int] as int * values[t] as int * values[j as int] as int,
                    decreases j - k,
                {
                    proof {
                        assert(0 <= i * n + k < nn) by (nonlinear_arith)
                            requires 0 <= i < k < n, nn == n * n;
                        assert(0 <= k * n + j < nn) by (nonlinear_arith)
                            requires 0 <= k < j < n, nn == n * n;
                        lemma_min_score_bound(values@, i as int, k as int);
                        lemma_min_score_bound(values@, k as int, j as int);
                    }
                    let dl2 = dp[i * n + k];
                    let dr2 = dp[k * n + j];
                    let prod2 = Self::triple_product(values[i], values[k], values[j]);
                    let score = dl2 + dr2 + prod2;
                    if score < best {
                        best = score;
                    }
                    k = k + 1;
                }
                proof {
                    let t_best = choose|t: int| i < t < j && best as int == Self::min_score(values@, i as int, t)
                        + Self::min_score(values@, t, j as int)
                        + values[i as int] as int * values[t] as int * values[j as int] as int;
                    lemma_min_score_k_le(values@, i as int, j as int, (i + 1) as int, t_best);
                    lemma_min_score_k_ge(values@, i as int, j as int, (i + 1) as int, best as int);
                    assert(best as int == Self::min_score(values@, i as int, j as int));
                    assert(0 <= i * n + j < nn) by (nonlinear_arith)
                        requires 0 <= i < j < n, nn == n * n;
                }
                let ghost old_dp = dp@;
                dp.set(i * n + j, best);
                proof {
                    assert forall|a: int, b: int| 0 <= a <= b < n && (b - a < gap || (b - a == gap && a < i + 1))
                    implies #[trigger] dp[a * (n as int) + b] as int == Self::min_score(values@, a, b) by {
                        if a == i as int && b == j as int {
                            assert(dp[i * n + j] == best);
                        } else {
                            assert(a * (n as int) + b != (i as int) * (n as int) + (j as int)) by (nonlinear_arith)
                                requires
                                    0 <= a < n,
                                    0 <= b < n,
                                    0 <= i < n,
                                    0 <= j < n,
                                    !(a == i as int && b == j as int),
                            ;
                            assert(0 <= a * (n as int) + b < nn) by (nonlinear_arith)
                                requires
                                    0 <= a < n,
                                    0 <= b < n,
                                    nn == n * n,
                            ;
                            assert(dp[a * (n as int) + b] == old_dp[a * (n as int) + b]);
                        }
                    }
                }
                i = i + 1;
            }
            gap = gap + 1;
        }
        proof {
            assert(n - 1 < nn) by (nonlinear_arith)
                requires
                    3 <= n,
                    nn == n * n,
            ;
            assert(0 * (n as int) + (n as int - 1) == (n - 1) as int);
            assert(dp[(n - 1) as int] as int == Self::min_score(values@, 0, (n - 1) as int));
            lemma_min_score_achievable(values@, 0, (n - 1) as int);
            assert forall|tree: SplitTree| split_tree_valid(tree, 0, (n - 1) as int)
            implies dp[(n - 1) as int] as int <= #[trigger] split_tree_score(values@, tree, 0, (n - 1) as int) by {
                lemma_min_score_lower_bound(values@, tree, 0, (n - 1) as int);
            }
        }
        dp[n - 1]
    }
}

}
