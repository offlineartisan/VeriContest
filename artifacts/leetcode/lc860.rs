use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn count_bill_prefix(bills: Seq<i32>, n: nat, bill: i32) -> int
    decreases n
{
    if n == 0 {
        0
    } else {
        count_bill_prefix(bills, (n - 1) as nat, bill) + if bills[(n - 1) as int] == bill { 1int } else { 0int }
    }
}

pub open spec fn remaining_fives(bills: Seq<i32>, n: nat, used_ten: int) -> int {
    count_bill_prefix(bills, n, 5) - count_bill_prefix(bills, n, 10) - 3 * count_bill_prefix(bills, n, 20) + 2 * used_ten
}

pub open spec fn remaining_tens(bills: Seq<i32>, n: nat, used_ten: int) -> int {
    count_bill_prefix(bills, n, 10) - used_ten
}

pub open spec fn possible_state(bills: Seq<i32>, n: nat, used_ten: int) -> bool
    decreases n
{
    if n == 0 {
        used_ten == 0
    } else if bills[(n - 1) as int] == 5 {
        possible_state(bills, (n - 1) as nat, used_ten)
    } else if bills[(n - 1) as int] == 10 {
        possible_state(bills, (n - 1) as nat, used_ten) && remaining_fives(bills, (n - 1) as nat, used_ten) >= 1
    } else {
        (used_ten >= 1 && possible_state(bills, (n - 1) as nat, used_ten - 1) && remaining_fives(bills, (n - 1) as nat, used_ten - 1) >= 1 && remaining_tens(bills, (n - 1) as nat, used_ten - 1) >= 1)
        || (possible_state(bills, (n - 1) as nat, used_ten) && remaining_fives(bills, (n - 1) as nat, used_ten) >= 3)
    }
}

pub open spec fn prefix_possible(bills: Seq<i32>, n: nat) -> bool {
    exists |used_ten: int| possible_state(bills, n, used_ten)
}

pub open spec fn can_make_change(bills: Seq<i32>) -> bool {
    prefix_possible(bills, bills.len())
}

proof fn lemma_impossible_monotonic(bills: Seq<i32>, k: nat, n: nat)
    requires
        k <= n <= bills.len(),
        !prefix_possible(bills, k),
    ensures
        !prefix_possible(bills, n),
    decreases n - k,
{
    if n > k {
        lemma_impossible_monotonic(bills, k, (n - 1) as nat);
        if prefix_possible(bills, n) {
            let u = choose |u: int| possible_state(bills, n, u);
            if bills[(n - 1) as int] == 5 {
                assert(possible_state(bills, (n - 1) as nat, u));
            } else if bills[(n - 1) as int] == 10 {
                assert(possible_state(bills, (n - 1) as nat, u));
            } else {
                if u >= 1 && possible_state(bills, (n - 1) as nat, u - 1) && remaining_fives(bills, (n - 1) as nat, u - 1) >= 1 && remaining_tens(bills, (n - 1) as nat, u - 1) >= 1 {
                    assert(possible_state(bills, (n - 1) as nat, u - 1));
                } else {
                    assert(possible_state(bills, (n - 1) as nat, u));
                }
            }
        }
    }
}

impl Solution {
    pub fn lemonade_change(bills: Vec<i32>) -> (res: bool)
        requires
            1 <= bills.len() <= 100_000,
            forall |i: int| 0 <= i < bills.len() ==> bills[i] == 5 || bills[i] == 10 || bills[i] == 20,
        ensures
            res == can_make_change(bills@),
    {
        let mut five: usize = 0;
        let mut ten: usize = 0;
        let mut used_ten: usize = 0;
        let mut i: usize = 0;
        while i < bills.len()
            invariant
                1 <= bills.len() <= 100_000,
                forall |k: int| 0 <= k < bills.len() ==> bills[k] == 5 || bills[k] == 10 || bills[k] == 20,
                0 <= i <= bills.len(),
                five <= i,
                ten <= i,
                used_ten <= i,
                five as int == remaining_fives(bills@, i as nat, used_ten as int),
                ten as int == remaining_tens(bills@, i as nat, used_ten as int),
                possible_state(bills@, i as nat, used_ten as int),
                forall |u: int| #[trigger] possible_state(bills@, i as nat, u) ==> u <= used_ten as int,
            decreases bills.len() - i,
        {
            let ghost old_used_ten = used_ten as int;
            let ghost old_i = i as int;
            let bill = bills[i];
            if bill == 5 {
                five = five + 1;
                proof {
                    assert forall |u: int| #[trigger] possible_state(bills@, (i + 1) as nat, u) implies u <= used_ten as int by {
                        assert(possible_state(bills@, i as nat, u));
                    }
                }
            } else if bill == 10 {
                if five == 0 {
                    proof {
                        assert(!prefix_possible(bills@, (i + 1) as nat)) by {
                            if prefix_possible(bills@, (i + 1) as nat) {
                                let u = choose |u: int| #[trigger] possible_state(bills@, (i + 1) as nat, u);
                                assert(possible_state(bills@, i as nat, u));
                                assert(u <= used_ten as int);
                                assert(remaining_fives(bills@, i as nat, u) <= remaining_fives(bills@, i as nat, used_ten as int));
                            }
                        }
                        lemma_impossible_monotonic(bills@, (i + 1) as nat, bills@.len());
                    }
                    return false;
                }
                five = five - 1;
                ten = ten + 1;
                proof {
                    assert forall |u: int| #[trigger] possible_state(bills@, (i + 1) as nat, u) implies u <= used_ten as int by {
                        assert(possible_state(bills@, i as nat, u));
                    }
                }
            } else {
                if ten > 0 && five > 0 {
                    ten = ten - 1;
                    five = five - 1;
                    used_ten = used_ten + 1;
                    proof {
                        assert forall |u: int| #[trigger] possible_state(bills@, (i + 1) as nat, u) implies u <= used_ten as int by {
                            if u >= 1 && possible_state(bills@, i as nat, u - 1) && remaining_fives(bills@, i as nat, u - 1) >= 1 && remaining_tens(bills@, i as nat, u - 1) >= 1 {
                                assert(u - 1 <= old_used_ten);
                            } else {
                                assert(possible_state(bills@, i as nat, u));
                                assert(u <= old_used_ten);
                            }
                        }
                    }
                } else if five >= 3 {
                    five = five - 3;
                    proof {
                        assert forall |u: int| #[trigger] possible_state(bills@, (i + 1) as nat, u) implies u <= used_ten as int by {
                            if u >= 1 && possible_state(bills@, i as nat, u - 1) && remaining_fives(bills@, i as nat, u - 1) >= 1 && remaining_tens(bills@, i as nat, u - 1) >= 1 {
                                assert(ten == 0);
                                assert(remaining_tens(bills@, i as nat, used_ten as int) == 0);
                                assert(count_bill_prefix(bills@, i as nat, 10) == used_ten as int);
                                assert(u - 1 <= count_bill_prefix(bills@, i as nat, 10) - 1);
                            } else {
                                assert(possible_state(bills@, i as nat, u));
                                assert(u <= old_used_ten);
                            }
                        }
                    }
                } else {
                    proof {
                        assert(!prefix_possible(bills@, (i + 1) as nat)) by {
                            if prefix_possible(bills@, (i + 1) as nat) {
                                let u = choose |u: int| #[trigger] possible_state(bills@, (i + 1) as nat, u);
                                if u >= 1 && possible_state(bills@, i as nat, u - 1) && remaining_fives(bills@, i as nat, u - 1) >= 1 && remaining_tens(bills@, i as nat, u - 1) >= 1 {
                                    assert(u - 1 <= used_ten as int);
                                    if five == 0 {
                                        assert(remaining_fives(bills@, i as nat, u - 1) <= remaining_fives(bills@, i as nat, used_ten as int));
                                    } else {
                                        assert(ten == 0);
                                        assert(remaining_tens(bills@, i as nat, used_ten as int) == 0);
                                        assert(u - 1 <= used_ten as int - 1);
                                        assert(remaining_fives(bills@, i as nat, u - 1) <= remaining_fives(bills@, i as nat, used_ten as int) - 2);
                                    }
                                } else {
                                    assert(possible_state(bills@, i as nat, u));
                                    assert(u <= used_ten as int);
                                    assert(remaining_fives(bills@, i as nat, u) <= remaining_fives(bills@, i as nat, used_ten as int));
                                }
                            }
                        }
                        lemma_impossible_monotonic(bills@, (i + 1) as nat, bills@.len());
                    }
                    return false;
                }
            }
            i = i + 1;
            proof {
                assert forall |u: int| #[trigger] possible_state(bills@, i as nat, u) implies u <= used_ten as int by {
                    assert(i as nat == (old_i + 1) as nat);
                    assert(possible_state(bills@, (old_i + 1) as nat, u));
                }
            }
        }
        proof {
            assert(possible_state(bills@, bills@.len(), used_ten as int));
        }
        true
    }
}

}
