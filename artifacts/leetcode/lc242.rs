use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

pub open spec fn count_char(s: Seq<char>, c: char) -> int
    decreases s.len()
{
    if s.len() == 0 {
        0
    } else if s.last() == c {
        count_char(s.drop_last(), c) + 1
    } else {
        count_char(s.drop_last(), c)
    }
}

pub open spec fn is_lowercase_word(s: Seq<char>) -> bool {
    forall |i: int| 0 <= i < s.len() ==> 97 <= (#[trigger] s[i] as u32) && (s[i] as u32) <= 122
}

pub open spec fn letter(j: int) -> char {
    (j + 97) as u8 as char
}

pub open spec fn is_anagram_spec(s: Seq<char>, t: Seq<char>) -> bool {
    s.len() == t.len() && forall |j: int| 0 <= j < 26 ==>
        #[trigger] count_char(s, letter(j)) == count_char(t, letter(j))
}

impl Solution {
    proof fn lemma_letter_injective(c: char, j: int)
        requires
            97 <= (c as u32) && (c as u32) <= 122,
            0 <= j < 26,
        ensures
            (letter(j) == c) <==> (j == (c as u32 - 97) as int),
    {
        let u: u32 = c as u32;
        let ju: u8 = (j + 97) as u8;
        assert((ju as char) as u32 == ju as u32);
    }

    pub fn is_anagram(s: String, t: String) -> (res: bool)
        requires
            1 <= s@.len() <= 50_000,
            1 <= t@.len() <= 50_000,
            is_lowercase_word(s@),
            is_lowercase_word(t@),
        ensures
            res == is_anagram_spec(s@, t@),
    {
        let s_len = s.as_str().unicode_len();
        let t_len = t.as_str().unicode_len();
        if s_len != t_len {
            return false;
        }
        let mut cnt: Vec<i32> = Vec::new();
        let mut i: usize = 0;
        while i < 26
            invariant
                0 <= i <= 26,
                cnt@.len() == i,
                forall |j: int| 0 <= j < i ==> #[trigger] cnt@[j] == 0,
            decreases 26 - i,
        {
            cnt.push(0);
            i += 1;
        }
        i = 0;
        while i < s_len
            invariant
                0 <= i <= s_len,
                s_len == s@.len(),
                1 <= s_len <= 50_000,
                is_lowercase_word(s@),
                cnt@.len() == 26,
                forall |j: int| 0 <= j < 26 ==> 0 <= #[trigger] cnt@[j] && cnt@[j] <= i,
                forall |j: int| 0 <= j < 26 ==> #[trigger] cnt@[j] as int == count_char(s@.subrange(0, i as int), letter(j)),
            decreases s_len - i,
        {
            let c = s.as_str().get_char(i);
            let idx = (c as u32 - 97) as usize;
            cnt.set(idx, cnt[idx] + 1);
            proof {
                let prefix_next = s@.subrange(0, i as int + 1);
                assert(prefix_next.drop_last() =~= s@.subrange(0, i as int));
                assert(prefix_next.last() == c);
                assert forall |j: int| 0 <= j < 26 implies
                    #[trigger] cnt@[j] as int == count_char(prefix_next, letter(j))
                by {
                    Self::lemma_letter_injective(c, j);
                }
            }
            i += 1;
        }
        proof {
            assert(s@.subrange(0, s_len as int) =~= s@);
        }
        i = 0;
        while i < t_len
            invariant
                0 <= i <= t_len,
                t_len == t@.len(),
                s_len == s@.len(),
                s_len == t_len,
                1 <= t_len <= 50_000,
                is_lowercase_word(t@),
                cnt@.len() == 26,
                forall |j: int| 0 <= j < 26 ==> -(i as int) <= (#[trigger] cnt@[j] as int) && (cnt@[j] as int) <= s_len as int,
                forall |j: int| 0 <= j < 26 ==> #[trigger] cnt@[j] as int == count_char(s@, letter(j)) - count_char(t@.subrange(0, i as int), letter(j)),
            decreases t_len - i,
        {
            let c = t.as_str().get_char(i);
            let idx = (c as u32 - 97) as usize;
            cnt.set(idx, cnt[idx] - 1);
            proof {
                let prefix_next = t@.subrange(0, i as int + 1);
                assert(prefix_next.drop_last() =~= t@.subrange(0, i as int));
                assert(prefix_next.last() == c);
                assert forall |j: int| 0 <= j < 26 implies
                    #[trigger] cnt@[j] as int == count_char(s@, letter(j)) - count_char(prefix_next, letter(j))
                by {
                    Self::lemma_letter_injective(c, j);
                }
            }
            i += 1;
        }
        proof {
            assert(t@.subrange(0, t_len as int) =~= t@);
        }
        let mut k: usize = 0;
        let mut all_zero = true;
        while k < 26
            invariant
                0 <= k <= 26,
                s@.len() == t@.len(),
                cnt@.len() == 26,
                forall |j: int| 0 <= j < 26 ==> #[trigger] cnt@[j] as int == count_char(s@, letter(j)) - count_char(t@, letter(j)),
                all_zero <==> (forall |j: int| 0 <= j < k ==> #[trigger] cnt@[j] == 0),
            decreases 26 - k,
        {
            if cnt[k] != 0 {
                all_zero = false;
            }
            k += 1;
        }
        proof {
            if all_zero {
                assert forall |j: int| 0 <= j < 26 implies
                    #[trigger] count_char(s@, letter(j)) == count_char(t@, letter(j))
                by {
                    assert(cnt@[j] == 0);
                }
            } else {
                let j = choose |j: int| 0 <= j < 26 && cnt@[j] != 0;
                assert(count_char(s@, letter(j)) != count_char(t@, letter(j)));
            }
        }
        all_zero
    }
}

}
