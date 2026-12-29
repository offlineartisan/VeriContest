use vstd::prelude::*;

fn main() {}

verus! {

pub struct Solution;

impl Solution {
    pub fn detect_capital_use(word: String) -> (res: bool) 
        requires
            1 <= word@.len() <= 100,
            forall |i: int| 0 <= i < word@.len() ==> 
                (('A' <= word@[i] && word@[i] <= 'Z') || ('a' <= word@[i] && word@[i] <= 'z')),
        ensures
            res == (
                (forall |i: int| 0 <= i < word@.len() ==> ('A' <= word@[i] && word@[i] <= 'Z')) ||
                (forall |i: int| 0 <= i < word@.len() ==> ('a' <= word@[i] && word@[i] <= 'z')) ||
                (('A' <= word@[0] && word@[0] <= 'Z') && 
                 forall |i: int| 1 <= i < word@.len() ==> ('a' <= word@[i] && word@[i] <= 'z'))
            ),
    {
        let len = word.as_str().unicode_len();
        
        let mut all_upper = true;
        let mut i: usize = 0;
        while i < len && all_upper
            invariant
                len == word@.len(),
                1 <= len <= 100,
                0 <= i <= len,
                all_upper ==> forall |k: int| 0 <= k < i ==> ('A' <= word@[k] && word@[k] <= 'Z'),
                !all_upper ==> exists |k: int| 0 <= k < i && !('A' <= word@[k] && word@[k] <= 'Z'),
            decreases len - i,
        {
            let c = word.as_str().get_char(i);
            if !(c >= 'A' && c <= 'Z') {
                all_upper = false;
            }
            i += 1;
        }
        
        if all_upper {
            return true;
        }
        
        let mut all_lower = true;
        i = 0;
        while i < len && all_lower
            invariant
                len == word@.len(),
                1 <= len <= 100,
                0 <= i <= len,
                all_lower ==> forall |k: int| 0 <= k < i ==> ('a' <= word@[k] && word@[k] <= 'z'),
                !all_lower ==> exists |k: int| 0 <= k < i && !('a' <= word@[k] && word@[k] <= 'z'),
            decreases len - i,
        {
            let c = word.as_str().get_char(i);
            if !(c >= 'a' && c <= 'z') {
                all_lower = false;
            }
            i += 1;
        }
        
        if all_lower {
            return true;
        }
        
        let first = word.as_str().get_char(0);
        if !(first >= 'A' && first <= 'Z') {
            return false;
        }
                
        i = 1;
        let mut rest_lower = true;
        while i < len && rest_lower
            invariant
                len == word@.len(),
                1 <= len <= 100,
                1 <= i <= len,
                rest_lower ==> forall |k: int| 1 <= k < i ==> ('a' <= word@[k] && word@[k] <= 'z'),
                !rest_lower ==> exists |k: int| 1 <= k < i && !('a' <= word@[k] && word@[k] <= 'z'),
            decreases len - i,
        {
            let c = word.as_str().get_char(i);
            if !(c >= 'a' && c <= 'z') {
                rest_lower = false;
            }
            i += 1;
        }
        
        rest_lower
    }
}

}
