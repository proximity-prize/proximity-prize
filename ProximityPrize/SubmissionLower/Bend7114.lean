import Mathlib.Data.Nat.Basic
import ProximityPrize.SubmissionLower.RevisedLegacyPart171
set_option Elab.async false
set_option linter.all false
/-- In the first two height intervals the large-degree estimate can absorb
a fixed amount of the rounding loss in the jet bound. -/
def bee(h:ℕ):=if h≤1336 then min h 1251 else if h≤1861 then min h 1776 else if h≤5588 then min h (5500+83) else h
theorem beg{a b:ℕ}(h:a≤b):bee a≤bee b:=by
 unfold bee
 split_ifs<;>omega
theorem bef(h:ℕ):bee h≤h:=by
 unfold bee
 split_ifs<;>omega
theorem bed(h:ℕ):h≤bee h+85:=by
 unfold bee
 split_ifs<;>omega
theorem beh{h d w:ℕ}(hh:h≤5588)
  (he:18720360<(9832+h)*d+121239*w+bd8.bd9.bec (d-w)):
  (9832+h)*d+121239*w+bd8.bd9.bec (d-w)≤(10002+bee h)*d+123200*w:=by
 by_cases e:h≤1861
 · have hu:=Nat.mul_le_mul_right d (show 9832+h≤11693 by omega)
   have hv:=Nat.mul_le_mul_right d (show 9832+h+85≤10002+bee h by
    have:=bed h
    omega)
   rw[Nat.add_mul] at hv
   unfold bd8.bd9.bec at he ⊢
   split_ifs at he ⊢<;>omega
 have hu:=Nat.mul_le_mul_right d (show 9832+h≤15420 by omega)
 have hv:=Nat.mul_le_mul_right d (show 9832+h+165≤10002+bee h by
  unfold bee
  split_ifs<;>omega)
 rw[Nat.add_mul] at hv
 unfold bd8.bd9.bec at he ⊢
 split_ifs at he ⊢<;>omega
namespace ahk
/-- Rows for Page.Stamped.gather. The first byte counts the cells.
For a cell, byte 0 means the terminal word 1, byte 1 a single angle,
and bytes 2 to 254 give the tail length plus two. Byte 255 carries
separate lengths for the tail and its significant bits. The second
angle uses a six-bit decrement or an absolute ten-bit value. -/
def bea:Nat→Nat→ List Nat
 | 0,_=>[]
 | n+1,r=>
  let t:=r%256
  let a:=(r>>>8)%1024
  if t=0 then 1 :: bea n (r>>>8)
  else if t=1 then (a+2048) :: bea n (r>>>18)
  else
   let diff:=(r>>>18)%2=0
   let b:=if diff then a-(r>>>19)%64 else (r>>>19)%1024
   let h:=r >>> (if diff then 25 else 29)
   let m:=if t=255 then h%512 else t-2
   let k:=if t=255 then (h>>>9)%512 else m
   let z:=if t=255 then h>>>18 else h
   let tail:=(1<<<m)+z%(1<<<k)
   (a+b*2048+tail*4194304) :: bea n (z>>>k)
def beb(rs:List Nat):List (List Nat):=
 rs.map fun r=>bea (r%256) (r>>>8)
end ahk
