/- Private Binary 64.70 development; Apache-2.0. Generic lemmas adapted from Proximity Prize Contributors (public #913 commit 4456876687b36f168dbb89ba3944d5de01f152f1), earlier #910 sources, and private 64.69 work. Preserves upstream attribution. -/
import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadSharp6470
open B6401ContactKerD
open B6401Params
open scoped BigOperators
set_option maxHeartbeats 1000000
def upper (w cap s:ℕ) (z:ℚ):ℚ:=
 ∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2,
  if k+r≤ s then ∑ b∈Finset.range (cap/(2*w)+1),
   max 0 ((z-((k*(w-1)+r*w+2*b*w:ℕ):ℚ))/2+1)
  else 0
theorem upper_sound (w cap W s:ℕ) (z:ℚ) (hw:0< w)
  (hc:W≤ cap) (hz:(W:ℚ)≤ z):(varsKerDExact w W s:ℚ)≤ upper w cap s z:=by
 unfold varsKerDExact upper
 rw[Nat.cast_sum]
 apply Finset.sum_le_sum
 intro k _
 rw[Nat.cast_sum]
 apply Finset.sum_le_sum
 intro r _
 split_ifs with span
 ·set c:=k*(w-1)+r*w
  by_cases h:c≤ W
  ·simp only[h, ↓reduceIte]
   rw[←sum_parity_block_eq w (W-c) hw,Nat.cast_sum]
   have extend:Finset.range ((W-c)/(2*w)+1) ⊆ Finset.range (cap/(2*w)+1):=
    Finset.range_mono (Nat.succ_le_succ (Nat.div_le_div_right ((Nat.sub_le _ _).trans hc)))
   refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg extend (by
    intro i _ _
    exact le_max_left _ _))
   intro b hb
   have hb':b≤(W-c)/(2*w):=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
   have hbw:2*b*w≤ W-c:=by
    rw[show 2*b*w=b*(2*w) by ring]
    exact (Nat.mul_le_mul_right _ hb').trans (Nat.div_mul_le_self _ _)
   have div:=Nat.div_mul_le_self (W-c-2*b*w) 2
   have dq:(((W-c-2*b*w)/2:ℕ):ℚ)*2≤((W-c-2*b*w:ℕ):ℚ):=by exact_mod_cast div
   rw[Nat.cast_sub hbw,Nat.cast_sub h] at dq
   push_cast at dq
   apply le_max_of_le_right
   push_cast
   linarith only[dq,hz]
  ·simp only[h, ↓reduceIte,Nat.cast_zero]
   exact Finset.sum_nonneg (fun _ _=> le_max_left _ _)
 ·simp
private theorem hinge_convex (c x y t:ℚ) (h0:0≤ t) (h1:t≤1):
  max 0 ((((1-t)*x+t*y)-c)/2+1) ≤
   (1-t)*max 0 ((x-c)/2+1)+t*max 0 ((y-c)/2+1):=by
 have nh:0≤1-t:=by linarith
 apply max_le
 ·positivity
 ·have hx:=mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((x-c)/2+1)) nh
  have hy:=mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((y-c)/2+1)) h0
  nlinarith only[hx,hy]
theorem upper_convex (w cap s:ℕ) (x y t:ℚ) (h0:0≤ t) (h1:t≤1):
  upper w cap s ((1-t)*x+t*y)≤(1-t)*upper w cap s x+t*upper w cap s y:=by
 unfold upper
 simp only[Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 apply Finset.sum_le_sum
 intro r _
 split_ifs
 ·simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _=> hinge_convex _ x y t h0 h1)
 ·simp
def upperNum (w cap s:ℕ) (z den:ℤ):ℤ:=
 4*w*den*(∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2,
  if k+r≤ s then ∑ b∈Finset.range (cap/(2*w)+1),
   max 0 (z-((k*(w-1)+r*w+2*b*w:ℕ):ℤ)*den+2*den)
  else 0)
theorem upperNum_eq (w cap s:ℕ) (z den:ℤ) (hw:0< w) (hd:0< den):
  (upperNum w cap s z den:ℚ)/((8*(w:ℤ)*den*den:ℤ):ℚ)=upper w cap s ((z:ℚ)/den):=by
 have hq:(0:ℚ)< den:=by exact_mod_cast hd
 have qw:(0:ℚ)< w:=by exact_mod_cast hw
 unfold upperNum upper
 push_cast
 rw[show ∀ a:ℚ,4*(w:ℚ)*(den:ℚ)*a/(8*w*den*den)=a/(2*(den:ℚ)) from by
  intro a
  field_simp[hq.ne',qw.ne']
  <;> ring]
 simp only[Finset.sum_div]
 apply Finset.sum_congr rfl
 intro k _
 apply Finset.sum_congr rfl
 intro r _
 split_ifs
 ·rw[Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  rw[←max_div_div_right (by positivity:(0:ℚ)≤2*(den:ℚ)),zero_div]
  congr 1
  field_simp[hq.ne']
  <;> ring
 ·simp
def upperSafe (w cap s:ℕ) (z:ℚ):=max 1 (upper w cap s z)
def upperSafeNum (w cap s:ℕ) (z den:ℤ):=
 max (8*(w:ℤ)*den*den) (upperNum w cap s z den)
theorem upperSafe_convex (w cap s:ℕ) (x y t:ℚ) (h0:0≤ t) (h1:t≤1):
  upperSafe w cap s ((1-t)*x+t*y)≤(1-t)*upperSafe w cap s x+t*upperSafe w cap s y:=by
 unfold upperSafe
 have hn:=sub_nonneg.mpr h1
 apply max_le
 ·have a:=mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w cap s x)) hn
  have b:=mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w cap s y)) h0
  nlinarith only[a,b]
 ·have a:=mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w cap s x)) hn
  have b:=mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w cap s y)) h0
  linarith only[upper_convex w cap s x y t h0 h1,a,b]
theorem upperSafeNum_eq (w cap s:ℕ) (z den:ℤ) (hw:0< w) (hd:0< den):
  (upperSafeNum w cap s z den:ℚ)/((8*(w:ℤ)*den*den:ℤ):ℚ)=upperSafe w cap s ((z:ℚ)/den):=by
 have pos:0<((8*(w:ℤ)*den*den:ℤ):ℚ):=by positivity
 unfold upperSafeNum upperSafe
 rw[Int.cast_max,←max_div_div_right pos.le,div_self pos.ne',upperNum_eq w cap s z den hw hd]
def enabled (d m s:ℕ):Bool:=decide (d=2∧m=8∧s=6)
end ProximityPrize.SubmissionBinaryLower.BinaryQuadSharp6470
