import ProximityPrize.SubmissionBinaryLower.FourthPoleAccrual48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Count
abbrev Rows (q d:ℕ):=rows 2072 1328 21825 q (height d)
theorem price (q d:ℕ) (lo:36≤ d):
  (2:ℤ)*Fintype.card (Rows q d)≤ q*(323837169069200680+46624060922080000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 21826,(6640-free 2072 1328 k)*height d k)*q:=by
  unfold Rows rows
  rw [Fintype.card_sigma,←Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,←mul_assoc]
 rw [E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only [h]
abbrev Rows53 (q d:ℕ):=rows 2072 800 21825 q (height d)
theorem price53 (q d:ℕ) (lo:36≤ d):
  (2:ℤ)*Fintype.card (Rows53 q d)≤ q*(206898506008950000+26255206600000000*(d:ℤ)):=by
 have E:Fintype.card (Rows53 q d)=(∑ k∈Finset.range 21826,(4000-free 2072 800 k)*height d k)*q:=by
  unfold Rows53 rows
  rw [Fintype.card_sigma,←Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,←mul_assoc]
 rw [E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total53 d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge53 at h
 linarith only [h]
private theorem affine52 (x a b u m W C:ℕ) (ax:a≤x) (xb:x≤b)
  (ha:a*m+W≤C+a*u) (hb:b*m+W≤C+b*u):
  x*m+W≤C+x*u:=by
 rcases le_total m u with h|h
 ·have hh:=Nat.mul_le_mul_left (x-a) h
  rw [Nat.sub_mul,Nat.sub_mul] at hh
  have hm:=Nat.mul_le_mul_right m ax
  have hu:=Nat.mul_le_mul_right u ax
  omega
 ·have hh:=Nat.mul_le_mul_left (b-x) h
  rw [Nat.sub_mul,Nat.sub_mul] at hh
  have hm:=Nat.mul_le_mul_right m xb
  have hu:=Nat.mul_le_mul_right u xb
  omega
theorem forceAux53 (a:ℕ) (al:a≤1328) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K→ℕ) (A:K[X]) (x:ι↪K) (y:ι→ K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree≤ q)
  (lo:36≤ d) (hi:d≤2680) (nz:A≠0) (ad:A.natDegree≤318976)
  (sz:100000000000≤ g.S.card) (room:1000000000000000≤ Fintype.card K)
  (hd:W+15392*2097152≤23674000000+15392*13000+15392*U.card)
  (hm:W+5000*2097152≤23604000000+5000*13000+5000*U.card)
  (low:2000000≤ U.card) (hiU:U.card≤2097152) (wc:W≤23610000000)
  (hw:w=1048575) (jh:j=21825) (hh:h=15392)
  (F:ContactPoly (Polynomial K)) (P:K→ K[X]) (t:K[X])
  (fd:F.natDegree≤1) (df:contactDeriv F=0)
  (pa:g.Passage A F x P t a B)
  (top:ℕ) (tt:top≤433587024*q):
  Travel (rows 2072 a 21825 q (height d)) F x y U g.S P t 2072 j w W top h B:=by
 subst j w h
 refine g.travel 433612000 2072 a 21825 1048575 W top 15392 B A (height d) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa
 ·omega
 ·intro k hk
  have hc:=Nat.mul_le_mul (show 15392-k≤15392 by omega) hiU
  unfold height
  split_ifs <;> omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (15392-k) low
 unfold height
 split
 ·have e:=affine52 (15392-k) 5000 15392 U.card 2077400 W 23570240000
   (by omega) (by omega) (by linarith only [hm]) (by linarith only [hd])
  rw [mul_comm _ 2077400] at e
  omega
 ·have e:=affine52 (15392-k) 0 5000 U.card 2085352 W 23610000000
   (by omega) (by omega) (by simpa only [zero_mul,zero_add,add_zero] using wc) (by linarith only [hm])
  rw [mul_comm _ 2085352] at e
  omega
/-- The smaller auxiliary multiplicity costs at most 56.4 percent
  of the degree term of the original estimate. -/
def charged53 (lite:Bool) (d:ℕ):ℕ:=if lite then (564*d+999)/1000 else d
def factor53 (lite:Bool):ℕ:=if lite then 800 else 1328
theorem charged_le53 (lite:Bool) (d:ℕ):charged53 lite d≤d:=by
  unfold charged53
  split<;>omega
theorem priceAux53 (lite:Bool) (q d:ℕ) (lo:36≤d):
  (2:ℤ)*Fintype.card (rows 2072 (factor53 lite) 21825 q (height d))≤
   q*(323837169069200680+46624060922080000*(charged53 lite d:ℤ)):=by
 cases lite
 ·exact price q d lo
 apply (price53 q d lo).trans
 apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
 simp only [charged53,if_true]
 omega
end Count
end
end ProximityPrize.SubmissionBinaryLower.Pole48
