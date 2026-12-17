import ProximityPrize.SubmissionBinaryLower.FourthPoleAccrual48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Count
abbrev Rows (q d:ℕ):=rows 2072 1328 21825 q (height d)
theorem price (q d:ℕ) (lo:36≤ d):
    (2:ℤ)*Fintype.card (Rows q d)≤ q*(321502799245080680+26489497007880000*(d:ℤ)):=by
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

theorem force6451 [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
    (w W j h:ℕ) (B:K→ℕ) (A:K[X]) (x:ι↪K) (y:ι→ K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree≤ q)
    (lo:36≤ d) (hi:d≤2000) (nz:A≠0) (ad:A.natDegree≤312197)
    (sz:100000000000≤ g.S.card) (room:1000000000000000≤ Fintype.card K)
    (hd:W+15392*2097152≤23601000000+15392*11400+15392*U.card) (low:2000000≤ U.card) (hiU:U.card≤2097152) (wc:W≤23580000000)
    (hw:w=1048575) (jh:j=21825) (hh:h=15392)
    (F:ContactPoly (Polynomial K)) (P:K→ K[X]) (t:K[X])
    (fd:F.natDegree≤1) (df:contactDeriv F=0)
    (pa:g.Passage A F x P t 1328 B)
    (top:ℕ) (tt:top≤246334833*q):
    Travel (Rows q d) F x y U g.S P t 2072 j w W top h B:=by
  subst j w h
  refine g.travel 246357000 2072 1328 21825 1048575 W top 15392 B A (height d) x y U yd
    ?_ nz ?_ ?_ (by decide) ?_ F P t fd df (by decide) (by decide) pa
  · omega
  · intro k hk
    have hc:=Nat.mul_le_mul (show 15392-k≤15392 by omega) hiU
    unfold height
    omega
  · have:=Nat.mul_le_mul_right d sz
    omega
  intro k hk
  have q:2084200*(15392-k)+W≤23580000000+(15392-k)*U.card:=by
    rcases le_total U.card 2084200 with l|l
    · have h:=Nat.mul_le_mul_left (15392-(15392-k)) l
      rw [Nat.sub_mul 15392 (15392-k) U.card,Nat.sub_mul 15392 (15392-k) 2084200] at h
      rw [mul_comm _ 2084200] at h
      have u:=Nat.mul_le_mul_left (15392-k) l
      rw [mul_comm _ 2084200] at u
      norm_num at h
      have n:=Nat.mul_le_mul (Nat.sub_le 15392 k) (le_refl U.card)
      omega
    · have m:=Nat.mul_le_mul_left (15392-k) l
      rw [mul_comm _ 2084200] at m
      omega
  have n:=Nat.mul_le_mul_left (15392-k) low
  unfold height
  omega

theorem force [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
    (w W j h:ℕ) (B:K→ℕ) (A:K[X]) (x:ι↪K) (y:ι→ K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree≤ q)
    (lo:36≤ d) (hi:d≤2000) (nz:A≠0) (ad:A.natDegree≤312197)
    (sz:100000000000≤ g.S.card) (room:1000000000000000≤ Fintype.card K)
    (hd:W+15392*2097152≤23571000000+15392*11400+15392*U.card) (low:2000000≤ U.card) (hiU:U.card≤2097152) (wc:W≤23573000000)
    (hw:w=1048575) (jh:j=21825) (hh:h=15392)
    (F:ContactPoly (Polynomial K)) (P:K→ K[X]) (t:K[X])
    (fd:F.natDegree≤1) (df:contactDeriv F=0)
    (pa:g.Passage A F x P t 1328 B)
    (top:ℕ) (tt:top≤246334833*q):
    Travel (Rows q d) F x y U g.S P t 2072 j w W top h B:=by
  exact force6451 g w W j h B A x y U yd lo hi nz ad sz room (by omega) low hiU
    (by omega) hw jh hh F P t fd df pa top tt
end Count

end
end ProximityPrize.SubmissionBinaryLower.Pole48
