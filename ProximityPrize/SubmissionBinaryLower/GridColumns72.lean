import ProximityPrize.SubmissionBinaryLower.GridSpace72

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Grid72
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402SeedCoordinates
open B6402MixedDegree B6407TotalDegree
local notation (priority := high) "X" => Polynomial.X
open scoped BigOperators
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000
variable {K:Type} [Field K]

abbrev Extra (a b c:ℕ) := Fin a × Fin b × Fin c
local notation "BP" => BiPoly (Polynomial K)
local notation "CP" => ContactPoly (Polynomial K)
noncomputable section

/-- Only the even spatial and ordinate powers are used in the extra columns. -/
def term {a b c:ℕ} (e:Extra a b c) (u:K) : BP :=
 C (C (C u * X^e.2.2.val) * X^(2*e.2.1.val)) * X^(2*e.1.val)

def blade {a b c:ℕ} (p:Extra a b c→K) : BP := ∑ e,term e (p e)

theorem term_coeff {a b c:ℕ} (e:Extra a b c) (u:K) (j i t:ℕ) :
 (((term e u).coeff j).coeff i).coeff t =
  if j=2*e.1.val ∧ i=2*e.2.1.val ∧ t=e.2.2.val then u else 0:=by
 unfold term
 rw[coeff_C_mul_X_pow]
 by_cases hj:j=2*e.1.val
 ·rw[if_pos hj,coeff_C_mul_X_pow]
  by_cases hi:i=2*e.2.1.val
  ·rw[if_pos hi,coeff_C_mul_X_pow]
   simp [hj,hi]
  ·rw[if_neg hi]
   simp [hi]
 ·rw[if_neg hj]
  simp [hj]

theorem blade_read {a b c:ℕ} (p:Extra a b c→K) (e:Extra a b c) :
 (((blade p).coeff (2*e.1.val)).coeff (2*e.2.1.val)).coeff e.2.2.val=p e:=by
 classical
 unfold blade
 simp only [finsetSum_coeff,term_coeff]
 rw[Finset.sum_eq_single e]
 ·simp
 ·intro d _ ne
  exact if_neg fun h=>ne (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
 ·simp

theorem blade_zero {a b c:ℕ} (p:Extra a b c→K) (h:blade p=0):p=0:=by
 funext e
 rw[←blade_read p e,h]
 simp

theorem blade_support {a b c:ℕ} (p:Extra a b c→K) (j i t:ℕ)
 (h:(((blade p).coeff j).coeff i).coeff t≠0) :
 j≤2*(a-1) ∧ i<2*b ∧ t<c:=by
 unfold blade at h
 simp only [finsetSum_coeff,term_coeff] at h
 obtain ⟨e,_,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 split_ifs at ne with w
 ·omega
 ·contradiction

theorem blade_size {a b c:ℕ} (p:Extra a b c→K) (j i:ℕ)
 (h:((blade p).coeff j).coeff i≠0) :
 j≤2*(a-1) ∧ i<2*b ∧ (((blade p).coeff j).coeff i).natDegree<c:=by
 exact blade_support p j i _ (leadingCoeff_ne_zero.mpr h)

theorem blade_add {a b c:ℕ} (p r:Extra a b c→K) : blade (p+r)=blade p+blade r:=by
 unfold blade term
 simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

theorem blade_smul {a b c:ℕ} (p:Extra a b c→K) (z:K) :
 blade (z • p)=C (C (C z))*blade p:=by
 unfold blade term
 rw[Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro e _
 simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]

theorem blade_is_contact [CharP K 2] {a b c:ℕ} (p:Extra a b c→K) :
 contactDeriv (C (blade p))=0:=by
 have eq:(C (blade p):CP) = ∑ e:Extra a b c,
    cC (C (p e)*X^e.2.2.val) * kerDBasisPoly (0,0,e.1.val,e.2.1.val):=by
  unfold blade
  rw[map_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [term,kerDBasisPoly,cC,cY,cX,pow_zero,one_mul,map_mul,map_pow,pow_mul,mul_assoc]
 rw[eq]
 suffices h:∀ S:Finset (Extra a b c),contactDeriv (∑ e∈S,
    cC (C (p e)*X^e.2.2.val) * kerDBasisPoly (0,0,e.1.val,e.2.1.val))=0 from h _
 intro S
 induction S using Finset.induction_on with
 | empty =>
   rw[Finset.sum_empty,show (0:CP)=cC 0 by simp [cC],contactDeriv_cC]
   simp [cC]
 | @insert e S ne ih =>
   rw[Finset.sum_insert ne,contactDeriv_add,ih,contactDeriv_mul,contactDeriv_cC,contactDeriv_kerDBasisPoly]
   simp

theorem blade_disjoint {a b c:ℕ} (p:Extra a b c→K) (H:K[X][X]) (hn:H≠0)
    (r:ℕ) (size:2*b≤r*H.natDegree) (div:(C H:BP)^r∣blade p):p=0:=by
 apply blade_zero
 apply Polynomial.ext
 intro j
 rw[coeff_zero]
 by_contra ne
 rw[←map_pow] at div
 obtain ⟨v,hv⟩:=div
 have hd:H^r ∣ (blade p).coeff j:=by rw[hv,coeff_C_mul];exact dvd_mul_right _ _
 have hit:=natDegree_le_of_dvd hd ne
 rw[natDegree_pow] at hit
 have hc:=leadingCoeff_ne_zero.mpr ne
 unfold leadingCoeff at hc
 have hh:=(blade_size p j _ hc).2.1
 omega

end
end ProximityPrize.SubmissionBinaryLower.Grid72
