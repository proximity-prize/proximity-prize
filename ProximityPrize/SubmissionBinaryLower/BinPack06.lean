import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import Mathlib.FieldTheory.SplittingField.Construction
import ProximityPrize.SubmissionBinaryLower.BinPack04
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower
namespace ukp
open Polynomial ubi ubw umb ucn
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
section GlobalBounds
variable {F:Type*} [Field F]
noncomputable def wdegBi (wY:ℕ) (f:BiPoly F):ℕ :=
 f.support.sup fun j => (f.coeff j).natDegree+j*wY
lemma uoe (wY W:ℕ) (f:BiPoly F) :
  wdegBi wY f≤W↔∀ j i,((f.coeff j).coeff i≠0) → i+j*wY≤W:=by
 unfold wdegBi; rw[Finset.sup_le_iff]
 constructor
 ·intro h j i hnz
  have hj:j∈f.support:=Polynomial.mem_support_iff.mpr (fun h0 => hnz (by simp[h0]))
  have hi:i≤(f.coeff j).natDegree:=Polynomial.le_natDegree_of_ne_zero hnz
  have:=h j hj; omega
 ·intro h j hj
  have hne:f.coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have hnz:(f.coeff j).coeff (f.coeff j).natDegree≠0:=Polynomial.leadingCoeff_ne_zero.mpr hne
  exact h j _ hnz
lemma uBP9 {wY W:ℕ} {Fpoly:ContactPoly F} (hW:wdeg wY Fpoly≤W) (k:ℕ) :
  wdegBi wY (Fpoly.coeff k)≤W-k*(wY-1):=by
 rw[uoe]; intro j i hnz
 have hle:=(ug4 wY W Fpoly).mp hW k j i hnz
 omega
end GlobalBounds
end ukp
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucP
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubl
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem uBdX (n:ℕ) (h:4∣n):2∣n.choose 2:=by
 obtain ⟨u,rfl⟩:=h
 rw[Nat.choose_two_right]
 have e:(4*u)*(4*u-1)=2*(2*(u*(4*u-1))):=by ring
 rw[e,Nat.mul_div_cancel_left _ (by decide)]
 exact dvd_mul_right _ _
theorem ue4:
  Ndom.derivative=C (Ndom.coeff 1)∧Ndom.coeff 1≠0 ∧
   hasseDeriv 2 Ndom=C (Ndom.coeff 2):=by
 obtain ⟨hlin,hnz⟩:=uzT 21 le_rfl
 rw[upX] at hlin hnz
 refine ⟨?_,hnz,?_⟩
 ·apply Polynomial.ext
  intro i
  by_cases zero:i=0
  ·subst i
   simp[coeff_derivative]
  have bound:Ndom.coeff (i+1)*((i:K)+1)=0:=by
   by_cases h:Ndom.coeff (i+1)=0
   ·simp[h]
   obtain ⟨d,e⟩:=hlin (i+1) h
   have dp:1≤ d:=by
    by_contra! q
    have dz:d=0:=by omega
    simp[dz] at e
    omega
   have dd:2∣i+1:=by
    rw[e]
    simpa only [pow_one] using (pow_dvd_pow (2:ℕ) dp)
   have x:((i+1:ℕ):K)=0:=(CharP.cast_eq_zero_iff K 2 _).mpr dd
   simpa only [Nat.cast_add,Nat.cast_one,mul_zero] using congrArg (Ndom.coeff (i+1) * ·) x
  simpa [coeff_derivative,coeff_C,zero] using bound
 ·apply Polynomial.ext
  intro i
  by_cases zero:i=0
  ·subst i
   simp[hasseDeriv_coeff]
  have bound:((Nat.choose (i+2) 2:ℕ):K)*Ndom.coeff (i+2)=0:=by
   by_cases h:Ndom.coeff (i+2)=0
   ·simp[h]
   obtain ⟨d,e⟩:=hlin (i+2) h
   have dp:2≤ d:=by
    by_contra! q
    interval_cases d<;>norm_num at e<;>omega
   have dd:4∣i+2:=by
    rw[e]
    exact pow_dvd_pow (2:ℕ) dp
   rw[(CharP.cast_eq_zero_iff K 2 _).mpr (uBdX _ dd),zero_mul]
  simpa [hasseDeriv_coeff,coeff_C,zero] using bound
theorem u7l:
  ∃ κ:K[X],κ.natDegree≤0∧hasseDeriv 2 Ndom=κ*Ndom.derivative:=by
 obtain ⟨d,nd,h⟩:=ue4
 refine ⟨C (Ndom.coeff 2/Ndom.coeff 1),(natDegree_C _).le,?_⟩
 rw[d,h,←C_mul,div_mul_cancel₀ _ nd]
theorem udu:Ndom.natDegree=2097152:=by
 unfold Ndom
 rw[natDegree_prod _ _ (fun i _=> X_sub_C_ne_zero (BinaryIRSProfile.domain i))]
 simp[BinaryIRSProfile.card_index]
theorem ujw (i:I):Ndom.eval (BinaryIRSProfile.domain i)=0:=by
 unfold Ndom
 simp only[eval_prod,eval_sub,eval_X,eval_C]
 exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
end ProximityPrize.SubmissionBinaryLower.ucP
end
