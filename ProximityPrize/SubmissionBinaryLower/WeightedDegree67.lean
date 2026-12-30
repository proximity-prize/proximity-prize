import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import Mathlib.FieldTheory.SplittingField.Construction
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower
namespace ukp
open Polynomial ubi ubw umb ucn
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
section GlobalBounds
variable {F:Type*} [Field F]
noncomputable def Arr (wY:ℕ) (f:Nd F):ℕ:=
 f.support.sup fun j=>(f.coeff j).natDegree+j*wY
lemma uoe (wY W:ℕ) (f:Nd F):
  Arr wY f<=W↔∀ j i,((f.coeff j).coeff i≠0) ->i+j*wY<=W:=by
 unfold Arr;rw[Finset.sup_le_iff]
 constructor
 .intro h j i hnz
  have hj:j∈f.support:=Polynomial.mem_support_iff.mpr (fun h0=>hnz (by simp[h0]))
  have hi:i<=(f.coeff j).natDegree:=Polynomial.le_natDegree_of_ne_zero hnz
  have:=h j hj;omega
 .intro h j hj
  have UA:f.coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have hnz:(f.coeff j).coeff (f.coeff j).natDegree≠0:=Polynomial.leadingCoeff_ne_zero.mpr UA
  exact h j _ hnz
lemma M6M {wY W:ℕ} {XB:Wa F} (hW:AAE wY XB<=W) (k:ℕ):
  Arr wY (XB.coeff k)<=W-k*(wY-1):=by
 rw[uoe];intro j i hnz
 have hle:=(ug4 wY W XB).mp hW k j i hnz
 omega
end GlobalBounds
end ukp
end ProximityPrize.SubmissionBinaryLower
