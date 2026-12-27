import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import Mathlib.FieldTheory.SplittingField.Construction
set_option Elab.async false

set_option linter.all false

set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower
namespace B6401KerD2
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd B6401KerDOrders
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
section GlobalBounds
variable {F:Type*} [Field F]
noncomputable def wdegBi (wY:ℕ) (f:BiPoly F):ℕ :=
 f.support.sup fun j => (f.coeff j).natDegree+j*wY
lemma wdegBi_le_iff (wY W:ℕ) (f:BiPoly F) :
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
lemma wdegBi_coeff_le {wY W:ℕ} {Fpoly:ContactPoly F} (hW:wdeg wY Fpoly≤W) (k:ℕ) :
  wdegBi wY (Fpoly.coeff k)≤W-k*(wY-1):=by
 rw[wdegBi_le_iff]; intro j i hnz
 have hle:=(wdeg_le_iff wY W Fpoly).mp hW k j i hnz
 omega
end GlobalBounds
end B6401KerD2
end ProximityPrize.SubmissionBinaryLower
