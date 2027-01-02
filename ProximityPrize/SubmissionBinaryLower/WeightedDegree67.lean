import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import Mathlib.FieldTheory.SplittingField.Construction
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower
namespace ukp
open Polynomial ubi ubw umb NQ
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
section GlobalBounds
variable {F:Type*} [Field F]
noncomputable def wdegBi (wY:ℕ)(f:BiPoly F):ℕ:=
 f.support.sup fun j=>(f.coeff j).natDegree+j*wY
lemma uoe(wY W:ℕ)(f:BiPoly F):
  wdegBi wY f<=W↔∀ j i,((f.coeff j).coeff i≠0)->i+j*wY<=W:=by
 unfold wdegBi;rw[Finset.sup_le_iff]
 constructor
 ·intro h j i a
  have b:j∈f.support:=Polynomial.mem_support_iff.mpr (fun d=>a (by simp[d]))
  have e:i<=(f.coeff j).natDegree:=Polynomial.le_natDegree_of_ne_zero a
  have:=h j b;omega
 ·intro h j b
  have c:f.coeff j≠0:=Polynomial.mem_support_iff.mp b
  have a:(f.coeff j).coeff (f.coeff j).natDegree≠0:=Polynomial.leadingCoeff_ne_zero.mpr c
  exact h j _ a
lemma hTG{wY W:ℕ}{Fpoly:ContactPoly F}(b:wdeg wY Fpoly<=W)(k:ℕ):
  wdegBi wY (Fpoly.coeff k)<=W-k*(wY-1):=by
 rw[uoe];intro j i a
 have c:=(ug4 wY W Fpoly).mp b k j i a
 omega
