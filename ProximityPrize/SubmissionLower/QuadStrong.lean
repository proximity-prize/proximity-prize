import ProximityPrize.SubmissionLower.QuadRead
import ProximityPrize.SubmissionLower.QuadFiberCount
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose
import Mathlib.Algebra.MvPolynomial.PDeriv
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor
open Finset Polynomial
open MvPolynomial (degreeOf_add_le degreeOf_C_mul_le degreeOf_pow_le degreeOf_mul_le degreeOf_sub_le degreeOf_sum_le degreeOf_C degreeOf_X)
open scoped Classical
variable{k Φ:Type} [Field k][Field Φ]
local notation "mX" => MvPolynomial.X
local notation "mC" => MvPolynomial.C
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
private theorem peel(r:Φ)(n:ℕ){P:Polynomial Φ}
  (h:∀j<n,(taylor r P).coeff j=0):
  (X-C r)^n∣P:=by
 have he:X^n∣taylor r P:=X_pow_dvd_iff.mpr h
 obtain⟨R,hr⟩:=he
 refine⟨taylor (-r) R,?_⟩
 have ht:=congrArg (taylor (-r)) hr
 simpa only[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_X_pow,
  map_neg,sub_eq_add_neg] using ht

private theorem row_eq(κ:k →+* Φ)(ξ:k)(q:ℕ)(R:ℕ→ Polynomial k)
  (z:k)(n:ℕ):
  (taylor (κ ξ) ((∑j∈range q,R j*C z^j).map κ)).coeff n =
   ((∑j∈range q,C ((taylor ξ (R j)).coeff n)*X^j).map κ).eval (κ z):=by
 rw[←map_taylor,coeff_map]
 simp only[map_sum,finsetSum_coeff,taylor_mul,taylor_pow,taylor_C,←map_pow C,
  coeff_mul_C,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,
  map_C,map_X,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
 simp


def PencilRowsOf(N q A B:ℕ)(κ:k →+* Φ)(ξ:k)(U V:Polynomial Φ)(P:Form k):Prop:=
 ∃R:ℕ→ℕ→ℕ→ Polynomial k,
  (∀z yr₀,sample z yr₀ P= ∑a∈range (A+1), ∑b∈range (B+1), ∑j∈range q,
   R a b j*yr₀^a*yr₀.derivative^b*(C z)^j) ∧
  ∀a<(A+1), ∀b<(B+1), ∀n<N,Quad.Pencil U V
   ((∑j∈range q,C ((taylor ξ (R a b j)).coeff n)*X^j).map κ)


abbrev PencilRows(κ:k →+* Φ) (ξ:k) (U V:Polynomial Φ) (P:Form k):=
 PencilRowsOf 132163 360 85 30 κ ξ U V P


end Aster71.Plane.QuadTaylor
end
noncomputable section
namespace Aster71.Plane.Quad
open MvPolynomial Aster71.Plane.QuadTaylor
variable{k:Type} [Field k]
inductive AlgebraSpan(P Q:Form k):Form k→ Prop
 | of_left:AlgebraSpan P Q P
 | of_right:AlgebraSpan P Q Q
 | add {F G}:AlgebraSpan P Q F→ AlgebraSpan P Q G→ AlgebraSpan P Q (F+G)
 | sub {F G}:AlgebraSpan P Q F→ AlgebraSpan P Q G→ AlgebraSpan P Q (F-G)
 | deriv {F}:AlgebraSpan P Q F→ AlgebraSpan P Q (pderiv 2 F)
 | side_step {F}:AlgebraSpan P Q F→ AlgebraSpan P Q (pderiv 0 F+MvPolynomial.X 2*pderiv 1 F)
 | mul_left {R F}:degreeOf 3 R=0→ AlgebraSpan P Q F→ AlgebraSpan P Q (R*F)
 | cancel_left {R F}:degreeOf 3 R=0→R≠0→ AlgebraSpan P Q (R*F)→ AlgebraSpan P Q F

def StrongRows(P Q:Form k):Prop:=
 ∀ξ:k, ∃(L:Type) (_:Field L) (κ:k →+* L) (U V:Polynomial L),
  U≠0∧U.natDegree≤359∧V.natDegree≤359 ∧
   ∀F:Form k,AlgebraSpan P Q F→degreeOf 1 F≤250→degreeOf 2 F≤1 →
   degreeOf 3 F≤359→ PencilRowsOf 132163 360 250 1 κ ξ U V F

end Aster71.Plane.Quad
end
