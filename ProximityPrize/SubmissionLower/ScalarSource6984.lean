import ProximityPrize.SubmissionLower.ScalarSource6978
import ProximityPrize.SubmissionLower.ScalarGrade6984

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

/-! The locked 69.83 order-two scalar source (`m = 77, B = 105, J = 32, C = 14`) at
agreement `179594` (69.84 bits).  Identical to `Koala6978.ScalarSource.small_equation`
except for the agreement and the sharper prefix rank `580536` from `ScalarGrade6984`.

Surplus: `77·179594·25650 + 525680 − (262144·580536 + 131071·1544890) = 33349006 > 0`.
(The same source with the old prefix rank `580719` has surplus `−14623346` here.)
The surplus stays positive for every agreement `≥ 179578`. -/

namespace Koala6984.ScalarSource
open Koala6978.ScalarCore (source native_shape moments)
open Koala6978.ScalarSource (small6978 small6978_shape)
open Finset
open scoped BigOperators

theorem small_equation (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small6978 Q ∧
      ∀ f ∈ i4.close 179594 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small6978 := small6978_shape
  have hw : small6978.m ≤ small6978.m * 179594 - i4.N * small6978.B := by decide
  have silent : i4.axY small6978 106 := by
    intro x hx hq
    have hb : x.q ≤ 105 := (native_shape.support x hx).1
    omega
  have pre : i4.aWw small6978 106 ≤ 580536 := Koala6984.ScalarCore.prefix_bound
  have hrank := (a9M.proof 179594 small6978 106 hs hw le_rfl silent).trans pre
  have hr := (cw9.proof 179594 small6978 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa 179594 small6978 hs hw
  have hc : small6978.E.card = 25650 := moments.1
  have hq : (∑ j ∈ small6978.E, j.q) = 1544890 := moments.2.1
  have hv : (∑ j ∈ small6978.E, j.v) = 525680 := moments.2.2
  have hm : small6978.m = 77 := rfl
  have surplus : i4.n * 580536 + i4.N * (∑ j ∈ small6978.E, j.q) <
      small6978.m * 179594 * small6978.E.card + ∑ j ∈ small6978.E, j.v := by
    rw [hc, hq, hv, hm]
    decide +kernel
  rw [← hdim] at surplus
  have hlt : i4.Vv 179594 small6978 w < Fintype.card (i4.apU 179594 small6978) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, i4.specializes (A := 179594) (s := small6978) (w := w) hwt hlocal⟩

#print axioms small_equation
end Koala6984.ScalarSource
