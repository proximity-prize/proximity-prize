import ProximityPrize.SubmissionLower.ScalarGrade6978

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

/-! Retargeted 69.79 order-two scalar source (`m = 66, B = 90, J = 28, C = 12`,
taper `cut(q) = 28 - (q - 81)/2`, prefix rank ≤ 329270, surplus = +2155). -/

namespace Koala6978.ScalarSource
open Koala6978.ScalarCore (source native_shape moments prefix_bound)
open Finset
open scoped BigOperators

def small6978 : i4.Source := ⟨66, 90, 28, 12, source.E⟩

theorem small6978_shape : i4.Rz small6978 :=
  ⟨native_shape.multiplicity, native_shape.top_pos, native_shape.index_top,
   native_shape.total_index, native_shape.characteristic, native_shape.support, native_shape.lower⟩

theorem small_equation (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small6978 Q ∧
      ∀ f ∈ i4.close 179643 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small6978 := small6978_shape
  have hw : small6978.m ≤ small6978.m * 179643 - i4.N * small6978.B := by decide
  have silent : i4.axY small6978 91 := by
    intro x hx hq
    have hb : x.q ≤ 90 := (native_shape.support x hx).1
    omega
  have pre : i4.aWw small6978 91 ≤ 329270 := prefix_bound
  have hrank := (a9M.proof 179643 small6978 91 hs hw le_rfl silent).trans pre
  have hr := (cw9.proof 179643 small6978 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa 179643 small6978 hs hw
  have hc : small6978.E.card = 16977 := moments.1
  have hq : (∑ j ∈ small6978.E, j.q) = 877165 := moments.2.1
  have hv : (∑ j ∈ small6978.E, j.v) = 302824 := moments.2.2
  have hm : small6978.m = 66 := rfl
  have surplus : i4.n * 329270 + i4.N * (∑ j ∈ small6978.E, j.q) <
      small6978.m * 179643 * small6978.E.card + ∑ j ∈ small6978.E, j.v := by
    rw [hc, hq, hv, hm]
    decide +kernel
  rw [← hdim] at surplus
  have hlt : i4.Vv 179643 small6978 w < Fintype.card (i4.apU 179643 small6978) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, i4.specializes (A := 179643) (s := small6978) (w := w) hwt hlocal⟩

#print axioms small_equation
end Koala6978.ScalarSource
