import ProximityPrize.SubmissionLower.ScalarGrade6973

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

/-! Locked 69.73 order-two scalar source (`m = 64, B = 87, J = 26, C = 12`,
taper `cut(q) = 26 - (q - 80)/2`, prefix rank ≤ 277554, surplus = +7170434). -/

namespace Koala6973.ScalarSource
open Koala6973.ScalarCore (source native_shape moments prefix_bound)
open Finset
open scoped BigOperators

def small6973 : i4.Source := ⟨64, 87, 26, 12, source.E⟩

theorem small6973_shape : i4.Rz small6973 :=
  ⟨native_shape.multiplicity, native_shape.top_pos, native_shape.index_top,
   native_shape.total_index, native_shape.characteristic, native_shape.support, native_shape.lower⟩

theorem small_equation (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small6973 Q ∧
      ∀ f ∈ i4.close 179701 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small6973 := small6973_shape
  have hw : small6973.m ≤ small6973.m * 179701 - i4.N * small6973.B := by decide
  have silent : i4.axY small6973 88 := by
    intro x hx hq
    have hb : x.q ≤ 87 := (native_shape.support x hx).1
    omega
  have pre : i4.aWw small6973 88 ≤ 277554 := prefix_bound
  have hrank := (a9M.proof 179701 small6973 88 hs hw le_rfl silent).trans pre
  have hr := (cw9.proof 179701 small6973 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa 179701 small6973 hs hw
  have hc : small6973.E.card = 14605 := moments.1
  have hq : (∑ j ∈ small6973.E, j.q) = 726355 := moments.2.1
  have hv : (∑ j ∈ small6973.E, j.v) = 243695 := moments.2.2
  have hm : small6973.m = 64 := rfl
  have surplus : i4.n * 277554 + i4.N * (∑ j ∈ small6973.E, j.q) <
      small6973.m * 179701 * small6973.E.card + ∑ j ∈ small6973.E, j.v := by
    rw [hc, hq, hv, hm]
    decide +kernel
  rw [← hdim] at surplus
  have hlt : i4.Vv 179701 small6973 w < Fintype.card (i4.apU 179701 small6973) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, i4.specializes (A := 179701) (s := small6973) (w := w) hwt hlocal⟩

#print axioms small_equation
end Koala6973.ScalarSource
