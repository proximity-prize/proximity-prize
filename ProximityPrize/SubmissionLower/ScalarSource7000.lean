import ProximityPrize.SubmissionLower.ScalarGrade7000

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.45 bits. The order-two box (247, 336, 107, 49)
has prefix rank at most 59986237 and surplus 106096422 for agreement 179002. -/

namespace Koala7000.ScalarSource
open Koala7000.ScalarCore (source native_shape moments prefix_bound_7045)
open Finset
open scoped BigOperators

def small7000 : i4.Source := ⟨247, 336, 107, 49, source.E⟩

theorem small7000_shape : i4.Rz small7000 :=
  ⟨native_shape.multiplicity, native_shape.top_pos, native_shape.index_top,
   native_shape.total_index, native_shape.characteristic, native_shape.support, native_shape.lower⟩

theorem small_equation (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small7000 Q ∧
      ∀ f ∈ i4.close 179002 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small7000 := small7000_shape
  have hw : small7000.m ≤ small7000.m * 179002 - i4.N * small7000.B := by decide
  have silent : i4.axY small7000 337 := by
    intro x hx hq
    have hb : x.q ≤ 336 := (native_shape.support x hx).1
    omega
  have pre : i4.aWw small7000 337 ≤ 59986237 := prefix_bound_7045
  have hrank := (a9M.proof 179002 small7000 337 hs hw le_rfl silent).trans pre
  have hr := (cw9.proof 179002 small7000 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa 179002 small7000 hs hw
  have hc : small7000.E.card = 836325 := moments.1
  have hq : (∑ j ∈ small7000.E, j.q) = 162139375 := moments.2.1
  have hv : (∑ j ∈ small7000.E, j.v) = 57859625 := moments.2.2
  have hm : small7000.m = 247 := rfl
  have surplus : i4.n * 59986237 + i4.N * (∑ j ∈ small7000.E, j.q) <
      small7000.m * 179002 * small7000.E.card + ∑ j ∈ small7000.E, j.v := by
    rw [hc, hq, hv, hm]
    decide +kernel
  rw [← hdim] at surplus
  have hlt : i4.Vv 179002 small7000 w < Fintype.card (i4.apU 179002 small7000) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, i4.specializes (A := 179002) (s := small7000) (w := w) hwt hlocal⟩

#print axioms small_equation
end Koala7000.ScalarSource
