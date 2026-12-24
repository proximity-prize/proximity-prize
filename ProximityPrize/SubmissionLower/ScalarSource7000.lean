import ProximityPrize.SubmissionLower.ScalarGrade7000

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.64 bits. The order-two box (752, 1025, 331, 151)
has prefix rank at most 5130103105 and surplus 982255776 for agreement 178818. -/

namespace Koala7000.ScalarSource
open Koala7000.ScalarCore (source native_shape moments prefix_bound)
open Finset
open scoped BigOperators

def small7000 : i4.Source := ⟨752, 1025, 331, 151, source.E⟩

theorem small7000_shape : i4.Rz small7000 :=
  ⟨native_shape.multiplicity, native_shape.top_pos, native_shape.index_top,
   native_shape.total_index, native_shape.characteristic, native_shape.support, native_shape.lower⟩

theorem small_equation (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small7000 Q ∧
      PolynomialDifferential.differentialWeightedDegree i4.N Q < small7000.m * 178818 ∧
      ∀ f ∈ i4.close 178818 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small7000 := small7000_shape
  have hw : small7000.m ≤ small7000.m * 178818 - i4.N * small7000.B := by decide
  have silent : i4.axY small7000 1026 := by
    intro x hx hq
    have hb : x.q ≤ 1025 := (native_shape.support x hx).1
    omega
  have pre : i4.aWw small7000 1026 ≤ 5130103105 := prefix_bound
  have hrank := (a9M.proof 178818 small7000 1026 hs hw le_rfl silent).trans pre
  have hr := (cw9.proof 178818 small7000 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa 178818 small7000 hs hw
  have hc : small7000.E.card = 23674076 := moments.1
  have hq : (∑ j ∈ small7000.E, j.q) = 14027956120 := moments.2.1
  have hv : (∑ j ∈ small7000.E, j.v) = 5073747080 := moments.2.2
  have hm : small7000.m = 752 := rfl
  have surplus : i4.n * 5130103105 + i4.N * (∑ j ∈ small7000.E, j.q) <
      small7000.m * 178818 * small7000.E.card + ∑ j ∈ small7000.E, j.v := by
    rw [hc, hq, hv, hm]
    decide +kernel
  rw [← hdim] at surplus
  have hlt : i4.Vv 178818 small7000 w < Fintype.card (i4.apU 178818 small7000) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, hwt, i4.specializes (A := 178818) (s := small7000) (w := w) hwt hlocal⟩

end Koala7000.ScalarSource
