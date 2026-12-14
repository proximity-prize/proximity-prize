import ProximityPrize.SubmissionLower.DdA3
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.ScalarGrade6978

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

/-! Locked 69.82 order-two scalar source (`m = 77, B = 105, J = 32, C = 14`,
constant cap, prefix rank ≤ 580750, surplus = +14776140). -/

namespace Koala6978.ScalarSource
open Koala6978.ScalarCore (source native_shape moments prefix_bound)
open Finset
open scoped BigOperators

def small6978 : i4.Source := ⟨77, 105, 32, 14, source.E⟩

theorem small6978_shape : i4.Rz small6978 :=
  ⟨native_shape.multiplicity, native_shape.top_pos, native_shape.index_top,
   native_shape.total_index, native_shape.characteristic, native_shape.support, native_shape.lower⟩

theorem small_equation (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small6978 Q ∧
      ∀ f ∈ i4.close 179613 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small6978 := small6978_shape
  have hw : small6978.m ≤ small6978.m * 179613 - i4.N * small6978.B := by decide
  have silent : i4.axY small6978 106 := by
    intro x hx hq
    have hb : x.q ≤ 105 := (native_shape.support x hx).1
    omega
  have pre : i4.aWw small6978 106 ≤ 580750 := prefix_bound
  have hrank := (a9M.proof 179613 small6978 106 hs hw le_rfl silent).trans pre
  have hr := (cw9.proof 179613 small6978 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa 179613 small6978 hs hw
  have hc : small6978.E.card = 25650 := moments.1
  have hq : (∑ j ∈ small6978.E, j.q) = 1544890 := moments.2.1
  have hv : (∑ j ∈ small6978.E, j.v) = 525680 := moments.2.2
  have hm : small6978.m = 77 := rfl
  have surplus : i4.n * 580750 + i4.N * (∑ j ∈ small6978.E, j.q) <
      small6978.m * 179613 * small6978.E.card + ∑ j ∈ small6978.E, j.v := by
    rw [hc, hq, hv, hm]
    decide +kernel
  rw [← hdim] at surplus
  have hlt : i4.Vv 179613 small6978 w < Fintype.card (i4.apU 179613 small6978) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, i4.specializes (A := 179613) (s := small6978) (w := w) hwt hlocal⟩

#print axioms small_equation
end Koala6978.ScalarSource
