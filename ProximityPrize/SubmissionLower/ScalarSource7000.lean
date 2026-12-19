import ProximityPrize.SubmissionLower.ScalarGrade7000

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Zero-Hall-cut 70.20-bit order-two scalar source (`m = 138, B = 188, J = 59, C = 27`,
constant cap, prefix rank <= 5,928,047, surplus = +217,253,618 at `A = 179,244`). -/

namespace Koala7000.ScalarSource
open Koala7000.ScalarCore (source native_shape moments prefix_bound)
open Finset
open scoped BigOperators

def small7000 : i4.Source := ⟨138, 188, 59, 27, source.E⟩

theorem small7000_shape : i4.Rz small7000 :=
  ⟨native_shape.multiplicity, native_shape.top_pos, native_shape.index_top,
   native_shape.total_index, native_shape.characteristic, native_shape.support, native_shape.lower⟩

theorem small_equation (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small7000 Q ∧
      ∀ f ∈ i4.close 179244 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small7000 := small7000_shape
  have hw : small7000.m ≤ small7000.m * 179244 - i4.N * small7000.B := by decide
  have silent : i4.axY small7000 189 := by
    intro x hx hq
    have hb : x.q ≤ 188 := (native_shape.support x hx).1
    omega
  have pre : i4.aWw small7000 189 ≤ 5928047 := prefix_bound
  have hrank := (a9M.proof 179244 small7000 189 hs hw le_rfl silent).trans pre
  have hr := (cw9.proof 179244 small7000 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa 179244 small7000 hs hw
  have hc : small7000.E.card = 147378 := moments.1
  have hq : (∑ j ∈ small7000.E, j.q) = 15955324 := moments.2.1
  have hv : (∑ j ∈ small7000.E, j.v) = 5610374 := moments.2.2
  have hm : small7000.m = 138 := rfl
  have surplus : i4.n * 5928047 + i4.N * (∑ j ∈ small7000.E, j.q) <
      small7000.m * 179244 * small7000.E.card + ∑ j ∈ small7000.E, j.v := by
    rw [hc, hq, hv, hm]
    decide +kernel
  rw [← hdim] at surplus
  have hlt : i4.Vv 179244 small7000 w < Fintype.card (i4.apU 179244 small7000) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, i4.specializes (A := 179244) (s := small7000) (w := w) hwt hlocal⟩

#print axioms small_equation
end Koala7000.ScalarSource
