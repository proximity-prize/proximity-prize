import ProximityPrize.SubmissionLower.ScalarGrade7000

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Zero-Hall-cut 70.15-bit order-two scalar source (`m = 100, B = 136, J = 42, C = 18`,
constant cap, prefix rank <= 1,618,627, surplus = +16,163,397 at `A = 179,438`). -/

namespace Koala7000.ScalarSource
open Koala7000.ScalarCore (source native_shape moments prefix_bound)
open Finset
open scoped BigOperators

def small7000 : i4.Source := ⟨123, 168, 53, 24, source.E⟩

theorem small7000_shape : i4.Rz small7000 :=
  ⟨native_shape.multiplicity, native_shape.top_pos, native_shape.index_top,
   native_shape.total_index, native_shape.characteristic, native_shape.support, native_shape.lower⟩

theorem small_equation (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small7000 Q ∧
      ∀ f ∈ i4.close 179293 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small7000 := small7000_shape
  have hw : small7000.m ≤ small7000.m * 179293 - i4.N * small7000.B := by decide
  have silent : i4.axY small7000 169 := by
    intro x hx hq
    have hb : x.q ≤ 168 := (native_shape.support x hx).1
    omega
  have pre : i4.aWw small7000 169 ≤ 3817962 := prefix_bound
  have hrank := (a9M.proof 179293 small7000 169 hs hw le_rfl silent).trans pre
  have hr := (cw9.proof 179293 small7000 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa 179293 small7000 hs hw
  have hc : small7000.E.card = 106875 := moments.1
  have hq : (∑ j ∈ small7000.E, j.q) = 10346000 := moments.2.1
  have hv : (∑ j ∈ small7000.E, j.v) = 3649000 := moments.2.2
  have hm : small7000.m = 123 := rfl
  have surplus : i4.n * 3817962 + i4.N * (∑ j ∈ small7000.E, j.q) <
      small7000.m * 179293 * small7000.E.card + ∑ j ∈ small7000.E, j.v := by
    rw [hc, hq, hv, hm]
    decide +kernel
  rw [← hdim] at surplus
  have hlt : i4.Vv 179293 small7000 w < Fintype.card (i4.apU 179293 small7000) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, i4.specializes (A := 179293) (s := small7000) (w := w) hwt hlocal⟩

#print axioms small_equation
end Koala7000.ScalarSource
