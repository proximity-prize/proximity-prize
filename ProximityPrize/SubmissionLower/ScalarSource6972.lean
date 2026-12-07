import ProximityPrize.SubmissionLower.ScalarGrade6972

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

/-! Locked 69.72 order-two scalar source (`m = 63, B = 86, J = 26, C = 11`,
taper `cut(q) = 26 - (q - 78)/2`, prefix rank ≤ 263549, surplus = +56332). -/

namespace Koala6972.ScalarSource
open Koala6972.ScalarCore (source native_shape moments prefix_bound)
open Finset
open scoped BigOperators

def small6972 : i4.Source := ⟨63, 86, 26, 11, source.E⟩

theorem small6972_shape : i4.Rz small6972 :=
  ⟨native_shape.multiplicity, native_shape.top_pos, native_shape.index_top,
   native_shape.total_index, native_shape.characteristic, native_shape.support, native_shape.lower⟩

theorem small_equation (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small6972 Q ∧
      ∀ f ∈ i4.close 179711 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small6972 := small6972_shape
  have hw : small6972.m ≤ small6972.m * 179711 - i4.N * small6972.B := by decide
  have silent : i4.axY small6972 87 := by
    intro x hx hq
    have hb : x.q ≤ 86 := (native_shape.support x hx).1
    omega
  have pre : i4.aWw small6972 87 ≤ 263549 := prefix_bound
  have hrank := (a9M.proof 179711 small6972 87 hs hw le_rfl silent).trans pre
  have hr := (cw9.proof 179711 small6972 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa 179711 small6972 hs hw
  have hc : small6972.E.card = 14178 := moments.1
  have hq : (∑ j ∈ small6972.E, j.q) = 697582 := moments.2.1
  have hv : (∑ j ∈ small6972.E, j.v) = 234556 := moments.2.2
  have hm : small6972.m = 63 := rfl
  have surplus : i4.n * 263549 + i4.N * (∑ j ∈ small6972.E, j.q) <
      small6972.m * 179711 * small6972.E.card + ∑ j ∈ small6972.E, j.v := by
    rw [hc, hq, hv, hm]
    decide +kernel
  rw [← hdim] at surplus
  have hlt : i4.Vv 179711 small6972 w < Fintype.card (i4.apU 179711 small6972) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, i4.specializes (A := 179711) (s := small6972) (w := w) hwt hlocal⟩

#print axioms small_equation
end Koala6972.ScalarSource
