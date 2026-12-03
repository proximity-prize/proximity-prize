import ProximityPrize.SubmissionLower.ScalarTaperGrade
import ProximityPrize.SubmissionLower.DdA3
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false
namespace Koala6971.ScalarTaper
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox Surplus SilentTail RankCertificate)
open Finset
open scoped BigOperators
theorem small_equation (w : CJ0.Node → CJ0.K) :
    ∃ Q, CJ0.OrderTwo R6970Scalar84Rank.source Q ∧ ∀ f ∈ CJ0.close 179720 w,
      PolynomialDifferential.differentialSpecialization Q f = 0 := by
  let mirror : i4.Source := ⟨62,84,26,11,source.E⟩
  have hs : i4.Rz mirror := ⟨native_shape.multiplicity, native_shape.top_pos,
    native_shape.index_top, native_shape.total_index, native_shape.characteristic,
    native_shape.support, native_shape.lower⟩
  have hw : mirror.m ≤ mirror.m*179720-i4.N*mirror.B := by decide
  have silent : i4.axY mirror 85 := by
    intro x hx hq
    have hb : x.q ≤ 84 := (native_shape.support x hx).1
    omega
  have pre : i4.aWw mirror 85 ≤ 253923 := prefix_bound
  have hrank := (a9M.proof 179720 mirror 85 hs hw le_rfl silent).trans pre
  have hr := (cw9.proof 179720 mirror hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa 179720 mirror hs hw
  change Fintype.card (i4.apU 179720 mirror) + CJ0.N*(∑ j∈source.E,j.q) =
      source.m*179720*source.E.card + ∑ j∈source.E,j.v at hdim
  have surplus : CJ0.n*253923 + CJ0.N*(∑ j∈source.E,j.q) <
      source.m*179720*source.E.card + ∑ j∈source.E,j.v := by
    rw [moments.1, moments.2.1, moments.2.2]
    decide +kernel
  change i4.Vv 179720 mirror w ≤ CJ0.n * 253923 at hr
  rw [← hdim] at surplus
  have hlt : i4.Vv 179720 mirror w < Fintype.card (i4.apU 179720 mirror) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q,hQ,hwt,hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q,hQ,i4.specializes (A := 179720) (s := mirror) (w := w) hwt hlocal⟩
#print axioms small_equation
end Koala6971.ScalarTaper
