import ProximityPrize.SubmissionLower.Native110
import ProximityPrize.SubmissionLower.Persist110
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option maxSynthPendingDepth 24
namespace Oct86.Physical110
noncomputable section
open Finset Polynomial
open K1 (I)
open K1_14 (L FX Jet Seeds Shape)
open K1_14_1
open Research6966
open Research6966.PhysicalPrimitiveCoeffs (phys)
open scoped Polynomial
local notation (priority := high) "X" => Polynomial.X
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open Research6966.PadeNativeQuotient (axis axis_le axis_mul)
open K1_14_1_4 (centerBase doubleMap)
open KoalaRect (rectComplete rectEvaluated seedSupport)

theorem center_nz {P : Source} (hp : P ≠ 0) : centerEval P ≠ 0 := by
  intro hn
  change P.map (mapRingHom centerBase) = 0 at hn
  apply hp
  exact map_injective _ (map_injective _ PadeRawField.center_injective) (hn.trans (Polynomial.map_zero _).symm)

theorem center_degree (P : Source) : (centerEval P).natDegree = P.natDegree := by
  change (P.map (mapRingHom centerBase)).natDegree = P.natDegree
  rw [natDegree_map_eq_of_injective (map_injective _ PadeRawField.center_injective)]

theorem center_at_nonzero (P : Source) (j i a : ℕ) (e : Fin 2 →₀ ℕ)
    (nz : coeffAt P j i a e ≠ 0) :
    (((centerEval P).coeff j).coeff i).coeff e ≠ 0 := by
  classical
  let ξ := algebraMap L[X] FX (X : L[X])
  let g := (P.coeff j).coeff i
  let p : L[X] := ∑ b ∈ g.support, (C ((g.coeff b).coeff e) : L[X]) * X ^ b
  have ha : a ∈ g.support := by
    refine Polynomial.mem_support_iff.mpr ?_
    intro z
    apply nz
    change (g.coeff a).coeff e = 0
    simp [z]
  have pc : p.coeff a = (g.coeff a).coeff e := by
    unfold p
    rw [Polynomial.finsetSum_coeff]
    simp [Polynomial.coeff_C_mul_X_pow,ha]
  have pn : p ≠ 0 := by
    intro z
    apply nz
    change (g.coeff a).coeff e = 0
    rw [←pc,z, Polynomial.coeff_zero]
  have inj := IsFractionRing.injective L[X] FX
  suffices eq : (((centerEval P).coeff j).coeff i).coeff e = algebraMap L[X] FX p by
    rw [eq]
    exact (map_ne_zero_iff _ inj).mpr pn
  simp only [centerEval, Polynomial.coeff_mapAlgHom_apply]
  change (g.eval₂ (MvPolynomial.map (algebraMap L FX)) (MvPolynomial.C ξ)).coeff e = _
  rw [Polynomial.eval₂_eq_sum]
  unfold p
  simp only [Polynomial.sum,MvPolynomial.coeff_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro b hb
  rw [← map_pow, mul_comm, MvPolynomial.coeff_C_mul]
  change ξ^b * (MvPolynomial.map (algebraMap L FX) (g.coeff b)).coeff e = _
  rw [MvPolynomial.coeff_map,map_mul,map_pow,mul_comm]
  rfl

end
end Oct86.Physical110

