import ProximityPrize.SubmissionLower.Oct86Aux
import ProximityPrize.SubmissionLower.R6966ProofPhysicalHelperTariff
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false

namespace Research6966.TopSlope
open Polynomial Finset
open K1_14 (Jet L Shape FX)
open K1_14_1 (SeedPoly SeedField Source RawSource PoleData CRTLift centerEval jetConstant
  atPhysical rawBlock forward poleProduct nodeL seedWeight coeffAt)
open K1_14_1_4 (doubleMap evalRaw centerBase)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open KoalaRect (rectEvaluated rectComplete)
open scoped Polynomial
noncomputable section

theorem faithful : Function.Injective centerEval :=
  map_injective _ (map_injective _ PadeRawField.center_injective)

theorem model_image {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {G : Jet}
    (M : HelperPhysicalModel.Model Crt G)
    {F : Source} (assoc : Associated (centerEval F) G) :
    ∃ γ : Polynomial SeedField, γ ≠ 0 ∧ forward Crt F = jetConstant γ * M.raw := by
  let f := doubleMap evalRaw
  have inj : Function.Injective f := map_injective _ (map_injective _ PadeRawField.eval_injective)
  have mn := (map_ne_zero_iff _ inj).mpr M.primitive.ne_zero
  have ha : Associated (f (forward Crt F)) (f M.raw) := by
    unfold f
    rw [← K1_14_1_4.specialized_center, M.eq]
    have unit : IsUnit (jetConstant M.c : K1_14_3.SeedField[X][X]) :=
      isUnit_C.mpr (isUnit_C.mpr M.unit_c.isUnit)
    exact (assoc.map (K1_14_1_4.specialized Crt)).trans
      (associated_unit_mul_left _ _ unit).symm
  have hd : M.raw ∣ forward Crt F := by
    have hd' := PadeRawField.integral_power evalRaw PadeRawField.eval_injective
      (Q:=forward Crt F) M.primitive 1 (by rw [pow_one]; exact ha.dvd')
    rwa [pow_one] at hd'
  obtain ⟨Q,hQ⟩ := hd
  have hu : IsUnit (f Q) := by
    rw [hQ,map_mul] at ha
    obtain ⟨r,hr⟩ := ha.dvd
    have hr' : f M.raw * 1 = f M.raw * (f Q * r) := by rw [mul_one,←mul_assoc]; exact hr
    exact IsUnit.of_mul_eq_one r (mul_left_cancel₀ mn hr').symm
  obtain ⟨c,cu,eq⟩ := GlobalPrimitive.unit_constant hu
  let γ := (Q.coeff 0).coeff 0
  have id : evalRaw γ = c := by
    have co := congrArg (fun P => ((P : K1_14_3.SeedField[X][X]).coeff 0).coeff 0) eq
    simpa only [f,doubleMap,coe_mapRingHom,coeff_map,jetConstant,RingHom.comp_apply,
      coeff_C_zero] using co
  have idQ : Q = jetConstant γ := by
    apply inj
    rw [eq]
    simp [f, doubleMap,jetConstant,id]
  refine ⟨γ, ?_, ?_⟩
  · intro zero
    exact cu.ne_zero (id.symm.trans (by rw [zero,map_zero]))
  · rw [hQ,idQ,mul_comm]

theorem native {G : Jet} (irr : Irreducible G) (pos : 0 < G.natDegree) :
    ∃ F : Source, Prime F ∧ Associated (centerEval F) G ∧
      F.natDegree = G.natDegree ∧ ∀ Q : Source, G ∣ centerEval Q → F ∣ Q := by
  obtain ⟨F,fp,fa⟩ := PhysicalPrimitiveCoeffs.global_native irr.prime
  have ds : F.natDegree = G.natDegree := by
    have eq : (doubleMap centerBase F).natDegree = G.natDegree :=
      le_antisymm (natDegree_le_of_dvd fa.dvd irr.ne_zero)
        (natDegree_le_of_dvd fa.dvd' (fa.ne_zero_iff.mpr irr.ne_zero))
    change (F.map (mapRingHom centerBase)).natDegree = _ at eq
    rwa [natDegree_map_eq_of_injective (map_injective _ PadeRawField.center_injective)] at eq
  refine ⟨F,fp,fa,ds,?_⟩
  intro Q h
  exact GlobalPrimitive.descend_jet centerBase PadeRawField.center_injective
    PhysicalPrimitiveCoeffs.native_clears fp (by omega) (dvd_trans fa.dvd h)

end
end Research6966.TopSlope
