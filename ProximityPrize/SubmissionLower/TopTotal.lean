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
open K1_14 (Seeds)
open K1_14_1_4 (specialized)
open Pade (totalJet)
open PadeRank (Plane)

theorem degree_cap {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {N : Jet}
    (M : HelperPhysicalModel.Model Crt N) (nn : N ≠ 0) :
    ∀ j i, (M.raw.coeff j).coeff i ≠ 0 → i+j ≤ jetDegree N := by
  let f := algebraMap Seeds K1_14_3.SeedField
  let R := doubleMap evalRaw M.raw
  obtain ⟨a,b,u,d,an,form⟩ := K1_14_1_4.specialized_affine_form Crt
  have chart : specialized Crt N = PadeChart.chart a b u d (doubleMap f N) := by
    have id := RingHom.congr_fun form N
    change specialized Crt N = _ at id
    rw [id]
    change _ = (K1_14_1_4.substitute (RingHom.id _) _ _).comp (doubleMap f) N
    rw [K1_14_1_4.substitute_map,RingHom.id_comp]
  have fi := IsFractionRing.injective Seeds K1_14_3.SeedField
  have nz : doubleMap f N ≠ 0 :=
    (map_ne_zero_iff (doubleMap f) (map_injective _ (map_injective _ fi))).mpr nn
  have spec := K1_14_1_4.specialized_leading Crt nn
  have cn : (jetConstant M.c : Plane K1_14_3.SeedField) ≠ 0 :=
    C_ne_zero.mpr (C_ne_zero.mpr M.unit_c)
  have target : totalJet (specialized Crt N) ≤ jetDegree N := by
    have source := (PadeRank.mem_box nz (b:=jetDegree N+1) (j:=(doubleMap f N).natDegree+1)).mpr
      ⟨by rw [HelperWeightCap.native_total f fi];omega,lt_add_one _⟩
    have after := PadeChart.chart_box a b u d _ _ source
    rw [← chart] at after
    exact Nat.lt_succ_iff.mp ((PadeRank.mem_box spec.2.2).mp after).1
  have total : totalJet R ≤ jetDegree N := by
    have zero : totalJet (jetConstant M.c) = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply (Pade.totalJet_le _ _).mpr
      intro j i ne
      by_cases hj : j = 0
      · subst j; by_cases hi : i = 0
        · omega
        · exact False.elim (ne (by simp [jetConstant,coeff_C,hi]))
      · exact False.elim (ne (by simp [jetConstant,coeff_C,hj]))
    unfold R
    rwa [M.eq,Pade.totalJet_mul cn spec.2.2,zero,zero_add]
  intro j i ne
  have nz' : (R.coeff j).coeff i ≠ 0 := by
    simp only [R,doubleMap,coe_mapRingHom,coeff_map]
    exact (map_ne_zero_iff _ PadeRawField.eval_injective).mpr ne
  have le := (Pade.totalJet_le _ _).mp total j i nz'
  omega

end
end Research6966.TopSlope
