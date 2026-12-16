import ProximityPrize.SubmissionLower.ThinPole
import ProximityPrize.SubmissionLower.LowProbes89
import ProximityPrize.SubmissionLower.Oct86Count
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2

noncomputable section

open K1 (I K)
open K1_14 (L FX triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock otherBlock
  seedWeight)
open K1_14_1_7 (Seed SeedFrac Exponent residue SimplePoles Parameter GenericField
  specialPoint genericPoint liftAt RegularDeformation SeedWindow seedWindow_read
  specialization_rank_le)
open P0_10_1_1 (regular_deformation)
open K1_13_4_2_3 (canonical canonicalJet)
open K1_13_4_2_3_1 (canonical_C canonical_X canonical_support probe grade_probe_iff)
open scoped Polynomial BigOperators

open Oct86
theorem pole_clip87 {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (m B J U W xcap : ℕ)
    (hx : xcap ≤ U) (A : Submodule L Source2) [Module.Finite L A]
    (ha : A ≤ contacted2 h word m B J U W) (hc : ∀P∈A,Clipped2 xcap P) :
    Module.finrank L A ≤
      2*h*poleRows2 B J*area3 U xcap xcap + 2*h*(xcap+1)*momentN B J +
        Module.finrank L (complete2 Crt word m B J U W) := by
  classical
  obtain ⟨E⟩ := regular_deformation hpos hchar D Crt
  let d := Module.finrank L A
  let basis := Module.finBasis L A
  let P : Fin d → Source2 := fun k => basis k
  have hP (k : Fin d) : Shaped2 B J U (P k) := contacted2_shaped2 (ha (basis k).property)
  obtain ⟨n, M, hspecial, hgeneric⟩ := deformation_matrix2 E (Fin d) P hP
  let embed := genericPoint.comp (Polynomial.C (R := L))
  have hgen := simple_rank_leN E.genericPoles
    (fun k => mapSource2 embed (P k)) (fun k => shaped2_map embed (hP k)) hx (fun k => clipped2_map embed (hc _ (basis k).property)) _ hgeneric
  have hrank := (specialization_rank_le M).trans hgen
  let f := (M.map specialPoint).mulVecLin
  have hf : ∀ v : Fin d → L,
      Fintype.linearCombination L P v = ((basis.equivFun.symm v : A) : Source2) := by
    intro v
    rw [Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply]
    symm
    simpa only [map_smul, Submodule.subtype_apply, P] using
      map_sum A.subtype (fun k => v k • basis k) Finset.univ
  have hker_le : Module.finrank L (LinearMap.ker f) ≤
      Module.finrank L (complete2 Crt word m B J U W) := by
    let g : LinearMap.ker f →ₗ[L] complete2 Crt word m B J U W :=
      { toFun := fun v =>
          ⟨((basis.equivFun.symm v.1 : A) : Source2),
            ha (basis.equivFun.symm v.1).property,
            (poleTest2_iff_mem_poleSpace2 Crt _).mp (by
              rw [← hf v.1]
              exact (hspecial v.1).mp (LinearMap.mem_ker.mp v.2))⟩
        map_add' := fun u v => by
          apply Subtype.ext
          change ((basis.equivFun.symm (u.1 + v.1) : A) : Source2) = _
          rw [map_add]; rfl
        map_smul' := fun c v => by
          apply Subtype.ext
          change ((basis.equivFun.symm (c • v.1) : A) : Source2) = _
          rw [map_smul]; rfl }
    have hinj : Function.Injective g := by
      intro u v huv
      apply Subtype.ext
      apply basis.equivFun.symm.injective
      apply Subtype.ext
      exact congrArg (fun x : complete2 Crt word m B J U W => (x : Source2)) huv
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hdim := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  change d ≤ _
  have hrf : Module.finrank L (LinearMap.range f) = (M.map specialPoint).rank := rfl
  omega


end
end Koala6971.Order2

