import ProximityPrize.SubmissionLower.Sky056

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.DivisorBox

open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {F : R} {g : Decoders} {w₀ : K}

/-- At jet index one, project the coefficients to the base field. If the
projection is a multiple of the original equation, differentiate along the
physical jets. Its second jet coefficient then certifies nondivisibility. -/
theorem prolong (hy : wt (idxF slots) F = 1) :
    ∃ V : R, ¬ F ∣ V ∧ wt (jetF slots) V ≤ wt (jetF slots) F ∧
      wt (idxF slots) V ≤ 2 ∧
      (∀ j : Fin 2, wt (seedF slots j) V ≤ wt (seedF slots j) F) ∧
      (∀ z : K, MvPolynomial.aeval (point g w₀ z) F = 0 →
        MvPolynomial.aeval (point g w₀ z) V = 0) := by
  have hw : degreeOf 2 F = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    intro m hm
    have h : m 1 + 2*m 2 ≤ 1 := (Finset.le_sup (f:=idxF slots) hm).trans hy.le
    omega
  have h₁ : planeY F = 1 := by
    have he : wt (idxF slots) F = planeY F := by
      apply le_antisymm
      · apply Finset.sup_le
        intro m hm
        change m 1 + 2*m 2 ≤ degreeOf 1 F
        rw [Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hw.le m hm)]
        exact degreeOf_le_iff.mp le_rfl m hm
      · apply degreeOf_le_iff.mpr
        intro m hm
        exact (Nat.le_add_right (m 1) (2*m 2)).trans (Finset.le_sup (f:=idxF slots) hm)
    exact he.symm.trans hy
  have hf : F ≠ 0 := by
    intro hz
    rw [hz] at h₁
    simp [planeY] at h₁
  obtain ⟨H,l⟩ := Flow.choose_lift hf
  have hs : Ruling.Bound H (wt (jetF slots) F) 1 (fun j => wt (seedF slots j) F) := by
    apply Ruling.bound_raw.mpr
    apply (box_mem slots).mpr
    have hi : wt (idxF slots) (includeRaw H) ≤ wt (idxF slots) F := Finset.sup_mono l.small
    exact ⟨Finset.sup_mono l.small,hi.trans hy.le,fun _ => Finset.sup_mono l.small⟩
  by_cases hd : F ∣ includeRaw H
  · obtain ⟨_,hn⟩ := l.regular (by omega) (by rw [h₁];decide) hw hd
    have hfree := (l.fits hw).free
    have hk := (box_mem slots).mp (Ruling.bound_raw.mp hs.move)
    refine ⟨includeRaw (Flow.move H),?_,hk.1,hk.2.1,hk.2.2,?_⟩
    · rintro ⟨Q,hQ⟩
      apply hn
      have hz : pderiv 2 F = 0 := pderiv_eq_zero_of_notMem_vars
        (fun h => mem_vars_iff_degreeOf_ne_zero.mp h hw)
      have he : pderiv 2 (includeRaw (Flow.move H)) = includeRaw (Flow.slope H) := by
        rw [includeRaw,pderiv_map,Ruling.active_slope hfree]
      rw [←he,hQ]
      simp only [Derivation.leibniz,smul_eq_mul,hz,mul_zero,add_zero,zero_add]
      exact dvd_mul_right _ _
    intro z hz
    rw [raw_eval,move_eval _ _ _ _ hfree,l.zeros g w₀ z hz,dX_zero,map_zero]
  have hk := (box_mem slots).mp (Ruling.bound_raw.mp hs)
  refine ⟨includeRaw H,hd,hk.1,hk.2.1.trans (by decide),hk.2.2,?_⟩
  intro z hz
  rw [raw_eval,l.zeros g w₀ z hz,map_zero]

end Iris71.Geo.DivisorBox
end
end
