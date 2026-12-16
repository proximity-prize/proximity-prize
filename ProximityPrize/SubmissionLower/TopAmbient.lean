import ProximityPrize.SubmissionLower.TopMeasure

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
open K1_14_1 (ambient trueEligible)

private theorem choose_support {F : Source} (j i : ℕ) (n : (F.coeff j).coeff i ≠ 0) :
    ∃ a e, coeffAt F j i a e ≠ 0 := by
  by_contra! h
  apply n
  ext a e
  exact (h a e).trans (by simp)

private theorem choose_seed {p : SeedPoly} (hp : p ≠ 0) : ∃ e, p.coeff e ≠ 0 := by
  by_contra! h
  apply hp
  ext e
  exact (h e).trans (by simp)

theorem ambient_bound {F : Source} {h : ℕ} {s : Shape} {W : ℕ} (nf : F ≠ 0)
    (inside : F ∈ ambient h s W) :
    depth F ≤ s.B ∧ F.natDegree ≤ s.J ∧ height h F ≤ W+(s.B+s.J)*(2*h) := by
  have hit (j i a : ℕ) (e : Fin 2 →₀ ℕ) (ne : coeffAt F j i a e ≠ 0) :
      trueEligible h s W j i a e := by
    by_contra h'; exact ne (inside j i a e h')
  refine ⟨(depth_iff F _).mpr ?_,?_,(height_iff _ _ _).mpr ?_⟩
  · intro j i ni
    obtain ⟨a,e,no⟩ := choose_support j i ni
    exact (hit _ _ _ _ no).1
  · obtain ⟨a,e,no⟩ := choose_support (F:=F) F.natDegree F.leadingCoeff.natDegree
      (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nf))
    exact (hit _ _ _ _ no).2.1
  · intro j i a n
    obtain ⟨e,ne⟩ := choose_seed n
    have b := (hit j i a e ne).2.2.2
    have id : a + (i+j)*(131071+h) = a + (131071+h)*i + (131070+h)*j + j := by ring
    omega

theorem ambient_of_bound {F : Source} {h : ℕ} {s : Shape} {W : ℕ} (hz : depth F ≤ s.B)
    (hs : F.natDegree ≤ s.J) (hw : height h F ≤ W+(s.B+s.J)*(2*h))
    (he : ∀ j i a e, coeffAt F j i a e ≠ 0 → seedWeight e ≤ s.U) :
    F ∈ ambient h s W := by
  intro j i a e bad
  by_contra ne
  apply bad
  have ne₁ : ((F.coeff j).coeff i).coeff a ≠ 0 := by
    intro eq; apply ne;unfold coeffAt;rw [eq];simp
  have ne₂ : (F.coeff j).coeff i ≠ 0 := by intro eq; exact ne₁ (by rw [eq,coeff_zero])
  have ne₃ : F.coeff j ≠ 0 := by intro eq; exact ne₂ (by rw [eq,coeff_zero])
  refine ⟨(depth_iff _ _).mp hz j i ne₂,
    (le_natDegree_of_ne_zero ne₃).trans hs,he j i a e ne,?_⟩
  have h' := (height_iff _ _ _).mp hw j i a ne₁
  have id : a + (i+j)*(131071+h) = a + (131071+h)*i + (131070+h)*j + j := by ring
  omega

end
end Research6966.TopSlope
