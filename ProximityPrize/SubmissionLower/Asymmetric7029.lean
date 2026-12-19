import ProximityPrize.SubmissionLower.Plucker25P

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false


/-! The two blocks may carry different degree bounds and jet depths. -/

namespace Koala7000.Plucker

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open K1_14_1_7 (Parameter GenericField Seed SeedFrac Exponent specialPoint genericPoint
  liftAt residue)
open K1_14_1_7_3 (BlockLift blockLift movingBlock movingBlock_spec movingBlock_degree
  generic_injective constGeneric genericBlock deriv_eval_ne_zero constant_eval_ne_zero
  generic_den generic_centre other_invol sum_other specialSeed seedEmbed seedEmbed_ne_zero)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open scoped Polynomial BigOperators

set_option maxSynthPendingDepth 16 in
theorem exists_rectangular_donor
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S T k D w t u g f A B : ℕ)
    (hpos : 0 < ((A + 1 : ℤ) * (B + 1 : ℤ) *
        ((S : ℤ) * T * triCount D w t u - (k : ℤ) * triDegreeSum D w t u +
        triIndexSum D w t u - (Fintype.card I : ℤ) * triRank S D w t u) +
      (B + 1 : ℤ) * (h : ℤ) * ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) +
      (A + 1 : ℤ) * (h : ℤ) * ((B + 1 : ℤ) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f))) :
    ∃ P : Source2, P ≠ 0 ∧
      P ∈ TriWeightedAmbient D w t u A B k (S * T + 2 * h * (D + w)) ∧
      P ∈ physical2 word S ∧
      P ∈ singleBlockPoleSliceSpace Crt 0 (D + w) g ∧
      P ∈ singleBlockPoleSliceSpace Crt 1 (D + w) f := by
  let Amb := TriWeightedAmbient D w t u A B k (S * T + 2 * h * (D + w))
  have ⟨hfin_Amb, hdim_Amb⟩ := triWeightedAmbient_finite_and_finrank D w t u A B k (S * T + 2 * h * (D + w))
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source2 := Amb ⊓ physical2 word S
  have hcodim1 := triPhysical_codim_le (S := S) (triWeightedAmbient_le_rect D w t u A B k (S * T + 2 * h * (D + w))) word
  haveI : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ TriRectAmbient D w t u A B :=
    inf_le_left.trans (triWeightedAmbient_le_rect D w t u A B k (S * T + 2 * h * (D + w)))
  have hcodim2 := singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D + w) D w t u g A B hU1_le
  simp only [↓reduceIte] at hcodim2
  let U2 : Submodule L Source2 := U1 ⊓ singleBlockPoleSliceSpace Crt 0 (D + w) g
  haveI : Module.Finite L U2 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU2_le : U2 ≤ TriRectAmbient D w t u A B := inf_le_left.trans hU1_le
  have hcodim3 := singleBlockPole_codim_le hlo hhi Dpole Crt 1 (D + w) D w t u f A B hU2_le
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hcodim3
  let U3 : Submodule L Source2 := U2 ⊓ singleBlockPoleSliceSpace Crt 1 (D + w) f
  have hsub (A g : ℕ) : (((A + 1) * (D + w) * triCount D w t u - ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) := by
    set P0 := (A + 1) * pluckerU D w t u (D + w) g
    set G0 := pluckerG D w t u (D + w) g
    set M0 := (A + 1) * (D + w) * triCount D w t u
    have hbd : P0 - G0 ≤ M0 := by
      have h1 := simple_pole_kernel_finrank_ge L 0 A (D + w) D w t u g 0 1 0 one_ne_zero
      have ⟨hfin_s, hdim_s⟩ := singleSeedSlice_finite_and_finrank L 0 A (D + w) D w t u
      haveI := hfin_s
      exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
    change ((M0 - (P0 - G0) : ℕ) : ℤ) ≤ _
    have hP0 : (P0 : ℤ) = (A + 1 : ℤ) * pluckerU D w t u (D + w) g := by simp [P0]
    have hM0 : (M0 : ℤ) = (A + 1 : ℤ) * (D + w) * triCount D w t u := by simp [M0]
    rw [← hP0, ← hM0]; omega
  have hU3_pos : 0 < Module.finrank L U3 := by
    have hc1 : (Module.finrank L Amb : ℤ) ≤
        (Fintype.card I : ℤ) * (((A + 1 : ℤ) * (B + 1 : ℤ)) * triRank S D w t u) + (Module.finrank L U1 : ℤ) := by
      exact_mod_cast hcodim1
    have hc2 : (Module.finrank L U1 : ℤ) ≤
        ((B + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) +
        (Module.finrank L U2 : ℤ) := by
      exact_mod_cast hcodim2
    have hc3 : (Module.finrank L U2 : ℤ) ≤
        ((A + 1 : ℤ) * (h : ℤ)) * (((B + 1) * (D + w) * triCount D w t u -
          ((B + 1) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f) : ℕ) : ℤ) +
        (Module.finrank L U3 : ℤ) := by
      exact_mod_cast hcodim3
    have h2 : ((B + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
        ((B + 1 : ℤ) * (h : ℤ)) * ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) :=
      mul_le_mul_of_nonneg_left (hsub A g) (by positivity)
    have h3 : ((A + 1 : ℤ) * (h : ℤ)) * (((B + 1) * (D + w) * triCount D w t u -
          ((B + 1) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f) : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * (h : ℤ)) * ((B + 1 : ℤ) * (D + w) * triCount D w t u -
          ((B + 1 : ℤ) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f)) :=
      mul_le_mul_of_nonneg_left (hsub B f) (by positivity)
    have hdim_Amb' : ((A + 1 : ℤ) * (B + 1 : ℤ)) *
        (((S : ℤ) * T + 2 * (h : ℤ) * (D + w)) * triCount D w t u -
          (k : ℤ) * triDegreeSum D w t u + triIndexSum D w t u) ≤ (Module.finrank L Amb : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hdim_Amb
    have hpos_U3 : (0 : ℤ) < (Module.finrank L U3 : ℤ) := by linarith
    exact_mod_cast hpos_U3
  have hnt : Nontrivial U3 := Module.nontrivial_of_finrank_pos hU3_pos
  obtain ⟨⟨P, hP⟩, hne⟩ := exists_ne (0 : U3)
  exact ⟨P, fun h0 => hne (Subtype.ext h0), hP.1.1.1, hP.1.1.2, hP.1.2, hP.2⟩

theorem evalAt2_zero_of_rectangular
    {h S T k D w t u g f A B : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole) (word : I → L)
    (hk : 2 ≤ k) (hW : 0 < S * T + 2 * h * (D + w))
    (hnode : ∀ i j, (Dpole.block i).eval (nodeL j) ≠ 0)
    {P : Source2}
    (hAmb : P ∈ TriWeightedAmbient D w t u A B k (S * T + 2 * h * (D + w)))
    (hPhys : P ∈ physical2 word S)
    (hPole0 : P ∈ singleBlockPoleSliceSpace Crt 0 (D + w) g)
    (hPole1 : P ∈ singleBlockPoleSliceSpace Crt 1 (D + w) f)
    (z : K) (Spoly : Polynomial K) (hres : MarkResidues Dpole z Spoly)
    (hdeg : (liftPoly Spoly).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly Spoly).eval (nodeL j) = word j)
    (r0 r1 : ℕ) (hr0 : r0 ≤ g) (hr1 : r1 ≤ f) :
    evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 P)) z Spoly = 0 := by
  set Q := sourceHasse2 1 r1 (sourceHasse2 0 r0 P)
  have hQdeg := evalAt2_natDegree_lt_of_triWeighted hk hW
    (sourceHasse2_mem_triWeightedAmbient 1 r1 (sourceHasse2_mem_triWeightedAmbient 0 r0 hAmb)) z Spoly hdeg
  have hQphys : Q ∈ physical2 word S :=
    mem_physical2_sourceHasse2 word S 1 r1 (mem_physical2_sourceHasse2 word S 0 r0 hPhys)
  have hQhit : ∀ j ∈ hits, (Polynomial.X - Polynomial.C (nodeL j)) ^ S ∣ evalAt2 Q z Spoly :=
    fun j hj => evalAt2_contact hQphys z Spoly j (hhits j hj)
  have hQpole0 : (Dpole.block 0) ^ (D + w) ∣ evalAt2 Q z Spoly := by
    have hP0' : sourceHasse2 1 r1 P ∈ singleBlockPoleSliceSpace Crt 0 (D + w) g :=
      sourceHasse2_other_mem_singleBlockPoleSliceSpace Crt 0 (D + w) g r1 hPole0
    have hcomm : Q = sourceHasse2 0 r0 (sourceHasse2 1 r1 P) := sourceHasse2_comm 1 0 r1 r0 P
    rw [hcomm]
    exact evalAt2_single_pole Crt 0 (mem_singleBlockPoleSpace_of_sliceSpace Crt 0 (D + w) g hP0') hres r0 hr0
  have hQpole1 : (Dpole.block 1) ^ (D + w) ∣ evalAt2 Q z Spoly := by
    have hP1' : sourceHasse2 0 r0 P ∈ singleBlockPoleSliceSpace Crt 1 (D + w) f :=
      sourceHasse2_other_mem_singleBlockPoleSliceSpace Crt 1 (D + w) f r0 hPole1
    exact evalAt2_single_pole Crt 1 (mem_singleBlockPoleSpace_of_sliceSpace Crt 1 (D + w) f hP1') hres r1 hr1
  have hQpole : (poleProduct Dpole) ^ (D + w) ∣ evalAt2 Q z Spoly := by
    rw [poleProduct, mul_pow]
    exact (Dpole.coprime.pow (m := D + w) (n := D + w)).mul_dvd hQpole0 hQpole1
  by_contra hne
  obtain ⟨R0, hR0⟩ := hQpole
  have hR0_ne : R0 ≠ 0 := fun h => hne (by rw [hR0, h, mul_zero])
  have hmonic : (poleProduct Dpole).Monic := (Dpole.monic 0).mul (Dpole.monic 1)
  have hDdeg : (poleProduct Dpole).natDegree = 2 * h := by
    rw [poleProduct, Polynomial.natDegree_mul (Dpole.monic 0).ne_zero (Dpole.monic 1).ne_zero,
      Dpole.degree 0, Dpole.degree 1]; omega
  have hR0_deg : R0.natDegree < S * T := by
    rw [hR0, Polynomial.natDegree_mul (pow_ne_zero _ hmonic.ne_zero) hR0_ne,
      Polynomial.natDegree_pow, hDdeg] at hQdeg
    have hcomm : (D + w) * (2 * h) = 2 * h * (D + w) := by ring
    omega
  have hroot (j : I) : IsCoprime (Polynomial.X - Polynomial.C (nodeL j)) (poleProduct Dpole) :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
      rw [Polynomial.dvd_iff_isRoot]
      simpa [Polynomial.IsRoot, poleProduct] using mul_ne_zero (hnode 0 j) (hnode 1 j))
  have hcontacts (j : I) (hj : j ∈ hits) : (Polynomial.X - Polynomial.C (nodeL j)) ^ S ∣ R0 :=
    (hroot j).pow.dvd_of_dvd_mul_left (hR0 ▸ hQhit j hj)
  have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  exact hR0_ne (K1_11.eq_zero_of_many_contacts hits nodeL hinj S R0 hcontacts
    (hR0_deg.trans_le (Nat.mul_le_mul_left S hcard)))

end

end Koala7000.Plucker
