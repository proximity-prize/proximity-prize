import ProximityPrize.SubmissionLower.SliceLocal7049
import ProximityPrize.SubmissionLower.Asymmetric7029

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false


/-! The two blocks may carry different degree bounds and jet depths. -/

namespace Koala7000.Plucker.Sliced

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


theorem block
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (D : PoleData h) (Crt : CRTLift D)
    (i : Fin 2) (Lpole Dcap w t u g A₀ A₁ : ℕ)
    {U : Submodule L Source2} [Module.Finite L U]
    (hU : U ≤ TriRectAmbient Dcap w t u A₀ A₁) :
    let A_act := if i = 0 then A₀ else A₁
    let A_oth := if i = 0 then A₁ else A₀
    Module.finrank L U ≤
      (A_oth + 1) * h * ((A_act + 1) * Lpole * triCount Dcap w t u -
        total A_act Lpole Dcap w t u g) +
      Module.finrank L (U ⊓ singleBlockPoleSliceSpace Crt i Lpole g : Submodule L Source2) := by
  let A_act := if i = 0 then A₀ else A₁
  exact singleBlockPole_codim_le_of_simple hlo hhi D Crt i Lpole Dcap w t u g A₀ A₁ hU
    (total A_act Lpole Dcap w t u g)
    (fun a b c' hb => localSum GenericField i A_act Lpole Dcap w t u g a b c' hb)

theorem loss (A D w t u g : ℕ) :
    (((A + 1) * (D + w) * triCount D w t u - total A (D+w) D w t u g : ℕ) : ℤ) ≤
    (A + 1 : ℤ) * (D + w) * triCount D w t u - total A (D+w) D w t u g := by
  have hbd : total A (D+w) D w t u g ≤ (A+1)*(D+w)*triCount D w t u := by
    have h1 := localSum L 0 A (D + w) D w t u g 0 1 0 one_ne_zero
    have ⟨hfin_s, hdim_s⟩ := singleSeedSlice_finite_and_finrank L 0 A (D + w) D w t u
    haveI := hfin_s
    exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
  rw [Nat.cast_sub hbd]
  push_cast
  exact le_rfl

set_option maxSynthPendingDepth 16 in
theorem one
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S T k D w t u g A : ℕ)
    (hpos : 0 < ((A + 1 : ℤ) * ((S : ℤ) * T * triCount D w t u - (k : ℤ) * triDegreeSum D w t u +
        triIndexSum D w t u - (Fintype.card I : ℤ) * triRank S D w t u) +
      (h : ℤ) * total A (D+w) D w t u g)) :
    ∃ P : Source2, P ≠ 0 ∧
      P ∈ TriWeightedAmbient D w t u A 0 k (S * T + h * (D + w)) ∧
      P ∈ physical2 word S ∧
      P ∈ singleBlockPoleSliceSpace Crt 0 (D + w) g := by
  let Amb := TriWeightedAmbient D w t u A 0 k (S * T + h * (D + w))
  have ⟨hfin_Amb, hdim_Amb⟩ := triWeightedAmbient_finite_and_finrank D w t u A 0 k (S * T + h * (D + w))
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source2 := Amb ⊓ physical2 word S
  have hcodim1 := triPhysical_codim_le (S := S) (triWeightedAmbient_le_rect D w t u A 0 k (S * T + h * (D + w))) word
  haveI : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ TriRectAmbient D w t u A 0 :=
    inf_le_left.trans (triWeightedAmbient_le_rect D w t u A 0 k (S * T + h * (D + w)))
  have hcodim2 := block hlo hhi Dpole Crt 0 (D + w) D w t u g A 0 hU1_le
  simp only [↓reduceIte, zero_add, one_mul] at hcodim2
  let U2 : Submodule L Source2 := U1 ⊓ singleBlockPoleSliceSpace Crt 0 (D + w) g
  have hU2_pos : 0 < Module.finrank L U2 := by
    have hsub_le := loss A D w t u g
    have h1 : (Module.finrank L Amb : ℤ) ≤
        (Fintype.card I : ℤ) * ((A + 1 : ℤ) * triRank S D w t u) +
        (h : ℤ) * (((A + 1) * (D + w) * triCount D w t u -
          total A (D+w) D w t u g : ℕ) : ℤ) +
        (Module.finrank L U2 : ℤ) := by
      have hc1 : (Module.finrank L Amb : ℤ) ≤
          (Fintype.card I : ℤ) * ((A + 1 : ℤ) * 1 * triRank S D w t u) + (Module.finrank L U1 : ℤ) := by
        exact_mod_cast hcodim1
      have hc2 : (Module.finrank L U1 : ℤ) ≤
          (h : ℤ) * (((A + 1) * (D + w) * triCount D w t u -
            total A (D+w) D w t u g : ℕ) : ℤ) +
          (Module.finrank L U2 : ℤ) := by
        exact_mod_cast hcodim2
      linarith
    have h2 : (h : ℤ) * (((A + 1) * (D + w) * triCount D w t u -
          total A (D+w) D w t u g : ℕ) : ℤ) ≤
        (h : ℤ) * ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          total A (D+w) D w t u g) :=
      mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg h)
    have hdim_Amb' : ((A + 1 : ℤ) * (((S : ℤ) * T + (h : ℤ) * (D + w)) * triCount D w t u -
        (k : ℤ) * triDegreeSum D w t u + triIndexSum D w t u)) ≤ (Module.finrank L Amb : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, zero_add, mul_one] using hdim_Amb
    have hpos_U2 : (0 : ℤ) < (Module.finrank L U2 : ℤ) := by linarith
    exact_mod_cast hpos_U2
  have hnt : Nontrivial U2 := Module.nontrivial_of_finrank_pos hU2_pos
  obtain ⟨⟨P, hP⟩, hne⟩ := exists_ne (0 : U2)
  exact ⟨P, fun h0 => hne (Subtype.ext h0), hP.1.1, hP.1.2, hP.2⟩


set_option maxSynthPendingDepth 16 in
theorem two
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S T k D w t u g f A B : ℕ)
    (hpos : 0 < ((A + 1 : ℤ) * (B + 1 : ℤ) *
        ((S : ℤ) * T * triCount D w t u - (k : ℤ) * triDegreeSum D w t u +
        triIndexSum D w t u - (Fintype.card I : ℤ) * triRank S D w t u) +
      (B + 1 : ℤ) * (h : ℤ) * total A (D+w) D w t u g +
      (A + 1 : ℤ) * (h : ℤ) * total B (D+w) D w t u f)) :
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
  have hcodim2 := block hlo hhi Dpole Crt 0 (D + w) D w t u g A B hU1_le
  simp only [↓reduceIte] at hcodim2
  let U2 : Submodule L Source2 := U1 ⊓ singleBlockPoleSliceSpace Crt 0 (D + w) g
  haveI : Module.Finite L U2 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU2_le : U2 ≤ TriRectAmbient D w t u A B := inf_le_left.trans hU1_le
  have hcodim3 := block hlo hhi Dpole Crt 1 (D + w) D w t u f A B hU2_le
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hcodim3
  let U3 : Submodule L Source2 := U2 ⊓ singleBlockPoleSliceSpace Crt 1 (D + w) f
  have hsub (A g : ℕ) := loss A D w t u g
  have hU3_pos : 0 < Module.finrank L U3 := by
    have hc1 : (Module.finrank L Amb : ℤ) ≤
        (Fintype.card I : ℤ) * (((A + 1 : ℤ) * (B + 1 : ℤ)) * triRank S D w t u) + (Module.finrank L U1 : ℤ) := by
      exact_mod_cast hcodim1
    have hc2 : (Module.finrank L U1 : ℤ) ≤
        ((B + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
          total A (D+w) D w t u g : ℕ) : ℤ) +
        (Module.finrank L U2 : ℤ) := by
      exact_mod_cast hcodim2
    have hc3 : (Module.finrank L U2 : ℤ) ≤
        ((A + 1 : ℤ) * (h : ℤ)) * (((B + 1) * (D + w) * triCount D w t u -
          total B (D+w) D w t u f : ℕ) : ℤ) +
        (Module.finrank L U3 : ℤ) := by
      exact_mod_cast hcodim3
    have h2 : ((B + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
          total A (D+w) D w t u g : ℕ) : ℤ) ≤
        ((B + 1 : ℤ) * (h : ℤ)) * ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          total A (D+w) D w t u g) :=
      mul_le_mul_of_nonneg_left (hsub A g) (by positivity)
    have h3 : ((A + 1 : ℤ) * (h : ℤ)) * (((B + 1) * (D + w) * triCount D w t u -
          total B (D+w) D w t u f : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * (h : ℤ)) * ((B + 1 : ℤ) * (D + w) * triCount D w t u -
          total B (D+w) D w t u f) :=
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


end
end Koala7000.Plucker.Sliced
