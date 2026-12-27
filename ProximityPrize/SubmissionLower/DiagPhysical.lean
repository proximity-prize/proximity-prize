-- Two-pole accounting adapted from SkyMass with physical contact imposed last.
import ProximityPrize.SubmissionLower.DiagStrip
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Diag
noncomputable section
open K1 (I)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Koala6971.Order2 (Source2 physical2 coeffAt2)
open Koala7000.TriNodeRank Koala7000.Plucker
open Atlas71.Physical (balance impose)
open scoped Classical

theorem contact_bound (S D w P k W c A B : ℕ) (word : I → L)
    (hw : 2*P ≤ w) (hd : w + 2*P ≤ D)
    (hs : 2*S + 8*P ≤ w + 2*D) (hW : D*k ≤ W+w)
    (U : Submodule L Source2) [Module.Finite L U]
    (hU : U ≤ TriWeightedAmbient D w w (w/2) A B (k+c) (W+c*(D+w)))
    (hmin : floorTop (D+w) c U) :
    36 * (Module.finrank L U : ℤ) + ((A : ℤ)+1)*(B+1)*rebate S D w P k W 0 ≤
      36 * ((Fintype.card I : ℤ) * ((A+1 : ℤ)*(B+1)*triRank S D w w (w/2)) +
          (Module.finrank L (U ⊓ physical2 word S : Submodule L Source2) : ℤ)) := by
  obtain ⟨V,hV,hcost,hkeep⟩ := remove_corner D A B w P k W P c (by omega) (by omega)
    le_rfl hW U hU hmin
  have : Module.Finite L V := Module.Finite.of_injective (Submodule.inclusion hV)
    (Submodule.inclusion_injective hV)
  have : Module.Finite L (cover S D w P P) := cover_finite _ _ _ _ _
  have hrect := (hV.trans hU).trans (triWeightedAmbient_le_rect D w w (w/2) A B (k+c) (W+c*(D+w)))
  have hcontact := cover_codim_le (S:=S) hrect word (cover S D w P P) (by
    intro F hF e a s hne
    have he : e ∈ F.support := by
      by_contra hn
      exact hne (by simp [coeffAt2, MvPolynomial.notMem_support_iff.mp hn])
    have ht : TriSupport D w w (w/2) e := by
      by_contra hn
      exact hne (hrect hF e a s (fun h => hn h.1))
    have hu : ∀ d ∈ F.support, d 1 + d 2 ≤ w := by
      intro d hd'
      have hn := Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd')
      obtain ⟨s',hs'⟩ := MvPolynomial.support_nonempty.mpr hn
      have hu : TriSupport D w w (w/2) d := by
        by_contra hnot
        exact MvPolynomial.mem_support_iff.mp hs'
          (hrect hF d _ s' (fun h => hnot h.1))
      unfold TriSupport at hu
      omega
    exact cover_support S D w P P e (by rwa [Nat.sub_add_cancel (by omega)])
      (keep_all (by omega) F hu (hkeep F hF) e he))
  have hmon : Module.finrank L (V ⊓ physical2 word S : Submodule L Source2) ≤
      Module.finrank L (U ⊓ physical2 word S : Submodule L Source2) :=
    Submodule.finrank_mono (inf_le_inf_right _ hV)
  have hcod : (Module.finrank L V : ℤ) ≤
      (Fintype.card I : ℤ)*((A+1 : ℤ)*(B+1)*Module.finrank L (cover S D w P P)) +
        (Module.finrank L (U ⊓ physical2 word S : Submodule L Source2) : ℤ) := by
    exact_mod_cast hcontact.trans (Nat.add_le_add_left hmon _)
  have hrank := cover_bound S D w P P hw hd hs le_rfl
  rw [Nat.sub_add_cancel (show P ≤ w by omega)] at hrank
  have hloc := mul_le_mul_of_nonneg_left hrank
    (show 0 ≤ (Fintype.card I : ℤ) * ((A+1 : ℤ)*(B+1)) by positivity)
  have hsum := congrArg (fun x : ℤ => (Fintype.card I : ℤ) * ((A+1 : ℤ)*(B+1)) * x)
    (fee_total P (locBase S D w P) 4)
  have hsum' := congrArg (fun x : ℤ => ((A+1 : ℤ)*(B+1)) * x)
    (fee_total P (ambBase D w k W 0) (2*k))
  unfold rebate
  linarith only [hcost,hcod,hloc,hsum,hsum']

theorem physical_rank_up
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S T k D w g f A B P : ℕ)
    (hw : 2*P ≤ w) (hd : w + 2*P ≤ D) (hs : 2*S + 8*P ≤ w + 2*D)
    (hW : D*(k-2*h) ≤ S*T+w) (hk : 2*h ≤ k) :
    36 * balance h S T k D w w (w/2) g f A B +
      ((A:ℤ)+1)*(B+1)*rebate S D w P (k-2*h) (S*T) 0 ≤
      36 * (Module.finrank L ↥(TriWeightedAmbient D w w (w/2) A B k (S*T+2*h*(D+w)) ⊓
          impose Crt word S D w g f) : ℤ) := by
  let t := w
  let u := w/2
  let Amb := TriWeightedAmbient D w t u A B k (S * T + 2 * h * (D + w))
  have ⟨hfin_Amb, hdim_Amb⟩ := triWeightedAmbient_finite_and_finrank D w t u A B k (S * T + 2 * h * (D + w))
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source2 := Amb
  have hU1_le : U1 ≤ TriRectAmbient D w t u A B :=
    triWeightedAmbient_le_rect D w t u A B k (S * T + 2 * h * (D + w))
  have hcodim2 := singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D + w) D w t u g A B hU1_le
  simp only [↓reduceIte] at hcodim2
  let U2 : Submodule L Source2 := U1 ⊓ singleBlockPoleSliceSpace Crt 0 (D + w) g
  have : Module.Finite L U2 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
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
      have := hfin_s
      exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
    change ((M0 - (P0 - G0) : ℕ) : ℤ) ≤ _
    have hP0 : (P0 : ℤ) = (A + 1 : ℤ) * pluckerU D w t u (D + w) g := by simp [P0]
    have hM0 : (M0 : ℤ) = (A + 1 : ℤ) * (D + w) * triCount D w t u := by simp [M0]
    rw [← hP0, ← hM0]; omega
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
    push_cast at hdim_Amb
    exact hdim_Amb
  have hU3 : U3 ≤ Amb := inf_le_left.trans inf_le_left
  have : Module.Finite L U3 := Module.Finite.of_injective (Submodule.inclusion hU3)
    (Submodule.inclusion_injective hU3)
  have heAmb : U3 ≤ TriWeightedAmbient D w w (w/2) A B ((k-2*h)+2*h) (S*T+2*h*(D+w)) := by
    rw [Nat.sub_add_cancel hk]
    exact hU3
  have hcod := contact_bound S D w P (k-2*h) (S*T) (2*h) A B word hw hd hs hW U3 heAmb
    (both_top Crt D w g f A B k (S*T+2*h*(D+w)))
  have heq :
      (TriWeightedAmbient D w w (w/2) A B k (S*T+2*h*(D+w)) ⊓ impose Crt word S D w g f) =
        U3 ⊓ physical2 word S := by
    ext F
    constructor
    · intro hp
      exact ⟨⟨⟨hp.1,hp.2.1.2⟩,hp.2.2⟩,hp.2.1.1⟩
    · intro hp
      exact ⟨hp.1.1.1,⟨⟨hp.2,hp.1.1.2⟩,hp.1.2⟩⟩
  rw [heq]
  unfold balance
  dsimp only [U1, t, u] at hc2 hc3 h2 h3 hdim_Amb'
  linarith only [hcod, hc2, hc3, h2, h3, hdim_Amb']

end
end Atlas71.Crop.Diag
