-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky027
import ProximityPrize.SubmissionLower.LegacyPart178
import ProximityPrize.SubmissionLower.SummitChart7101

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDonor71 -/
section
set_option maxHeartbeats 3450000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
/- Dimension form of the two-pole estimate, adapted from the 70.59
two_donor argument. All coefficients of every section of the layer
contribute. No positivity assumption on the lower bound is required. -/
def balance (h S T k D w t u g f A B : ℕ) : ℤ :=
  ((A + 1 : ℤ) * (B + 1 : ℤ) *
        (((S : ℤ) * T) * triCount D w t u - (k : ℤ) * triDegreeSum D w t u +
        triIndexSum D w t u - (Fintype.card I : ℤ) * triRank S D w t u) +
      (B + 1 : ℤ) * (h : ℤ) * ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) +
      (A + 1 : ℤ) * (h : ℤ) * ((B + 1 : ℤ) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f))
def impose {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (word : I → L) (S D w g f : ℕ) :=
  physical2 word S ⊓ singleBlockPoleSliceSpace Crt 0 (D+w) g ⊓
    singleBlockPoleSliceSpace Crt 1 (D+w) f
set_option maxSynthPendingDepth 16 in
theorem physical_rank
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S T k D w t u g f A B : ℕ) :
    balance h S T k D w t u g f A B ≤
      (Module.finrank L ↥(TriWeightedAmbient D w t u A B k (S*T+2*h*(D+w)) ⊓
          impose Crt word S D w g f) : ℤ) := by
  let Amb := TriWeightedAmbient D w t u A B k (S * T + 2 * h * (D + w))
  have ⟨hfin_Amb, hdim_Amb⟩ := triWeightedAmbient_finite_and_finrank D w t u A B k (S * T + 2 * h * (D + w))
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source2 := Amb ⊓ physical2 word S
  have hcodim1 := triPhysical_codim_le (S := S) (triWeightedAmbient_le_rect D w t u A B k (S * T + 2 * h * (D + w))) word
  have : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ TriRectAmbient D w t u A B :=
    inf_le_left.trans (triWeightedAmbient_le_rect D w t u A B k (S * T + 2 * h * (D + w)))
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
    push_cast at hdim_Amb
    exact hdim_Amb
  unfold balance impose
  rw [← inf_assoc,← inf_assoc]
  change _ ≤ (Module.finrank L U3 : ℤ)
  linarith
end
end Atlas71.Physical
end

/- AtlasTally71 -/
section
set_option maxHeartbeats 16800000
set_option maxRecDepth 152000
namespace Atlas71.Physical
open Koala7054.Columns
open Koala7000.TriNodeRank Koala7000.Plucker
theorem counts : table 44009 14444 =
    ⟨1919293566452,97873680493789460,36055098937602104,11560095107723790725424⟩ := by
  decide +kernel
theorem grid : nodeFee 44009 14444 32284 = 212945632471315836 := by
  decide +kernel
end Atlas71.Physical
end

/- AtlasNumbers71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Koala7054.Columns
open Koala7000.TriNodeRank Koala7000.Plucker
open Koala6971.Order2 (Source2)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
def horizon (h : ℕ) := 32284*178431+2*h*(44009+14444)
def mass (h : ℕ) : ℤ := 6095817535746955662311931872 * h -1397433825121423644624541691232
def denominator : ℕ := 1605718950518641319682048
theorem count : (triCount 44009 14444 14444 (14444/2) : ℤ) = 1919293566452 := by
  rw [← table_count, counts]
theorem degree : (triDegreeSum 44009 14444 14444 (14444/2) : ℤ) = 48936840246894730 := by
  have h := table_degree (D:=44009) (w:=14444) (by decide)
  rw [counts] at h
  dsimp only at h
  omega
theorem income : (triIndexSum 44009 14444 14444 (14444/2) : ℤ) = 18027549468801052 := by
  have h := table_income 44009 14444
  rw [counts] at h
  dsimp only at h
  omega
theorem rank : (triRank 32284 44009 14444 14444 (14444/2) : ℤ) = 17745469372609653 := by
  have h := table_rank (D:=44009) (w:=14444) (S:=32284) (by decide) (by decide)
  rw [grid] at h
  omega
theorem loss : (pluckerG 44009 14444 14444 (14444/2) (44009+14444) 0 : ℤ) ≤ 481670629488491280226 := by
  have h := table_loss (D:=44009) (w:=14444) (by decide)
  rw [counts] at h
  dsimp only at h
  omega
theorem budget (h : ℕ) :
    mass h ≤ balance h 32284 178431 (131071+h) 44009 14444 14444 (14444/2) 0 0 1408003 99003 := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold balance mass
  rw [units,count,degree,income,rank,hc]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left loss (Int.natCast_nonneg h)]
def allowed {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (word : I → L) : Submodule L Source2 :=
  impose Crt word 32284 44009 14444 0 0
def layer (U : Submodule L Source2) (h i : ℕ) : Submodule L Source2 :=
  TriWeightedAmbient 44009 14444 14444 (14444/2) 1408003 99003 (131071+h) (horizon h - i) ⊓ U
theorem layer_rank {h : ℕ} (lo : 926 ≤ h) (hi : h ≤ 5304)
    {Dpole : PoleData h} (Crt : CRTLift Dpole) (word : I → L) :
    mass h ≤ (Module.finrank L (layer (allowed Crt word) h 0) : ℤ) := by
  exact (budget h).trans (physical_rank (by omega) (by change h < 2130706433;omega)
    Dpole Crt word 32284 178431 _ 44009 14444 14444 (14444/2) 0 0 1408003 99003)
theorem small_height {h : ℕ} (hi : h ≤ 5304) : horizon h < 3*K1.p := by
  unfold horizon
  change _ < 3*2130706433
  omega
theorem level880 {h N : ℕ} (lo : 926 ≤ h) (hn : mass h ≤ N) :
    (12978000:ℕ)*denominator*(3*h*44012) ≤ 100000000*6*N := by
  unfold mass at hn
  unfold denominator
  omega
theorem level1080 {h N : ℕ} (lo : 1240 ≤ h) (hn : mass h ≤ N) :
    (14031000:ℕ)*denominator*(3*h*44012) ≤ 100000000*6*N := by
  unfold mass at hn
  unfold denominator
  omega
end Atlas71.Physical
end
end
