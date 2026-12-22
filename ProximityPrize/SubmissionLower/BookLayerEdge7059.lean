import ProximityPrize.SubmissionLower.BookFullRounded7054
import ProximityPrize.SubmissionLower.BookRectRoofShape7054
import ProximityPrize.SubmissionLower.BookSpringVanishing7059
import ProximityPrize.SubmissionLower.BookRectRoofSingle7054

set_option autoImplicit false
set_option Elab.async false

section LayerEdge7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

abbrev Index := Fin 3 →₀ ℕ
abbrev Tag := Fin 2 →₀ ℕ
abbrev Slice := MvPolynomial (Fin 4) L
abbrev Amb (D w A k W : ℕ) := TriWeightedAmbient D w w (w/2) A 0 k W
def col (P : Source2) (i : ℕ) := zCoeff i ((sourceToPoly5 P).coeff 0)

def part (x : Index) (a : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) + Finsupp.single 2 (x 2) +
    Finsupp.single 3 a

lemma read (P : Source2) (x : Index) (a : ℕ) (u : Tag) :
    (zvCoeff4 P (u 0) (u 1)).coeff (part x a) = coeffAt2 P x a u := by
  rw [coeff_zvCoeff4]
  have he_eq : jetMon3 (part x a 0) (part x a 1) (part x a 2) = x := by
    ext k; fin_cases k <;> simp [part, jetMon3]
  have hm3 : part x a 3 = a := by simp [part]
  have hu_eq : Finsupp.single (0 : Fin 2) (u 0) + Finsupp.single 1 (u 1) = u := by
    ext k; fin_cases k <;> simp
  rw [he_eq,hm3,hu_eq]

lemma down_amb (h : W ≤ v) : Amb D w A k W ≤ Amb D w A k v := by
  intro P hP x a u hn
  exact hP x a u (fun hx => hn ⟨hx.1,hx.2.1,hx.2.2.trans_le (Nat.add_le_add_right h _)⟩)

lemma empty_amb (hk : 2 ≤ k) (h : P ∈ Amb D w A k 0) : P = 0 := by
  ext x a u
  apply h
  intro hc
  have hu := Nat.mul_le_mul_left (grade2 x) hk
  have hv := hc.2.2
  unfold grade2 jetOrder2 at *
  omega

lemma tag_right {x : Index} {u : Tag} (h : P ∈ Amb D w A k (W+1))
    (ha : coeffAt2 P x a u ≠ 0) (hb : ¬triWeightedEligible D w w (w/2) A 0 k W x a u) :
    u 0 ≤ A ∧ u 1 = 0 ∧ a + grade2 x * k = W + jetOrder2 x := by
  have hh : triWeightedEligible D w w (w/2) A 0 k (W+1) x a u := by
    by_contra hn
    exact ha (h _ _ _ hn)
  have hn : ¬ a+grade2 x*k < W+jetOrder2 x := fun he => hb ⟨hh.1,hh.2.1,he⟩
  have hd := hh.2.2
  exact ⟨hh.2.1.1,Nat.eq_zero_of_le_zero hh.2.1.2,by omega⟩

end
end Koala7054.Layer

end LayerEdge7059

section LayerPad7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

open Roof
variable {C P₀ P₁ : Cap4}

lemma padded (hc : Chamber4 C) :
    6 * (Slim.count C : ℤ) ≤ J4 (addCap4 C ray4) := by
  rcases C with ⟨d,t,u,w⟩
  have h := card_count4_eq hc
  have htw : t ≤ w := (le_max_left _ _).trans hc.2.2.1
  have hdt : t ≤ d := hc.2.1
  have hn : 0 ≤ ((w:ℤ)-t)*(1+3*((d:ℤ)-t)) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast htw)) (by omega)
  simp only [Slim.count,J4,J4Z,addCap4,ray4]
  push_cast
  linarith only [h,hn]

lemma count_tangent (hc : Chamber4 C) (hr : Chamber4 P₀) (hw : 0 < P₀.2.2.2) :
    24 * (Slim.count C : ℚ) ≤ power P₀ * (stake P₀ C + stake P₀ ray4)^3 := by
  have hq : 6*(Slim.count C:ℚ) ≤ (J4 (addCap4 C ray4):ℚ) := by exact_mod_cast padded hc
  have hj : power P₀ ^ 2 * (4*(J4 (addCap4 C ray4):ℚ)) ≤
      share P₀.1 P₀.2.2.2 (addCap4 C ray4).1 (addCap4 C ray4).2.2.2 ^ 3 :=
    J_price (chamber4_add hc chamber4_ray4) (Nat.cast_nonneg _) (twice hr)
  have hp := power_pos hr hw
  rw [←(stake_linear P₀).add,stake,div_pow,←mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hp 3)).mpr
  have h₀ := mul_le_mul_of_nonneg_left hq (sq_nonneg (power P₀))
  have h₁ := mul_le_mul_of_nonneg_left hj hp.le
  have h₂ := mul_le_mul_of_nonneg_left h₀ hp.le
  linarith only [h₁,h₂]

lemma stake_mono (hr : Chamber4 P₀) (h : leCap4 C P₁) :
    stake P₀ C ≤ stake P₀ P₁ :=
  div_le_div_of_nonneg_right
    (share_mono (Nat.cast_nonneg _) (twice hr) (Nat.cast_le.mpr h.1) (Nat.cast_le.mpr h.2.2.2))
    (volume_nn (Nat.cast_nonneg _) (twice hr))

lemma stake_self (hr : Chamber4 P₀) (hw : 0 < P₀.2.2.2) : stake P₀ P₀ = 1 := by
  unfold stake
  rw [←eq_share]
  exact div_self (power_pos hr hw).ne'

end
end Koala7054.Layer

end LayerPad7059

section LayerRoom7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

open Roof Motion Module
open Koala7000.Cascade26A (exactClass4 hasCap4_exactClass4 exactClass4_mul
  leClass4_exactClass4_of_hasCap4)
open Koala7000.StaticSurface (exactCap4 exactCap4_mul chamber4_exactCap4)

variable {C P₀ P₁ : Cap4} {f g b₀ : Poly4}

def packCap (d w : ℕ) : Cap4 := (d,min d w,min d (w/2),min (2*d) w)
lemma pack_ch (d w : ℕ) : Chamber4 (packCap d w) := by
  simp only [packCap,Chamber4]
  omega

lemma pack_under (hc : Chamber4 C) (hd : C.1 ≤ d) (hw : C.2.2.2 ≤ w) :
    leCap4 C (packCap d w) := by
  simp only [packCap,Chamber4,leCap4] at *
  omega

def spaceLeft (D w : ℕ) (C : Cap4) := packCap (D - C.1) (w - C.2.2.2)

lemma left_cap (h : HasCap4 (f*g) (Slim.box D w,0)) (hf : f ≠ 0) :
    HasCap4 g (spaceLeft D w (exactCap4 f),0) := by
  by_cases hg : g = 0
  · subst g; simp [HasCap4]
  have hh := leClass4_exactClass4_of_hasCap4 h
  rw [exactClass4_mul hf hg] at hh
  apply hasCap4_mono _ (hasCap4_exactClass4 g)
  have hd : (exactCap4 f).1 + (exactCap4 g).1 ≤ D := hh.1.1
  have hw : (exactCap4 f).2.2.2 + (exactCap4 g).2.2.2 ≤ w := hh.1.2.2.2
  have hu : (exactClass4 f).2 + (exactClass4 g).2 ≤ 0 := hh.2
  exact ⟨pack_under (chamber4_exactCap4 g) (Nat.le_sub_of_add_le' hd) (Nat.le_sub_of_add_le' hw),Nat.le_of_add_left_le hu⟩

lemma space_price (hc : leCap4 C (Slim.box D w)) (hr : w ≤ D) (hw : 0 < w) :
    stake (Slim.box D w) (spaceLeft D w C) + stake (Slim.box D w) C ≤ 1 := by
  have hd := hc.1
  have ht := hc.2.2.2
  change C.1 ≤ D at hd
  change C.2.2.2 ≤ w at ht
  have hq := Slim.chamber_box hr
  nth_rw 1 [←stake_self hq hw]
  rw [add_comm, ←(stake_linear _).add]
  unfold stake
  refine div_le_div_of_nonneg_right (share_mono (Nat.cast_nonneg _) (twice hq) ?_ ?_)
    (volume_nn (Nat.cast_nonneg _) (twice hq))
  all_goals
    apply Nat.cast_le.mpr
    simp only [addCap4,spaceLeft,Slim.box,packCap]
    omega

lemma col_cap (h : P ∈ Amb D w A k W) (i : ℕ) :
    HasCap4 (col P i) (Slim.box D w,0) :=
  by simpa only [col,cap4OfRow,Slim.box,min_eq_left (Nat.le_add_right w _)] using
    hasCap4_zCoeff ((sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ h)).2 0) i

lemma plane_fin (hc : Chamber4 C) : Module.Finite BaseField (plane C 0) := by
  have hf : (support4 C 0).Finite := Support4Cap_finite _ _ _ _ _
  haveI := hf.to_subtype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport BaseField (support4 C 0))

end
end Koala7054.Layer

end LayerRoom7059

section LayerAccount7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

set_option maxHeartbeats 2500000 in
set_option maxSynthPendingDepth 16 in
theorem account
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S T k D w t u g A v : ℕ)
    (hpos : 0 < ((A + 1 : ℤ) * (((S : ℤ) * T - (v:ℤ)) * triCount D w t u - (k : ℤ) * triDegreeSum D w t u +
        triIndexSum D w t u - (Fintype.card I : ℤ) * triRank S D w t u) +
      (h : ℤ) * ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g))) :
    (A+1) * triCount D w t u * v < Module.finrank L ↥((TriWeightedAmbient D w t u A 0 k (S*T + h*(D+w)) ⊓ physical2 word S) ⊓ singleBlockPoleSliceSpace Crt 0 (D+w) g) := by
  let Amb := TriWeightedAmbient D w t u A 0 k (S * T + h * (D + w))
  have ⟨hfin_Amb, hdim_Amb⟩ := triWeightedAmbient_finite_and_finrank D w t u A 0 k (S * T + h * (D + w))
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source2 := Amb ⊓ physical2 word S
  have hcodim1 := triPhysical_codim_le (S := S) (triWeightedAmbient_le_rect D w t u A 0 k (S * T + h * (D + w))) word
  haveI : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ TriRectAmbient D w t u A 0 :=
    inf_le_left.trans (triWeightedAmbient_le_rect D w t u A 0 k (S * T + h * (D + w)))
  have hcodim2 := singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D + w) D w t u g A 0 hU1_le
  simp only [↓reduceIte, zero_add, one_mul] at hcodim2
  let U2 : Submodule L Source2 := U1 ⊓ singleBlockPoleSliceSpace Crt 0 (D + w) g
  have hU2_pos : (A+1) * triCount D w t u * v < Module.finrank L U2 := by
    set P0 := (A + 1) * pluckerU D w t u (D + w) g
    set G0 := pluckerG D w t u (D + w) g
    set M0 := (A + 1) * (D + w) * triCount D w t u
    have hbd : P0 - G0 ≤ M0 := by
      have h1 := simple_pole_kernel_finrank_ge L 0 A (D + w) D w t u g 0 1 0 one_ne_zero
      have ⟨hfin_s, hdim_s⟩ := singleSeedSlice_finite_and_finrank L 0 A (D + w) D w t u
      haveI := hfin_s
      exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
    have hsub_le : ((M0 - (P0 - G0) : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) := by
      have hP0 : (P0 : ℤ) = (A + 1 : ℤ) * pluckerU D w t u (D + w) g := by simp [P0]
      have hM0 : (M0 : ℤ) = (A + 1 : ℤ) * (D + w) * triCount D w t u := by simp [M0]
      rw [← hP0, ← hM0]; omega
    have h1 : (Module.finrank L Amb : ℤ) ≤
        (Fintype.card I : ℤ) * ((A + 1 : ℤ) * triRank S D w t u) +
        (h : ℤ) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) +
        (Module.finrank L U2 : ℤ) := by
      have hc1 : (Module.finrank L Amb : ℤ) ≤
          (Fintype.card I : ℤ) * ((A + 1 : ℤ) * 1 * triRank S D w t u) + (Module.finrank L U1 : ℤ) := by
        exact_mod_cast hcodim1
      have hc2 : (Module.finrank L U1 : ℤ) ≤
          (h : ℤ) * (((A + 1) * (D + w) * triCount D w t u -
            ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) +
          (Module.finrank L U2 : ℤ) := by
        exact_mod_cast hcodim2
      linarith
    have h2 : (h : ℤ) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
        (h : ℤ) * ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) :=
      mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg h)
    simp only [Nat.cast_zero,zero_add,mul_one] at hdim_Amb
    simp only [Nat.cast_add,Nat.cast_mul] at hdim_Amb
    have hpos_U2 : ((A+1 : ℤ) * triCount D w t u * v) < (Module.finrank L U2 : ℤ) := by linarith only [h1,h2,hdim_Amb,hpos]
    exact_mod_cast hpos_U2
  exact hU2_pos

end
end Koala7054.Layer

end LayerAccount7059

section LayerIncome7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

open Module
abbrev pool (U : Submodule L Source2) (D w A k W r : ℕ) :=
  (Amb D w A k (W-r)) ⊓ U

lemma pool_le (U : Submodule L Source2) (h : r ≤ i) :
    pool U D w A k W i ≤ pool U D w A k W r :=
  inf_le_inf_right _ (down_amb (by omega))

lemma pool_gone {U : Submodule L Source2} (hk : 2 ≤ k) (h : W ≤ r) :
    pool U D w A k W r = ⊥ := by
  apply le_bot_iff.mp
  intro P hP
  have hu := hP.1
  rw [Nat.sub_eq_zero_of_le h] at hu
  exact (Submodule.mem_bot _).mpr (empty_amb hk hu)

def Supply (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ)
    (D w A W v : ℕ) : Prop :=
  ∃ U : Submodule L Source2,
    (A+1) * triCount D w w (w/2) * v < finrank L ↥(pool U D w A (b7000+M.overhead.toNat) W 0) ∧
    ∀ r, ∀ P ∈ pool U D w A (b7000+M.overhead.toNat) W r, P ≠ 0 →
      ∀ γ ∈ Γ, reserve (liftIdeal (mark M F γ)) 47777 (3*M.overhead.toNat) r (entry P)

theorem income (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 3809)
    (hp : singleBudget M.overhead.toNat S (b7000+M.overhead.toNat) D w A v) :
    Supply M F D w A (S*178846+M.overhead.toNat*(D+w)) v := by
  set h := M.overhead.toNat
  have hhlo : 0 < h := by omega
  have hhhi : h < K1.p := by change h < 2130706433;omega
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ b7000 + h := by
    intro γ hγ
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits_mark : ∀ γ (hγ : γ ∈ Γ), ∀ j ∈ (F.mark γ hγ).bad.support,
      (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro γ hγ j hj
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]


  refine ⟨physical2 wordL S ⊓ singleBlockPoleSliceSpace Crt 0 (D+w) 0,?_,?_⟩
  · unfold pool
    rw [Nat.sub_zero, ← inf_assoc]
    exact account hhlo hhhi Dpole Crt wordL S 178846 (b7000+h) D w w (w/2) 0 A v hp
  intro r P hP hpn
  have hk : b7000 = 131071 := rfl
  have hv : r < S*178846+h*(D+w) := by
    by_contra! hx
    rw [pool_gone (by omega) hx] at hP
    exact hpn ((Submodule.mem_bot _).mp hP)
  obtain ⟨hamb,hphys,h0⟩ := hP
  intro γ hγ
  apply reserve.of_motion (by omega)
  intro i j d hd
  refine ⟨_,(entry_steps P i j).symm,?_⟩
  cases j with
  | succ j => exact no_second hamb i j _ _ _
  | zero =>
    apply one_order (τ:=47777) (v:=r) hamb (by omega) (by omega) hphys
      (hdeg_mark γ hγ) (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement
      (hhits_mark γ hγ) (hres γ hγ) hnode h0
    · omega
    · exact le_of_eq (Nat.sub_add_cancel hv.le)
    · exact hd


end
end Koala7054.Layer

end LayerIncome7059

section LayerClass7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

open Rect.Ladder.LocalCount
open Koala7000.StaticDiff (isZFree_of_hasCap4 isZFree_zCoeff sum_zCoeff_eq)
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4 hasCap4_exactCap4)
open Koala7000.FloorBeforeFrob (coeff_zCoeff emb34_coeff_poly4EquivPolyZ
  emb34_proj43_of_isZFree poly4EquivPolyZ_emb34)
open Koala7024.Contact (Factors factors_exist)
variable {q g f p₀ z₀ : Poly4} {c : BaseField} {x y : Jets5} {J : Ideal Jets5}
variable {Δ T₀ : Finset K} {C C₀ : Cap4}

structure Hold (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ)
    (D w A r : ℕ) (q : Poly4) : Prop where
  cap : HasCap4 q (Slim.box D w,A)
  deep : ∀ γ ∈ Γ, reserve (liftIdeal (mark M F γ)) 47777 (3*M.overhead.toNat) r (base q)

lemma Hold.mono (h : Hold M F D w A r q) (ht : i ≤ r) : Hold M F D w A i q :=
  ⟨h.cap,fun γ hγ a b d hd => h.deep γ hγ a b d (hd.trans ht)⟩

lemma rstep (hr : reserve J τ t (r+τ) x) (u : Fin 5) :
    reserve J τ t r (pderiv u x) := by
  intro a b d hd
  have hh := (hr a b (d+1) (by rw [Nat.mul_succ];omega)).step u
  have hu : stepWt 1 1 u = 1 := by unfold stepWt;split <;> rfl
  rw [hu,Nat.add_sub_cancel] at hh
  rw [mix,(commute5 4 u).iterate_left b _,(commute5 3 u).iterate_left a _]
  exact hh

lemma Hold.diff (h : Hold M F D w A (r+47777) q) (i : Fin 4) :
    Hold M F D w A r (pderiv i q) := by
  refine ⟨pderiv_size h.cap i,fun γ hγ => ?_⟩
  rw [←deriv_base]
  exact rstep (h.deep γ hγ) i.castSucc

lemma plus_mix (i j : ℕ) : mix i j (x+y) = mix i j x + mix i j y := by
  have hu (u : Fin 5) (n : ℕ) (x y : Jets5) :
      (pderiv u)^[n] (x+y) = (pderiv u)^[n] x + (pderiv u)^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply',
        ih,map_add]
  rw [mix,mix,mix,hu,hu]

lemma Hold.linear (h : Hold M F D w A r q) (h' : Hold M F D w A r g) (c : BaseField) :
    Hold M F D w A r (q + MvPolynomial.C c * g) := by
  refine ⟨hasCap4_add h.cap (hasCap4_C_mul c h'.cap),?_⟩
  intro γ hγ i j d hd
  have hx : base (q+MvPolynomial.C c*g) = base q + MvPolynomial.C c * base g := by
    simp only [base,pack_C,map_add,map_mul,rename_C]
  rw [hx,plus_mix,mul_static pderiv_C pderiv_C]
  exact (h.deep γ hγ _ _ _ hd).sum ((h'.deep γ hγ _ _ _ hd).mul (by decide) (by decide) _)

def chooseQ (P : Source2) := (sourceToPoly5 P).coeff 0

lemma constQ (h : P ∈ Amb D w A k W) :
    Polynomial.C (chooseQ P) = sourceToPoly5 P := by
  have hp := (sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ h)).1
  exact (Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)).symm

lemma chosen (h : P ∈ Amb D w A k W) (hd : ∀ γ ∈ Γ,
    reserve (liftIdeal (mark M F γ)) 47777 (3*M.overhead.toNat) r (entry P)) :
    Hold M F D w A r (chooseQ P) := by
  constructor
  · simpa only [chooseQ,cap4OfRow,Slim.box,min_eq_left (Nat.le_add_right w _)] using
      (sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ h)).2 0
  intro γ hγ
  rw [base,constQ h]
  exact hd γ hγ

end
end Koala7054.Layer

end LayerClass7059

section LayerRaise7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

open Rect.Ladder.LocalCount
open Koala7000.StaticDiff (isZFree_of_hasCap4 isZFree_zCoeff sum_zCoeff_eq)
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4 hasCap4_exactCap4)
open Koala7000.FloorBeforeFrob (coeff_zCoeff emb34_coeff_poly4EquivPolyZ
  emb34_proj43_of_isZFree poly4EquivPolyZ_emb34)
open Koala7024.Contact (Factors factors_exist)
variable {q g f p₀ z₀ : Poly4} {c : BaseField} {x y : Jets5} {J : Ideal Jets5}
variable {Δ T₀ : Finset K} {C C₀ : Cap4}

lemma increasing (hp : Irreducible p₀) (ht : p₀.totalDegree < p7000) :
    ∃ i, ¬ p₀ ∣ (pderiv i p₀) := by
  let I := Ideal.span ({p₀} : Set Poly4)
  have h₁ : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  obtain ⟨i,hn,hlt⟩ := can_fall h₁ hp.ne_zero (Ideal.mem_span_singleton_self p₀) ht
  refine ⟨i,?_⟩
  rintro ⟨q,hq⟩
  rw [hq] at hn hlt
  rw [MvPolynomial.totalDegree_mul_of_isDomain hp.ne_zero (right_ne_zero_of_mul hn)] at hlt
  omega

lemma bump (hp : Irreducible p₀) (ht : p₀.totalDegree < p7000)
    (hn : 0 < n) (hm : n < p7000) (hv : p₀^n ∣ f) (hd : ∀ i, p₀^n ∣ pderiv i f) :
    p₀^(n+1) ∣ f := by
  have hh : (n:BaseField) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff BaseField p7000]
    exact Nat.not_dvd_of_pos_of_lt hn hm
  have hz : ¬p₀ ∣ (n:Poly4) := by
    have hu : IsUnit (n:Poly4) := by
      simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hh).map (MvPolynomial.C : BaseField →+* Poly4)
    exact fun h => hp.not_isUnit (isUnit_of_dvd_unit h hu)
  obtain ⟨i,hi⟩ := increasing hp ht
  obtain ⟨q,rfl⟩ := hv
  specialize hd i
  rw [pderiv_mul,pderiv_pow,dvd_add_left (dvd_mul_right (p₀^n) _)] at hd
  have he : p₀ ∣ ((n:Poly4) * pderiv i p₀) * q := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero (n-1) hp.ne_zero)).mp
    rw [←pow_succ,Nat.sub_add_cancel hn]
    convert hd using 1
    ring
  have hu := (hp.prime.dvd_or_dvd he).resolve_left fun h => hi ((hp.prime.dvd_or_dvd h).resolve_left hz)
  rw [pow_succ]
  exact mul_dvd_mul_left _ hu

lemma for_col (hp : IsZFree p₀) (h : p₀ ∣ f) (i : ℕ) : p₀ ∣ zCoeff i f := by
  obtain ⟨q,rfl⟩ := h
  refine ⟨zCoeff i q,?_⟩
  rw [← emb34_coeff_poly4EquivPolyZ, ← emb34_coeff_poly4EquivPolyZ,
    map_mul, ← emb34_proj43_of_isZFree hp, poly4EquivPolyZ_emb34, Polynomial.coeff_C_mul, map_mul]

lemma of_cols (h : ∀ i, p₀ ∣ zCoeff i f) : p₀ ∣ f := by
  rw [←sum_zCoeff_eq f]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (h i) _

end
end Koala7054.Layer

end LayerRaise7059

section LayerDepth7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

open Rect.Ladder.LocalCount
open Koala7000.StaticDiff (isZFree_of_hasCap4 isZFree_zCoeff sum_zCoeff_eq)
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4 hasCap4_exactCap4)
open Koala7000.FloorBeforeFrob (coeff_zCoeff emb34_coeff_poly4EquivPolyZ
  emb34_proj43_of_isZFree poly4EquivPolyZ_emb34)
open Koala7024.Contact (Factors factors_exist)
variable {q g f p₀ z₀ : Poly4} {c : BaseField} {x y : Jets5} {J : Ideal Jets5}
variable {Δ T₀ : Finset K} {C C₀ : Cap4}

variable {z₁ : Poly4} {α : Factors z₁} {t₀ : ℕ → ℕ}

def forced (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ)
    (D w A v : ℕ) (p : Poly4) :=
  ∀ q, Hold M F D w A v q → p ∣ q

def hits (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ)
    (D w A : ℕ) (s : ℕ → ℕ) (n : ℕ) (p : Poly4) :=
  ∑ i ∈ range n, if forced M F D w A (s i) p then (1:ℕ) else 0

lemma hits_le : hits M F D w A t₀ n p₀ ≤ n := by
  unfold hits
  calc
    _ ≤ ∑ _i ∈ range n, (1 : ℕ) := sum_le_sum fun _ _ => by split <;> simp
    _ = _ := by simp

lemma hits_next :
    hits M F D w A t₀ (n+1) p₀ = hits M F D w A t₀ n p₀ +
      if forced M F D w A (t₀ n) p₀ then 1 else 0 := sum_range_succ _ _

lemma depth (hp : Irreducible p₀) (ht : p₀.totalDegree < p7000)
    (hs : ∀ i, t₀ i + 47777 ≤ t₀ (i+1)) (hn : n ≤ p7000)
    (hr : t₀ n ≤ r + 47777) (hq : Hold M F D w A r q) :
    p₀ ^ hits M F D w A t₀ n p₀ ∣ q := by
  induction n generalizing r q with
  | zero => simp [hits]
  | succ n ih =>
    have hx := hs n
    have hle : t₀ n ≤ r := by omega
    have hh : n < p7000 := hn
    have hu := ih hh.le (r:=r) (by omega) hq
    rw [hits_next]
    split
    · rename_i hf
      by_cases hm : hits M F D w A t₀ n p₀ = 0
      · rw [hm,zero_add,pow_one]
        exact hf _ (hq.mono hle)
      have hn0 : 0 < n := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hm) hits_le
      have ht' := hs (n-1)
      rw [Nat.sub_add_cancel hn0] at ht'
      apply bump hp ht (Nat.pos_of_ne_zero hm) (lt_of_le_of_lt hits_le hh) hu
      intro i
      apply ih hh.le (r:=r-47777) (by omega)
      exact (hq.mono (show r-47777+47777 ≤ r by omega)).diff i
    · exact hu

def fixed (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ)
    (D w A v : ℕ) (s : Finset Poly4) := s.filter (forced M F D w A v)

lemma fixed_mono (s : Finset Poly4) (h : v ≤ r) :
    fixed M F D w A v s ⊆ fixed M F D w A r s := by
  intro p hp
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨ha,fun q hq => hb _ (hq.mono h)⟩

end
end Koala7054.Layer

end LayerDepth7059
