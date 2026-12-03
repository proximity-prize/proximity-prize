import ProximityPrize.SubmissionLower.Band2295_TableValid

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

/-!
# Semantic `NormalPiece` Builders (`Band2295_PieceBridge`)

Lightweight bridge (imports ONLY `Band2295_TableValid`, ZERO `WideProfiles`) connecting the
kernel-verified `TableValid` certificates (`lightLookup_all_ok`, `heavyLookup_all_ok`,
`soloIvls_all_ok`, `caseII_specs_valid`, `specialSplit_specs_valid`) directly to semantic
`NormalPiece F Crt (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)) fee eStop vStop`.
-/

namespace Koala6971.Band2295.PieceBridge
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open Koala6971.Band2295.Helper5 (helperBank helperCutoff helperReserve)
open Koala6971.Band2295.RescueSrc (IsHeavy)
open Koala6971.Band2295.NormalMerge (NormalPiece)
open Koala6971.Band2295.RescuePlansA
  (StageId stageOfId stageAllowed avoids_helper_res0 avoids_helper_resR avoids_stageAllowed
   avoids_k3_of_ge earlyEntries early_card_of_entry EarlyEntry NormalEntry)
open Koala6971.Band2295.RescuePlansC (normEntryAt normal_piece_of_entry)
open Koala6971.Band2295.RescueSpecs (early_card_of_spec normal_piece_of_spec)
open Koala6971.Band2295.RescueTables
  (lightLookup heavyLookup soloAllowed soloLightIvls soloHeavyIvls SoloIvl SoloKind
   smaxMask heavyMinOf extraEarly_a3s11_am1 extraEarly_a3s11_am1_ok
   extraEarly_a3s11_am2 extraEarly_a3s11_am2_ok extraEarly_a3s11_am3 extraEarly_a3s11_am3_ok)
open Koala6971.Band2295.TableValid
  (EarlyCheck NormCheck earlyTree normTreeB normTreeC cmpEarly cmpNorm
   earlyMem_sound normMem_sound lightLookup_all_ok heavyLookup_all_ok soloIvls_all_ok)
open Koala6971.Band2295.Order2Tail (seedCap28 seed_zero_card_le_28)
open scoped Classical

/-- Convenience abbreviation for the zero locus of `G` inside `Γ`. -/
abbrev zeroSet {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ) (G : Jet) : Finset K :=
  Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)

/-! ### 1. Complete `soloAllowed` Avoidance Dispatcher -/

theorem avoids_soloAllowed {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128746 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (amask a slo : ℕ) (ha : jetDegree G = a) (hslo : slo ≤ seedDegree G)
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q)
    (hW29 : a = 2 → 29 ≤ slo →
      (seedDegree G = 29 → 305888 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw) ∧
      (30 ≤ seedDegree G → seedDegree G ≤ 40 →
        303640 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw))
    {sid : StageId} (hal : soloAllowed amask a slo sid = true)
    (hfin0 : sid = .fin ⟨0, by decide⟩ → 306219 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hfin1 : sid = .fin ⟨1, by decide⟩ → 306056 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw) :
    ∃ Q ∈ evaluated Crt word (stageOfId sid).1.shape
      (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179720 h (stageOfId sid).2 - 1), ¬ G ∣ Q := by
  have hirr : Irreducible G := prime.irreducible
  have hsl : 0 < G.natDegree := by omega
  have hus : UsesSeed G := by
    by_contra hno
    have h0 : seedDegree G = 0 :=
      Nat.le_zero.mp ((K1_14_2_2_2_1.seedDegree_le G 0).2 fun j' i' => by
        by_contra hpos; exact hno ⟨j', i', by omega⟩)
    omega
  have hw2 : 2 ≤ jetDegree G → 257491 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h2; have := Nat.mul_le_mul_right 128746 h2; omega
  have hw3 : 3 ≤ jetDegree G → 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h3; have := Nat.mul_le_mul_right 128746 h3; omega
  have hw4 : 4 ≤ jetDegree G → 514983 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h4; have := Nat.mul_le_mul_right 128746 h4; omega
  have hw5 : 5 ≤ jetDegree G → 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h5; have := Nat.mul_le_mul_right 128746 h5; omega
  cases sid with
  | h0 k => exact avoids_helper_res0 hi Crt word k (hH k (by simpa [soloAllowed] using hal))
  | hR k => exact avoids_helper_resR Crt word k (hH k (by simpa [soloAllowed] using hal))
  | p4 => simp [soloAllowed] at hal
  | w4 => simp [soloAllowed] at hal
  | d4 => simp [soloAllowed] at hal
  | w5 => simp [soloAllowed] at hal
  | d5 => simp [soloAllowed] at hal
  | k3 =>
    simp only [soloAllowed, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hal
    apply avoids_k3_of_ge lo hi Crt word phys hirr hsl hus jd2 jd7 wtConst
    rcases hal with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  | fin idx =>
    rcases idx with ⟨n, hn⟩
    interval_cases n <;> simp only [soloAllowed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hal
    · exact RescueSrc.av_fin_a2_27 lo hi Crt word phys hirr hsl hus jd2 (hfin0 rfl) (by omega)
    · exact RescueSrc.av_fin_a2_28 lo hi Crt word phys hirr hsl hus jd2 (hfin1 rfl) (by omega)
    · exact RescueSrc.av_fin_a3_25 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_fin_a3_28 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_fin_a3_31 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
  | solo idx =>
    rcases idx with ⟨n, hn⟩
    interval_cases n
    all_goals simp only [soloAllowed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Nat.reduceLT, ↓reduceIte] at hal
    -- 0..5: a = 2, 29 ≤ slo
    · by_cases h29 : seedDegree G = 29
      · exact RescueSrc.av_a2_29_s0 lo hi Crt word phys hirr hsl hus jd2 ((hW29 hal.1 hal.2).1 h29) (by omega)
      · by_cases h40 : seedDegree G ≤ 40
        · exact RescuePlansA.av_a2_30_s0 lo hi Crt word phys hirr hsl hus jd2 ((hW29 hal.1 hal.2).2 (by omega) h40) (by omega)
        · exact RescuePlansA.av_a2_41_s0 lo hi Crt word phys hirr hsl hus jd2 (hw2 jd2) (by omega)
    · by_cases h29 : seedDegree G = 29
      · exact RescueSrc.av_a2_29_s1 lo hi Crt word phys hirr hsl hus jd2 ((hW29 hal.1 hal.2).1 h29) (by omega)
      · by_cases h40 : seedDegree G ≤ 40
        · exact RescuePlansA.av_a2_30_s1 lo hi Crt word phys hirr hsl hus jd2 ((hW29 hal.1 hal.2).2 (by omega) h40) (by omega)
        · exact RescuePlansA.av_a2_41_s1 lo hi Crt word phys hirr hsl hus jd2 (hw2 jd2) (by omega)
    · by_cases h29 : seedDegree G = 29
      · exact RescueSrc.av_a2_29_s2 lo hi Crt word phys hirr hsl hus jd2 ((hW29 hal.1 hal.2).1 h29) (by omega)
      · by_cases h40 : seedDegree G ≤ 40
        · exact RescuePlansA.av_a2_30_s2 lo hi Crt word phys hirr hsl hus jd2 ((hW29 hal.1 hal.2).2 (by omega) h40) (by omega)
        · exact RescuePlansA.av_a2_41_s2 lo hi Crt word phys hirr hsl hus jd2 (hw2 jd2) (by omega)
    · by_cases h29 : seedDegree G = 29
      · exact RescueSrc.av_a2_29_s3 lo hi Crt word phys hirr hsl hus jd2 ((hW29 hal.1 hal.2).1 h29) (by omega)
      · by_cases h40 : seedDegree G ≤ 40
        · exact RescuePlansA.av_a2_30_s3 lo hi Crt word phys hirr hsl hus jd2 ((hW29 hal.1 hal.2).2 (by omega) h40) (by omega)
        · exact RescuePlansA.av_a2_41_s3 lo hi Crt word phys hirr hsl hus jd2 (hw2 jd2) (by omega)
    · by_cases h29 : seedDegree G = 29
      · exact RescueSrc.av_a2_29_s4 lo hi Crt word phys hirr hsl hus jd2 ((hW29 hal.1 hal.2).1 h29) (by omega)
      · by_cases h40 : seedDegree G ≤ 40
        · exact RescuePlansA.av_a2_30_s4 lo hi Crt word phys hirr hsl hus jd2 ((hW29 hal.1 hal.2).2 (by omega) h40) (by omega)
        · exact RescuePlansA.av_a2_41_s4 lo hi Crt word phys hirr hsl hus jd2 (hw2 jd2) (by omega)
    · by_cases h29 : seedDegree G = 29
      · exact RescueSrc.av_a2_29_s5 lo hi Crt word phys hirr hsl hus jd2 ((hW29 hal.1 hal.2).1 h29) (by omega)
      · by_cases h40 : seedDegree G ≤ 40
        · exact RescuePlansA.av_a2_30_s5 lo hi Crt word phys hirr hsl hus jd2 ((hW29 hal.1 hal.2).2 (by omega) h40) (by omega)
        · exact RescuePlansA.av_a2_41_s5 lo hi Crt word phys hirr hsl hus jd2 (hw2 jd2) (by omega)
    -- 6..10: a = 3, s ≥ 1
    · exact RescueSrc.av_a3_1_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_1_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_1_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_1_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_1_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    -- 11..15: a = 3, s ≥ 6
    · exact RescueSrc.av_a3_6_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_6_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_6_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_6_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_6_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    -- 16..20: a = 3, s ≥ 9
    · exact RescueSrc.av_a3_9_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_9_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_9_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_9_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_9_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    -- 21..25: a = 3, s ≥ 12
    · exact RescueSrc.av_a3_12_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_12_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_12_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_12_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_12_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    -- 26..30: a = 3, s ≥ 14
    · exact RescueSrc.av_a3_14_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_14_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_14_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_14_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_14_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    -- 31..35: a = 3, s ≥ 15
    · exact RescueSrc.av_a3_15_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_15_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_15_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_15_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_15_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    -- 36..40: a = 3, s ≥ 17
    · exact RescueSrc.av_a3_17_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_17_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_17_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_17_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_17_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    -- 41..45: a = 3, s ≥ 18
    · exact RescueSrc.av_a3_18_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_18_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_18_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_18_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_18_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    -- 46..50: a = 3, s ≥ 20
    · exact RescueSrc.av_a3_20_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_20_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_20_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_20_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_20_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    -- 51..56: a = 3, s ≥ 22
    · exact RescueSrc.av_a3_22_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_22_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_22_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_22_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_22_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_22_s5 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    -- 57..61: a = 4, s ≥ 1
    · exact RescueSrc.av_a4_1_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_1_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_1_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_1_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_1_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    -- 62..67: a = 4, s ≥ 10
    · exact RescueSrc.av_a4_10_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_10_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_10_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_10_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_10_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_10_s5 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    -- 68..73: a ≥ 5, s ≥ 1
    · exact RescueSrc.av_a5_1_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw5 (by omega)) (by omega)
    · exact RescueSrc.av_a5_1_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw5 (by omega)) (by omega)
    · exact RescueSrc.av_a5_1_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw5 (by omega)) (by omega)
    · exact RescueSrc.av_a5_1_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw5 (by omega)) (by omega)
    · exact RescueSrc.av_a5_1_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw5 (by omega)) (by omega)
    · exact RescueSrc.av_a5_1_s5 lo hi Crt word phys hirr hsl hus (by omega) (hw5 (by omega)) (by omega)

/-! ### 2. Semantic `NormalPiece` Builders from `earlyTree` and `normTreeB`/`normTreeC` -/

theorem piece_of_earlyMem {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1) (jd2 : 2 ≤ jetDegree G)
    (c : EarlyCheck) (hmem : earlyTree.memCmp cmpEarly c = true)
    (hjd : jetDegree G ≤ c.a) (hsd : seedDegree G ≤ c.shi)
    (hav : ∀ sid ∈ earlyEntries.getD c.idx ⟨[], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1⟩ |>.ids,
      (stageAllowed c.amask c.p4 c.pw c.pd c.u5 sid || (c.allowSolo && soloAllowed c.amask c.a c.slo sid)) = true →
      ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
        (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179720 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q) :
    Nonempty (NormalPiece F Crt (zeroSet F G) c.cap 0 0) := by
  obtain ⟨hlt, hok⟩ := earlyMem_sound hmem
  unfold TableValid.earlyOneOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨ha_eq, hs_le⟩, hcap_le⟩, hids⟩ := hok
  have hcard := early_card_of_entry F Crt c.idx hlt lo hi noPole residues prime slope jd2
    (by omega) (by omega) (fun sid hsid => by
      have hget : earlyEntries.getD c.idx ⟨[], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1⟩ = earlyEntries[c.idx] := by
        simp [Array.getD, hlt]
      exact hav sid (by rwa [hget]) (List.all_eq_true.mp hids sid hsid))
  exact ⟨NormalPiece.ofCard F Crt (hcard.trans hcap_le)⟩

theorem piece_of_normMem {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1) (jd2 : 2 ≤ jetDegree G)
    (c : NormCheck) (hmem : (normTreeB.memCmp cmpNorm c || normTreeC.memCmp cmpNorm c) = true)
    (hjd : jetDegree G ≤ c.a) (hsd : seedDegree G ≤ c.shi)
    (hav : ∀ sid ∈ (normEntryAt c.idx).ids,
      (stageAllowed c.amask c.p4 c.pw c.pd c.u5 sid || (c.allowSolo && soloAllowed c.amask c.a c.slo sid)) = true →
      ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
        (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179720 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q) :
    Nonempty (NormalPiece F Crt (zeroSet F G) c.fee c.eStop c.vStop) := by
  obtain ⟨hlt, hok⟩ := normMem_sound hmem
  unfold TableValid.normOneOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨ha_eq, hs_le⟩, hfee_eq⟩, he_eq⟩, hv_eq⟩, hids⟩ := hok
  obtain ⟨P⟩ := normal_piece_of_entry F Crt c.idx hlt lo hi noPole residues prime slope
    (by omega) (by omega) (fun sid hsid => hav sid hsid (List.all_eq_true.mp hids sid hsid))
  exact ⟨P.mono Subset.rfl (le_of_eq hfee_eq) (le_of_eq he_eq) (le_of_eq hv_eq)⟩

/-! ### 3. Light & Heavy Lookup `NormalPiece` Builders -/

theorem piece_of_light {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128746 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hnH : ¬ IsHeavy G)
    (amask : ℕ) (ha1 : 1 ≤ amask) (ha30 : amask ≤ 30) (p4 pw pd : Bool)
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q)
    (hp4 : p4 = true → ∃ Q ∈ evaluated Crt (word M) HelperForbid.reqP4_20.bank.shape
      (Lower6960.HelperSource.cutoffCount HelperForbid.reqP4_20.bank.shape 179720 M.overhead.toNat 20 - 1), ¬ G ∣ Q)
    (hw4 : pw = true → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179720 M.overhead.toNat 401 - 1), ¬ G ∣ Q)
    (hd4 : pd = true → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179720 M.overhead.toNat 555 - 1), ¬ G ∣ Q) :
    Nonempty (NormalPiece F Crt (zeroSet F G) (lightLookup amask p4 pw pd).fee 0 0) := by
  have hm : amask ∈ (List.range 30).map (· + 1) :=
    List.mem_map.mpr ⟨amask - 1, List.mem_range.mpr (by omega), by omega⟩
  have h1 := List.all_eq_true.mp lightLookup_all_ok amask hm
  have h2 := List.all_eq_true.mp h1 p4 (by cases p4 <;> simp)
  have h3 := List.all_eq_true.mp h2 pw (by cases pw <;> simp)
  have h4 := List.all_eq_true.mp h3 pd (by cases pd <;> simp)
  unfold TableValid.lightRecOk at h4
  simp only [Bool.and_eq_true] at h4
  obtain ⟨⟨⟨⟨⟨⟨he2, he3a⟩, he3b⟩, he3c⟩, he4⟩, he5⟩, he6⟩ := h4
  have hStage : ∀ sid, stageAllowed amask (p4 && (((amask >>> 3) &&& 1) == 0)) pw pd false sid = true →
      ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
        (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179720 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q := by
    intro sid hsid
    exact avoids_stageAllowed hi Crt (word M) amask _ pw pd false hH
      (fun h => hp4 (Bool.and_eq_true_iff.mp h).1)
      (fun h => hw4 (Bool.and_eq_true_iff.mp h).1)
      (fun h => hd4 (Bool.and_eq_true_iff.mp h).1)
      (fun h => by simp at h) (fun h => by simp at h) hsid
  have hDisp (a slo : ℕ) (ha_eq : jetDegree G = a) (hslo : slo ≤ seedDegree G) (ha3 : 3 ≤ a) :
      ∀ sid, (stageAllowed amask (p4 && (((amask >>> 3) &&& 1) == 0)) pw pd false sid ||
              ((!pw && !pd && decide (amask ≤ 3)) && soloAllowed amask a slo sid)) = true →
      ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
        (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179720 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q := by
    intro sid hsid
    rcases Bool.or_eq_true_iff.mp hsid with hst | hso
    · exact hStage sid hst
    · have hso' := (Bool.and_eq_true_iff.mp hso).2
      exact avoids_soloAllowed lo hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
        amask a slo ha_eq hslo hH (by omega) hso'
        (fun h => by subst h; simp [soloAllowed] at hso'; omega)
        (fun h => by subst h; simp [soloAllowed] at hso'; omega)
  have hdeg : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨ jetDegree G = 5 ∨ jetDegree G = 6 := by
    by_cases h7 : jetDegree G = 7
    · exact (hnH (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, sd1⟩)))))).elim
    · omega
  rcases hdeg with hd | hd | hd | hd | hd
  · -- a = 2, s ≤ 18
    have hs18 : seedDegree G ≤ 18 := by
      by_contra hgt; exact hnH (Or.inl ⟨by omega, by omega⟩)
    split_ifs at he2 with h9999
    · have hcap : seedCap28 18 ≤ (lightLookup amask p4 pw pd).fee := of_decide_eq_true he2
      have hcard := seed_zero_card_le_28 F (filter_subset _ Γ) Crt lo (hi.trans (by decide)) noPole
        residues (by decide) (by decide) prime slope hd hs18
        (fun γ hγ => (mem_filter.mp hγ).2)
      exact ⟨NormalPiece.ofCard F Crt (hcard.trans hcap)⟩
    · exact piece_of_earlyMem F Crt lo hi noPole residues prime slope jd2 _ he2 (by dsimp; omega) hs18
        (fun sid _ hsid => hStage sid (by simpa using hsid))
  · -- a = 3, s ≤ 10
    have hs10 : seedDegree G ≤ 10 := by
      by_contra hgt; exact hnH (Or.inr (Or.inl ⟨by omega, by omega⟩))
    by_cases hs5 : seedDegree G ≤ 5
    · exact piece_of_earlyMem F Crt lo hi noPole residues prime slope jd2 _ he3a (by dsimp; omega) hs5
        (fun sid _ hsid => hDisp 3 1 hd sd1 (by omega) sid hsid)
    · by_cases hs8 : seedDegree G ≤ 8
      · exact piece_of_earlyMem F Crt lo hi noPole residues prime slope jd2 _ he3b (by dsimp; omega) hs8
          (fun sid _ hsid => hDisp 3 6 hd (by omega) (by omega) sid hsid)
      · exact piece_of_earlyMem F Crt lo hi noPole residues prime slope jd2 _ he3c (by dsimp; omega) hs10
          (fun sid _ hsid => hDisp 3 9 hd (by omega) (by omega) sid hsid)
  · -- a = 4, s ≤ 9
    have hs9 : seedDegree G ≤ 9 := by
      by_contra hgt; exact hnH (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    exact piece_of_earlyMem F Crt lo hi noPole residues prime slope jd2 _ he4 (by dsimp; omega) hs9
      (fun sid _ hsid => hDisp 4 1 hd sd1 (by omega) sid hsid)
  · -- a = 5, s ≤ 7
    have hs7 : seedDegree G ≤ 7 := by
      by_contra hgt; exact hnH (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    exact piece_of_earlyMem F Crt lo hi noPole residues prime slope jd2 _ he5 (by dsimp; omega) hs7
      (fun sid _ hsid => hDisp 5 1 hd sd1 (by omega) sid hsid)
  · -- a = 6, s ≤ 6
    have hs6 : seedDegree G ≤ 6 := by
      by_contra hgt; exact hnH (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
    exact piece_of_earlyMem F Crt lo hi noPole residues prime slope jd2 _ he6 (by dsimp; omega) hs6
      (fun sid _ hsid => hDisp 6 1 hd sd1 (by omega) sid hsid)

theorem heavyMinOf_le_seedDegree {G : Jet} (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (hH : IsHeavy G) :
    heavyMinOf (jetDegree G) ≤ seedDegree G := by
  unfold IsHeavy at hH
  have hdeg : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨
      jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
  rcases hdeg with ha | ha | ha | ha | ha | ha <;>
    rw [ha] at hH ⊢ <;>
    simp only [heavyMinOf] <;>
    rcases hH with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem piece_of_heavy {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7)
    (hHvy : IsHeavy G)
    (smask : ℕ) (hs1 : 1 ≤ smask) (hs30 : smask ≤ 30)
    (hsmax : seedDegree G ≤ smaxMask smask (jetDegree G))
    (p4 pw pd u5 : Bool) (hNotSolo : ¬(31 - smask ≤ 3 ∧ pw = false ∧ pd = false))
    (hH : ∀ k : Fin 5, (((31 - smask) >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q)
    (hp4 : p4 = true → ∃ Q ∈ evaluated Crt (word M) HelperForbid.reqP4_20.bank.shape
      (Lower6960.HelperSource.cutoffCount HelperForbid.reqP4_20.bank.shape 179720 M.overhead.toNat 20 - 1), ¬ G ∣ Q)
    (hw4 : (pw && !(u5 && (pw || pd))) = true → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179720 M.overhead.toNat 401 - 1), ¬ G ∣ Q)
    (hd4 : (pd && !(u5 && (pw || pd))) = true → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179720 M.overhead.toNat 555 - 1), ¬ G ∣ Q)
    (hw5 : (pw && (u5 && (pw || pd))) = true → ∃ Q ∈ evaluated Crt (word M) RescueSrc.bankPW5H.shape
      (Lower6960.HelperSource.cutoffCount RescueSrc.bankPW5H.shape 179720 M.overhead.toNat 450 - 1), ¬ G ∣ Q)
    (hd5 : (pd && (u5 && (pw || pd))) = true → ∃ Q ∈ evaluated Crt (word M) RescueSrc.bankPD5H.shape
      (Lower6960.HelperSource.cutoffCount RescueSrc.bankPD5H.shape 179720 M.overhead.toNat 600 - 1), ¬ G ∣ Q) :
    let r := heavyLookup (31 - smask) p4 pw pd u5 (jetDegree G) (smaxMask smask (jetDegree G))
    Nonempty (NormalPiece F Crt (zeroSet F G) r.fee r.eStop r.vStop) := by
  have hm : smask ∈ (List.range 30).map (· + 1) :=
    List.mem_map.mpr ⟨smask - 1, List.mem_range.mpr (by omega), by omega⟩
  have ha_mem : jetDegree G ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) := by
    have : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨
           jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases this with h | h | h | h | h | h <;> simp [h]
  have hok := List.all_eq_true.mp heavyLookup_all_ok smask hm
  have hok := List.all_eq_true.mp hok p4 (by cases p4 <;> simp)
  have hok := List.all_eq_true.mp hok pw (by cases pw <;> simp)
  have hok := List.all_eq_true.mp hok pd (by cases pd <;> simp)
  have hok := List.all_eq_true.mp hok u5 (by cases u5 <;> simp)
  have hok := List.all_eq_true.mp hok (jetDegree G) ha_mem
  unfold TableValid.heavyRecOk at hok
  have hnsBool : (decide (31 - smask ≤ 3) && !pw && !pd) = false := by
    cases pw <;> cases pd <;> simp_all
  have hmin : heavyMinOf (jetDegree G) ≤ smaxMask smask (jetDegree G) :=
    (heavyMinOf_le_seedDegree jd2 jd7 hHvy).trans hsmax
  simp only [hnsBool, Bool.false_eq_true, ↓reduceIte, hmin] at hok
  have hStage : ∀ sid, stageAllowed (31 - smask) (p4 && (((31 - smask) >>> 3 &&& 1) == 0)) pw pd
      (u5 && (pw || pd)) sid = true →
      ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
        (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179720 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q := by
    intro sid hsid
    exact avoids_stageAllowed hi Crt (word M) (31 - smask) _ pw pd _ hH
      (fun h => hp4 (Bool.and_eq_true_iff.mp h).1) hw4 hd4 hw5 hd5 hsid
  by_cases h7 : jetDegree G = 7
  · simp only [h7, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨he0, hv0⟩, hmem⟩ := hok
    obtain ⟨P⟩ := piece_of_earlyMem F Crt lo hi noPole residues prime slope jd2 _ hmem (by omega)
      (by simpa [h7] using hsmax) (fun sid _ hsid => hStage sid (by simpa [h7] using hsid))
    dsimp only
    rw [h7, he0, hv0]
    exact ⟨P⟩
  · have hne7 : (jetDegree G == 7) = false := beq_false_of_ne h7
    simp only [hne7, Bool.false_eq_true, ↓reduceIte] at hok
    exact piece_of_normMem F Crt lo hi noPole residues prime slope jd2 _ hok le_rfl hsmax
      (fun sid _ hsid => hStage sid (by simpa using hsid))

/-! ### 4. Solo Interval `NormalPiece` Builder (`amask ∈ {1, 2, 3}`) -/

private theorem soloIvls_cover_check :
    ([(1, 30), (2, 29), (3, 28)] : List (ℕ × ℕ)).all (fun (am, sm) =>
      ([2, 3, 4, 5, 6, 7] : List ℕ).all (fun a =>
        let smax := smaxMask sm a
        ((List.range smax).map (· + 1)).all (fun s =>
          let ih := decide (heavyMinOf a ≤ s)
          let ivls := if ih then soloHeavyIvls am sm else soloLightIvls am
          ivls.any (fun iv =>
            iv.kind != .low && (iv.a == a) && decide (iv.slo ≤ s) && decide (s ≤ iv.shi))))) = true := by
  decide +kernel

private theorem soloLow_mem_check :
    ([(1, 30), (2, 29), (3, 28)] : List (ℕ × ℕ)).all (fun (am, sm) =>
      (soloHeavyIvls am sm).contains ⟨2, 27, 46, .low, 0, 21000000000000000, 0, 0, 7⟩) = true := by
  decide +kernel

private theorem soloNorm_fin_exact :
    ([(1, 30), (2, 29), (3, 28)] : List (ℕ × ℕ)).all (fun (am, sm) =>
      (soloHeavyIvls am sm).all (fun iv =>
        match iv.kind with
        | .norm =>
          (normEntryAt iv.idx).ids.all (fun sid =>
            match sid with
            | .fin ⟨0, _⟩ => decide (iv.a = 2 ∧ iv.slo = 27 ∧ iv.shi = 27)
            | .fin ⟨1, _⟩ => decide (iv.a = 2 ∧ iv.slo = 28 ∧ iv.shi = 28)
            | _ => true)
        | .early =>
          (earlyEntries.getD iv.idx ⟨[], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1⟩).ids.all (fun sid =>
            match sid with
            | .fin ⟨0, _⟩ | .fin ⟨1, _⟩ => false
            | _ => true)
        | _ => true) &&
      (soloLightIvls am).all (fun iv =>
        match iv.kind with
        | .early =>
          (earlyEntries.getD iv.idx ⟨[], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1⟩).ids.all (fun sid =>
            match sid with
            | .fin ⟨0, _⟩ | .fin ⟨1, _⟩ => false
            | _ => true)
        | _ => true)) = true := by
  decide +kernel

private theorem extraEarly_stages_ok :
    extraEarly_a3s11_am1.ids.all (soloAllowed 1 3 11) &&
    extraEarly_a3s11_am2.ids.all (soloAllowed 2 3 11) &&
    extraEarly_a3s11_am3.ids.all (soloAllowed 3 3 11) = true := by
  decide +kernel

private theorem threshold_vals :
    Prefix6969Early.threshold ⟨26, by decide⟩ = 306219 ∧
    Prefix6969Early.threshold ⟨27, by decide⟩ = 306056 ∧
    Prefix6969Early.threshold ⟨28, by decide⟩ = 305888 ∧
    Prefix6969Early.threshold ⟨39, by decide⟩ = 303640 := by
  decide +kernel

private theorem seed_vals :
    Prefix6969Early.seed ⟨26, by decide⟩ = 27 ∧
    Prefix6969Early.seed ⟨27, by decide⟩ = 28 ∧
    Prefix6969Early.seed ⟨28, by decide⟩ = 29 ∧
    Prefix6969Early.seed ⟨39, by decide⟩ = 40 := by
  decide +kernel

theorem piece_of_solo {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128746 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (amask : ℕ) (ham : amask = 1 ∨ amask = 2 ∨ amask = 3)
    (hsmax : seedDegree G ≤ smaxMask (31 - amask) (jetDegree G))
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q) :
    ∃ iv ∈ (if IsHeavy G then soloHeavyIvls amask (31 - amask) else soloLightIvls amask),
      iv.a = jetDegree G ∧ iv.slo ≤ seedDegree G ∧ seedDegree G ≤ iv.shi ∧
      Nonempty (NormalPiece F Crt (zeroSet F G) iv.fee iv.eStop iv.vStop) := by
  let W := RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw
  have hpair_mem : (amask, 31 - amask) ∈ ([(1, 30), (2, 29), (3, 28)] : List (ℕ × ℕ)) := by
    rcases ham with rfl | rfl | rfl <;> simp
  let lowIvl : SoloIvl := ⟨2, 27, 46, .low, 0, 21000000000000000, 0, 0, 7⟩
  have hlowMem : lowIvl ∈ soloHeavyIvls amask (31 - amask) := by
    have h := List.all_eq_true.mp soloLow_mem_check (amask, 31 - amask) hpair_mem
    exact List.contains_iff_mem.mp h
  have mkLow (ha2 : jetDegree G = 2) (hs27 : 27 ≤ seedDegree G) (hs46 : seedDegree G ≤ 46)
      (idx : Fin 56) (hcap : seedDegree G ≤ Prefix6969Early.seed idx)
      (hWlt : W < Prefix6969Early.threshold idx) :
      ∃ iv ∈ (if IsHeavy G then soloHeavyIvls amask (31 - amask) else soloLightIvls amask),
        iv.a = jetDegree G ∧ iv.slo ≤ seedDegree G ∧ seedDegree G ≤ iv.shi ∧
        Nonempty (NormalPiece F Crt (zeroSet F G) iv.fee iv.eStop iv.vStop) := by
    have hHvy : IsHeavy G := Or.inl ⟨by omega, by omega⟩
    have hcard := LowWeight.low_count F (filter_subset _ Γ) lo hi noPole
      (fun γ hγ => residues γ (mem_filter.mp hγ).1) phys prime slope ha2 idx hcap hWlt
      (fun γ hγ => (mem_filter.mp hγ).2)
    refine ⟨lowIvl, by simp [hHvy, hlowMem], by simp [lowIvl, ha2], by simp [lowIvl, hs27],
      by simp [lowIvl, hs46], ⟨NormalPiece.ofCard F Crt (by simpa [lowIvl, Prefix6969Early.lowFee] using hcard)⟩⟩
  by_cases hL27 : jetDegree G = 2 ∧ seedDegree G = 27 ∧ W < 306219
  · exact mkLow hL27.1 (by omega) (by omega) ⟨26, by decide⟩ (by rw [seed_vals.1]; omega)
      (by rw [threshold_vals.1]; exact hL27.2.2)
  by_cases hL28 : jetDegree G = 2 ∧ seedDegree G = 28 ∧ W < 306056
  · exact mkLow hL28.1 (by omega) (by omega) ⟨27, by decide⟩ (by rw [seed_vals.2.1]; omega)
      (by rw [threshold_vals.2.1]; exact hL28.2.2)
  by_cases hL29 : jetDegree G = 2 ∧ seedDegree G = 29 ∧ W < 305888
  · exact mkLow hL29.1 (by omega) (by omega) ⟨28, by decide⟩ (by rw [seed_vals.2.2.1]; omega)
      (by rw [threshold_vals.2.2.1]; exact hL29.2.2)
  by_cases hL30 : jetDegree G = 2 ∧ 30 ≤ seedDegree G ∧ seedDegree G ≤ 40 ∧ W < 303640
  · exact mkLow hL30.1 (by omega) (by omega) ⟨39, by decide⟩ (by rw [seed_vals.2.2.2]; omega)
      (by rw [threshold_vals.2.2.2]; exact hL30.2.2.2)
  have ha_mem : jetDegree G ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) := by
    have : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨
           jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases this with h | h | h | h | h | h <;> simp [h]
  have hs_mem : seedDegree G ∈ (List.range (smaxMask (31 - amask) (jetDegree G))).map (· + 1) :=
    List.mem_map.mpr ⟨seedDegree G - 1, List.mem_range.mpr (by omega), by omega⟩
  have hcov := List.all_eq_true.mp soloIvls_cover_check (amask, 31 - amask) hpair_mem
  have hcov := List.all_eq_true.mp hcov (jetDegree G) ha_mem
  have hcov := List.all_eq_true.mp hcov (seedDegree G) hs_mem
  have hHeavyIff : IsHeavy G ↔ heavyMinOf (jetDegree G) ≤ seedDegree G := by
    constructor
    · exact heavyMinOf_le_seedDegree jd2 jd7
    · intro hle
      have : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨
             jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
      rcases this with h | h | h | h | h | h
      · exact Or.inl ⟨by omega, by simpa [h, heavyMinOf] using hle⟩
      · exact Or.inr (Or.inl ⟨by omega, by simpa [h, heavyMinOf] using hle⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by simpa [h, heavyMinOf] using hle⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by simpa [h, heavyMinOf] using hle⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by simpa [h, heavyMinOf] using hle⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, sd1⟩))))
  have hListEq : (if decide (heavyMinOf (jetDegree G) ≤ seedDegree G) then soloHeavyIvls amask (31 - amask) else soloLightIvls amask) =
      (if IsHeavy G then soloHeavyIvls amask (31 - amask) else soloLightIvls amask) := by
    by_cases hHvy : IsHeavy G
    · have hle : heavyMinOf (jetDegree G) ≤ seedDegree G := hHeavyIff.mp hHvy
      simp [hHvy, hle]
    · have hlt : ¬(heavyMinOf (jetDegree G) ≤ seedDegree G) := fun h => hHvy (hHeavyIff.mpr h)
      simp [hHvy, hlt]
  dsimp only at hcov
  rw [hListEq] at hcov
  obtain ⟨iv, hiv_mem, hiv_cond⟩ := List.any_eq_true.mp hcov
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hiv_cond
  obtain ⟨⟨⟨hneLow, ha_eq⟩, hslo⟩, hshi⟩ := hiv_cond
  have hok_pair := List.all_eq_true.mp soloIvls_all_ok (amask, 31 - amask) hpair_mem
  simp only [Bool.and_eq_true] at hok_pair
  have hiv_ok : TableValid.soloIvlOk amask iv = true := by
    by_cases hHvy : IsHeavy G
    · simp only [hHvy, ↓reduceIte] at hiv_mem
      exact List.all_eq_true.mp hok_pair.2 iv hiv_mem
    · simp only [hHvy, ↓reduceIte] at hiv_mem
      exact List.all_eq_true.mp hok_pair.1 iv hiv_mem
  have hfin_pair := List.all_eq_true.mp soloNorm_fin_exact (amask, 31 - amask) hpair_mem
  simp only [Bool.and_eq_true] at hfin_pair
  refine ⟨iv, hiv_mem, ha_eq, hslo, hshi, ?_⟩
  have hAvStage : ∀ sid, stageAllowed amask false false false false sid = true →
      ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
        (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179720 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q := by
    intro sid hsid
    exact avoids_stageAllowed hi Crt (word M) amask false false false false hH
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) hsid
  have hW29 : iv.a = 2 → 29 ≤ iv.slo →
      (seedDegree G = 29 → 305888 ≤ W) ∧ (30 ≤ seedDegree G → seedDegree G ≤ 40 → 303640 ≤ W) := by
    intro h2 _
    exact ⟨fun hs29 => by by_contra hlt; exact hL29 ⟨by omega, hs29, by omega⟩,
           fun hs30 hs40 => by by_contra hlt; exact hL30 ⟨by omega, hs30, hs40, by omega⟩⟩
  unfold TableValid.soloIvlOk at hiv_ok
  cases hkind : iv.kind <;> rw [hkind] at hiv_ok
  · -- .o2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hiv_ok
    obtain ⟨⟨⟨⟨hiva, hshi28⟩, hcap⟩, he0⟩, hv0⟩ := hiv_ok
    have hcard := seed_zero_card_le_28 F (filter_subset _ Γ) Crt lo (hi.trans (by decide)) noPole
      residues (by omega) hshi28 prime slope (by omega) hshi
      (fun γ hγ => (mem_filter.mp hγ).2)
    rw [he0, hv0]
    exact ⟨NormalPiece.ofCard F Crt (hcard.trans hcap)⟩
  · -- .norm
    have hfinN : (normEntryAt iv.idx).ids.all (fun sid =>
        match sid with
        | .fin ⟨0, _⟩ => decide (iv.a = 2 ∧ iv.slo = 27 ∧ iv.shi = 27)
        | .fin ⟨1, _⟩ => decide (iv.a = 2 ∧ iv.slo = 28 ∧ iv.shi = 28)
        | _ => true) = true := by
      by_cases hHvy : IsHeavy G
      · simp only [hHvy, ↓reduceIte] at hiv_mem
        have h := List.all_eq_true.mp hfin_pair.1 iv hiv_mem
        simpa [hkind] using h
      · simp only [hHvy, ↓reduceIte] at hiv_mem
        rcases ham with rfl | rfl | rfl <;> simp [soloLightIvls] at hiv_mem <;>
          rcases hiv_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hkind
    exact piece_of_normMem F Crt lo hi noPole residues prime slope jd2 _ hiv_ok (by dsimp; omega) hshi
      (fun sid hsid_in hsid => by
        rcases Bool.or_eq_true_iff.mp hsid with hst | hso
        · exact hAvStage sid hst
        · have hso' : soloAllowed amask iv.a iv.slo sid = true := by simpa using hso
          have hfx := List.all_eq_true.mp hfinN sid hsid_in
          exact avoids_soloAllowed lo hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
            amask iv.a iv.slo ha_eq.symm hslo hH hW29 hso'
            (fun h => by
              subst h; simp only [decide_eq_true_eq] at hfx
              by_contra hlt; exact hL27 ⟨by omega, by omega, by omega⟩)
            (fun h => by
              subst h; simp only [decide_eq_true_eq] at hfx
              by_contra hlt; exact hL28 ⟨by omega, by omega, by omega⟩))
  · -- .early
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hiv_ok
    obtain ⟨⟨he0, hv0⟩, hmem⟩ := hiv_ok
    have hfinE : (earlyEntries.getD iv.idx ⟨[], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1⟩).ids.all (fun sid =>
        match sid with
        | .fin ⟨0, _⟩ | .fin ⟨1, _⟩ => false
        | _ => true) = true := by
      by_cases hHvy : IsHeavy G
      · simp only [hHvy, ↓reduceIte] at hiv_mem
        have h := List.all_eq_true.mp hfin_pair.1 iv hiv_mem
        simpa [hkind] using h
      · simp only [hHvy, ↓reduceIte] at hiv_mem
        have h := List.all_eq_true.mp hfin_pair.2 iv hiv_mem
        simpa [hkind] using h
    rw [he0, hv0]
    exact piece_of_earlyMem F Crt lo hi noPole residues prime slope jd2 _ hmem (by dsimp; omega) hshi
      (fun sid hsid_in hsid => by
        rcases Bool.or_eq_true_iff.mp hsid with hst | hso
        · exact hAvStage sid hst
        · have hso' : soloAllowed amask iv.a iv.slo sid = true := by simpa using hso
          have hfx := List.all_eq_true.mp hfinE sid hsid_in
          exact avoids_soloAllowed lo hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
            amask iv.a iv.slo ha_eq.symm hslo hH hW29 hso'
            (fun h => by subst h; simp at hfx)
            (fun h => by subst h; simp at hfx))
  · -- .low (ruled out by hneLow!)
    exact (hneLow hkind).elim
  · -- .extraEarly (`a = 3, s = 11`)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hiv_ok
    obtain ⟨⟨⟨⟨⟨⟨ha3, hslo11⟩, hshi11⟩, _⟩, he0⟩, hv0⟩, hcap⟩ := hiv_ok
    rw [he0, hv0]
    have hex_st := extraEarly_stages_ok
    simp only [Bool.and_eq_true] at hex_st
    have hAv3 : ∀ sid, soloAllowed amask 3 11 sid = true →
        ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
          (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179720 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q := by
      intro sid hsid
      exact avoids_soloAllowed lo hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
        amask 3 11 (by omega) (by omega) hH (by omega) hsid
        (fun h => by subst h; simp [soloAllowed] at hsid)
        (fun h => by subst h; simp [soloAllowed] at hsid)
    rcases ham with rfl | rfl | rfl
    · have hcap' : extraEarly_a3s11_am1.totalCap ≤ iv.fee := of_decide_eq_true hcap
      have hcard := early_card_of_spec F Crt extraEarly_a3s11_am1.toSpec extraEarly_a3s11_am1_ok
        lo hi noPole residues prime slope jd2
        (by dsimp [extraEarly_a3s11_am1, EarlyEntry.toSpec]; omega)
        (by dsimp [extraEarly_a3s11_am1, EarlyEntry.toSpec]; omega) (fun st hst => by
          obtain ⟨sid, hsid, rfl⟩ := List.mem_map.mp hst
          exact hAv3 sid (List.all_eq_true.mp hex_st.1.1 sid hsid))
      exact ⟨NormalPiece.ofCard F Crt (hcard.trans hcap')⟩
    · have hcap' : extraEarly_a3s11_am2.totalCap ≤ iv.fee := of_decide_eq_true hcap
      have hcard := early_card_of_spec F Crt extraEarly_a3s11_am2.toSpec extraEarly_a3s11_am2_ok
        lo hi noPole residues prime slope jd2
        (by dsimp [extraEarly_a3s11_am2, EarlyEntry.toSpec]; omega)
        (by dsimp [extraEarly_a3s11_am2, EarlyEntry.toSpec]; omega) (fun st hst => by
          obtain ⟨sid, hsid, rfl⟩ := List.mem_map.mp hst
          exact hAv3 sid (List.all_eq_true.mp hex_st.1.2 sid hsid))
      exact ⟨NormalPiece.ofCard F Crt (hcard.trans hcap')⟩
    · have hcap' : extraEarly_a3s11_am3.totalCap ≤ iv.fee := of_decide_eq_true hcap
      have hcard := early_card_of_spec F Crt extraEarly_a3s11_am3.toSpec extraEarly_a3s11_am3_ok
        lo hi noPole residues prime slope jd2
        (by dsimp [extraEarly_a3s11_am3, EarlyEntry.toSpec]; omega)
        (by dsimp [extraEarly_a3s11_am3, EarlyEntry.toSpec]; omega) (fun st hst => by
          obtain ⟨sid, hsid, rfl⟩ := List.mem_map.mp hst
          exact hAv3 sid (List.all_eq_true.mp hex_st.2 sid hsid))
      exact ⟨NormalPiece.ofCard F Crt (hcard.trans hcap')⟩

end
end Koala6971.Band2295.PieceBridge
