import ProximityPrize.SubmissionLower.Band2316_RescueTables

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

/-!
# Semantic `NormalPiece` Builders (`Band2316_PieceBridge`)

Lightweight bridge (imports ONLY `Band2316_RescueTables`, ZERO `WideProfiles`) connecting the
kernel-verified lookup tables (`lightLookup_all_ok`, `heavyLookup_all_ok`, `heavyNoPair_all_ok`,
`caseII_all_ok`) directly to semantic
`NormalPiece F Crt (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)) fee eStop vStop`.
-/

namespace Koala6972.Band2316.PieceBridge
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open Koala6972.Band2316.Helper5 (helperBank helperCutoff helperReserve)
open Koala6972.Band2316.RescueSrc (IsHeavy)
open Koala6972.Band2316.NormalMerge (NormalPiece)
open Koala6972.Band2316.RescuePlans
  (StageId stageOfId stageAllowed soloAllowed avoids_helper_res0 avoids_helper_resR avoids_stageAllowed
   earlyAt normAt early_card_of_entry normal_piece_of_entry)
open Koala6972.Band2316.RescueTables
  (lightLookup heavyLookup heavyNoPairIvls EntryKind HeavyIvl smaxMask heavyMinOf
   earlyEntryOk normEntryOk lightOneOk lightLookup_all_ok heavyOneOk heavyLookup_all_ok
   heavyIvlOk heavyNoPairCovers heavyNoPair_all_ok)
open Koala6972.Order2 (seedCap seed_zero_card_le_30)
open scoped Classical

/-- Convenience abbreviation for the zero locus of `G` inside `Γ`. -/
abbrev zeroSet {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ) (G : Jet) : Finset K :=
  Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)

/-! ### 1. Complete `soloAllowed` Avoidance Dispatcher -/

theorem avoids_soloAllowed {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128721 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (amask a slo : ℕ) (ha : jetDegree G = a) (hslo : slo ≤ seedDegree G)
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q)
    (hW31 : a = 2 → 31 ≤ slo →
      299051 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    {sid : StageId} (hal : soloAllowed amask a slo sid = true) :
    ∃ Q ∈ evaluated Crt word (stageOfId sid).1.shape
      (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179711 h (stageOfId sid).2 - 1), ¬ G ∣ Q := by
  have hirr : Irreducible G := prime.irreducible
  have hsl : 0 < G.natDegree := by omega
  have hus : UsesSeed G := by
    by_contra hno
    have h0 : seedDegree G = 0 :=
      Nat.le_zero.mp ((K1_14_2_2_2_1.seedDegree_le G 0).2 fun j' i' => by
        by_contra hpos; exact hno ⟨j', i', by omega⟩)
    omega
  have hw3 : 3 ≤ jetDegree G → 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h3; have := Nat.mul_le_mul_right 128721 h3; omega
  have hw4 : 4 ≤ jetDegree G → 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h4; have := Nat.mul_le_mul_right 128721 h4; omega
  have hw5 : 5 ≤ jetDegree G → 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h5; have := Nat.mul_le_mul_right 128721 h5; omega
  cases sid with
  | h0 k => exact avoids_helper_res0 hi Crt word k (hH k (by simpa [soloAllowed] using hal))
  | hR k => exact avoids_helper_resR Crt word k (hH k (by simpa [soloAllowed] using hal))
  | w4 => simp [soloAllowed] at hal
  | d4 => simp [soloAllowed] at hal
  | solo idx =>
    rcases idx with ⟨n, hn⟩
    interval_cases n
    all_goals simp only [soloAllowed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Nat.reduceLT, ↓reduceIte] at hal
    -- 0..5: a = 2, 31 ≤ slo, W ≥ 299051
    · exact RescueSrc.av_a2_31_s0 lo hi Crt word phys hirr hsl hus jd2 (hW31 hal.1 hal.2) (by omega)
    · exact RescueSrc.av_a2_31_s1 lo hi Crt word phys hirr hsl hus jd2 (hW31 hal.1 hal.2) (by omega)
    · exact RescueSrc.av_a2_31_s2 lo hi Crt word phys hirr hsl hus jd2 (hW31 hal.1 hal.2) (by omega)
    · exact RescueSrc.av_a2_31_s3 lo hi Crt word phys hirr hsl hus jd2 (hW31 hal.1 hal.2) (by omega)
    · exact RescueSrc.av_a2_31_s4 lo hi Crt word phys hirr hsl hus jd2 (hW31 hal.1 hal.2) (by omega)
    · exact RescueSrc.av_a2_31_s5 lo hi Crt word phys hirr hsl hus jd2 (hW31 hal.1 hal.2) (by omega)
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
    -- 26..30: a = 3, s ≥ 15
    · exact RescueSrc.av_a3_15_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_15_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_15_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_15_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_15_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    -- 31..35: a = 3, s ≥ 18
    · exact RescueSrc.av_a3_18_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_18_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_18_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_18_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_18_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    -- 36..40: a = 3, s ≥ 22
    · exact RescueSrc.av_a3_22_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_22_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_22_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_22_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_22_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    -- 41..45: a = 3, s ≥ 25
    · exact RescueSrc.av_a3_25_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_25_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_25_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_25_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_25_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    -- 46..51: a = 3, s ≥ 35
    · exact RescueSrc.av_a3_35_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_35_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_35_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_35_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_35_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact RescueSrc.av_a3_35_s5 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    -- 52..56: a = 4, s ≥ 1
    · exact RescueSrc.av_a4_1_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_1_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_1_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_1_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_1_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    -- 57..62: a = 4, s ≥ 10
    · exact RescueSrc.av_a4_10_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_10_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_10_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_10_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_10_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact RescueSrc.av_a4_10_s5 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    -- 63..68: a ≥ 5, s ≥ 1
    · exact RescueSrc.av_a5_1_s0 lo hi Crt word phys hirr hsl hus (by omega) (hw5 (by omega)) (by omega)
    · exact RescueSrc.av_a5_1_s1 lo hi Crt word phys hirr hsl hus (by omega) (hw5 (by omega)) (by omega)
    · exact RescueSrc.av_a5_1_s2 lo hi Crt word phys hirr hsl hus (by omega) (hw5 (by omega)) (by omega)
    · exact RescueSrc.av_a5_1_s3 lo hi Crt word phys hirr hsl hus (by omega) (hw5 (by omega)) (by omega)
    · exact RescueSrc.av_a5_1_s4 lo hi Crt word phys hirr hsl hus (by omega) (hw5 (by omega)) (by omega)
    · exact RescueSrc.av_a5_1_s5 lo hi Crt word phys hirr hsl hus (by omega) (hw5 (by omega)) (by omega)

/-! ### 2. Semantic `NormalPiece` Builders from `earlyEntryOk` & `normEntryOk` -/

theorem piece_of_earlyEntryOk {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2316 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2350)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1) (jd2 : 2 ≤ jetDegree G)
    {amask : ℕ} {pw pd allowSolo : Bool} {a slo shi cap idx : ℕ}
    (hok : earlyEntryOk amask pw pd allowSolo a slo shi cap idx = true)
    (hjd : jetDegree G ≤ a) (hsd : seedDegree G ≤ shi)
    (hav : ∀ sid ∈ (earlyAt idx).ids,
      (stageAllowed amask pw pd sid || (allowSolo && soloAllowed amask a slo sid)) = true →
      ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
        (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179711 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q) :
    Nonempty (NormalPiece F Crt (zeroSet F G) cap 0 0) := by
  unfold earlyEntryOk at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hok
  obtain ⟨hlt, ⟨⟨⟨ha_eq, hs_le⟩, hcap_le⟩, hids⟩⟩ := hok
  have hcard := early_card_of_entry F Crt idx (by omega) lo hi noPole residues prime slope jd2
    (by omega) (by omega) (fun sid hsid => hav sid hsid (List.all_eq_true.mp hids sid hsid))
  exact ⟨NormalPiece.ofCard F Crt (hcard.trans hcap_le)⟩

theorem piece_of_normEntryOk {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2316 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2350)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    {amask : ℕ} {pw pd allowSolo : Bool} {a slo shi fee eStop vStop idx : ℕ}
    (hok : normEntryOk amask pw pd allowSolo a slo shi fee eStop vStop idx = true)
    (hjd : jetDegree G ≤ a) (hsd : seedDegree G ≤ shi)
    (hav : ∀ sid ∈ (normAt idx).ids,
      (stageAllowed amask pw pd sid || (allowSolo && soloAllowed amask a slo sid)) = true →
      ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
        (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179711 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q) :
    Nonempty (NormalPiece F Crt (zeroSet F G) fee eStop vStop) := by
  unfold normEntryOk at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hok
  obtain ⟨hlt, ⟨⟨⟨⟨⟨ha_eq, hs_le⟩, hfee_le⟩, he_le⟩, hv_le⟩, hids⟩⟩ := hok
  obtain ⟨P⟩ := normal_piece_of_entry F Crt idx (by omega) lo hi noPole residues prime slope
    (by omega) (by omega) (fun sid hsid => hav sid hsid (List.all_eq_true.mp hids sid hsid))
  exact ⟨P.mono Subset.rfl hfee_le he_le hv_le⟩

/-! ### 3. Light, Heavy-With-Pair & Heavy-No-Pair `NormalPiece` Builders -/

theorem heavyMinOf_le_seedDegree {G : Jet} (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7)
    (hH : IsHeavy G) : heavyMinOf (jetDegree G) ≤ seedDegree G := by
  unfold IsHeavy at hH
  rcases hH with ⟨_, hs⟩ | ⟨h3, hs⟩ | ⟨h4, hs⟩ | ⟨h5, hs⟩ | ⟨h6, hs⟩ | ⟨h7, hs⟩
  · have : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨ jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases this with h | h | h | h | h | h <;> rw [h] <;> simp only [heavyMinOf] <;> omega
  · have : jetDegree G = 3 ∨ jetDegree G = 4 ∨ jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases this with h | h | h | h | h <;> rw [h] <;> simp only [heavyMinOf] <;> omega
  · have : jetDegree G = 4 ∨ jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> simp only [heavyMinOf] <;> omega
  · have : jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases this with h | h | h <;> rw [h] <;> simp only [heavyMinOf] <;> omega
  · have : jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases this with h | h <;> rw [h] <;> simp only [heavyMinOf] <;> omega
  · have h : jetDegree G = 7 := by omega
    rw [h]; simp only [heavyMinOf]; omega

theorem piece_of_light {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2316 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2350)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128721 - 1 ≤
      RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hlight : ¬ IsHeavy G)
    (amask : ℕ) (ham1 : 1 ≤ amask) (ham30 : amask ≤ 30)
    (pw pd : Bool)
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q)
    (hw4 : pw = true → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179711 M.overhead.toNat 401 - 1), ¬ G ∣ Q)
    (hd4 : pd = true → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179711 M.overhead.toNat 555 - 1), ¬ G ∣ Q) :
    Nonempty (NormalPiece F Crt (zeroSet F G) (lightLookup amask pw pd).fee 0 0) := by
  have ham_mem : amask ∈ (List.range 30).map (· + 1) := by
    rw [List.mem_map]; exact ⟨amask - 1, List.mem_range.mpr (by omega), by omega⟩
  have h1 := List.all_eq_true.mp lightLookup_all_ok amask ham_mem
  have h2 := List.all_eq_true.mp h1 pw (by cases pw <;> simp)
  have hok := List.all_eq_true.mp h2 pd (by cases pd <;> simp)
  unfold lightOneOk at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hok2, hok3⟩, hok4⟩, hok5⟩, hok6⟩ := hok
  have hav_gen : ∀ (allowSolo : Bool) (a slo : ℕ) (ha : jetDegree G = a) (hslo : slo ≤ seedDegree G)
      (hno2 : a ≠ 2) (sid : StageId),
      (stageAllowed amask pw pd sid || (allowSolo && soloAllowed amask a slo sid)) = true →
      ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
        (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179711 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q := by
    intro allowSolo a slo ha hslo hno2 sid hsid
    rcases Bool.or_eq_true_iff.mp hsid with hst | hso
    · exact avoids_stageAllowed hi Crt (word M) amask pw pd hH hw4 hd4 hst
    · exact avoids_soloAllowed lo hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
        amask a slo ha hslo hH (fun h2 => (hno2 h2).elim) (Bool.and_eq_true_iff.mp hso).2
  have hnot : (jetDegree G = 2 ∧ seedDegree G ≤ 24) ∨
      (jetDegree G = 3 ∧ seedDegree G ≤ 15) ∨
      (jetDegree G = 4 ∧ seedDegree G ≤ 9) ∨
      (jetDegree G = 5 ∧ seedDegree G ≤ 7) ∨
      (jetDegree G = 6 ∧ seedDegree G ≤ 4) := by
    unfold IsHeavy at hlight; omega
  rcases hnot with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩
  · by_cases h9 : (lightLookup amask pw pd).e2 = 9999
    · simp only [h9, beq_self_eq_true, ↓reduceIte, Nat.ble_eq] at hok2
      have hcard := seed_zero_card_le_30 F (filter_subset _ Γ) Crt (by omega) hi noPole residues
        (s := 24) (by decide) (by decide) prime slope ha hs (fun γ hγ => (mem_filter.mp hγ).2)
      exact ⟨NormalPiece.ofCard F Crt (hcard.trans hok2)⟩
    · simp only [beq_iff_eq, h9, ↓reduceIte] at hok2
      exact piece_of_earlyEntryOk F Crt lo hi noPole residues prime slope jd2 hok2 (by omega) hs
        (fun sid _ hsid => by
          simp only [Bool.false_and, Bool.or_false] at hsid
          exact avoids_stageAllowed hi Crt (word M) amask pw pd hH hw4 hd4 hsid)
  · split_ifs at hok3 with hnp
    · simp only [Bool.and_eq_true] at hok3
      obtain ⟨⟨⟨⟨h3a, h3b⟩, h3c⟩, h3d⟩, h3e⟩ := hok3
      have hp0 : pw = false := by cases pw <;> simp at hnp ⊢
      have hd0 : pd = false := by cases pd <;> simp at hnp ⊢
      subst hp0; subst hd0
      by_cases h5 : seedDegree G ≤ 5
      · exact piece_of_earlyEntryOk F Crt lo hi noPole residues prime slope jd2 h3a (by omega) h5
          (fun sid _ => hav_gen true 3 1 ha sd1 (by decide) sid)
      · by_cases h8 : seedDegree G ≤ 8
        · exact piece_of_earlyEntryOk F Crt lo hi noPole residues prime slope jd2 h3b (by omega) h8
            (fun sid _ => hav_gen true 3 6 ha (by omega) (by decide) sid)
        · by_cases h11 : seedDegree G ≤ 11
          · exact piece_of_earlyEntryOk F Crt lo hi noPole residues prime slope jd2 h3c (by omega) h11
              (fun sid _ => hav_gen true 3 9 ha (by omega) (by decide) sid)
          · by_cases h14 : seedDegree G ≤ 14
            · exact piece_of_earlyEntryOk F Crt lo hi noPole residues prime slope jd2 h3d (by omega) h14
                (fun sid _ => hav_gen true 3 12 ha (by omega) (by decide) sid)
            · exact piece_of_earlyEntryOk F Crt lo hi noPole residues prime slope jd2 h3e (by omega) hs
                (fun sid _ => hav_gen true 3 15 ha (by omega) (by decide) sid)
    · exact piece_of_earlyEntryOk F Crt lo hi noPole residues prime slope jd2 hok3 (by omega) hs
        (fun sid _ => hav_gen false 3 1 ha sd1 (by decide) sid)
  · exact piece_of_earlyEntryOk F Crt lo hi noPole residues prime slope jd2 hok4 (by omega) hs
      (fun sid _ => hav_gen (!pw && !pd) 4 1 ha sd1 (by decide) sid)
  · exact piece_of_earlyEntryOk F Crt lo hi noPole residues prime slope jd2 hok5 (by omega) hs
      (fun sid _ => hav_gen (!pw && !pd) 5 1 ha sd1 (by decide) sid)
  · exact piece_of_earlyEntryOk F Crt lo hi noPole residues prime slope jd2 hok6 (by omega) hs
      (fun sid _ => hav_gen (!pw && !pd) 6 1 ha sd1 (by decide) sid)

theorem piece_of_heavy {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2316 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2350)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7)
    (hHvy : IsHeavy G)
    (amask : ℕ) (ham1 : 1 ≤ amask) (ham30 : amask ≤ 30)
    (pw pd : Bool) (hpair : pw = true ∨ pd = true)
    (hsmax : seedDegree G ≤ smaxMask (31 - amask) (jetDegree G))
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q)
    (hw4 : pw = true → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179711 M.overhead.toNat 401 - 1), ¬ G ∣ Q)
    (hd4 : pd = true → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179711 M.overhead.toNat 555 - 1), ¬ G ∣ Q) :
    let r := heavyLookup amask pw pd (jetDegree G)
    Nonempty (NormalPiece F Crt (zeroSet F G) r.fee r.eStop r.vStop) := by
  have ham_mem : amask ∈ (List.range 30).map (· + 1) := by
    rw [List.mem_map]; exact ⟨amask - 1, List.mem_range.mpr (by omega), by omega⟩
  have hp_mem : (pw, pd) ∈ [(false, true), (true, false), (true, true)] := by
    cases pw <;> cases pd <;> simp at hpair ⊢
  have ha_mem : jetDegree G ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) := by
    have : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨ jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases this with h | h | h | h | h | h <;> simp [h]
  have h1 := List.all_eq_true.mp heavyLookup_all_ok amask ham_mem
  have h2 := List.all_eq_true.mp h1 (pw, pd) hp_mem
  have hok := List.all_eq_true.mp h2 (jetDegree G) ha_mem
  have hmin : heavyMinOf (jetDegree G) ≤ seedDegree G := heavyMinOf_le_seedDegree jd2 jd7 hHvy
  have hnotlt : ¬ smaxMask (31 - amask) (jetDegree G) < heavyMinOf (jetDegree G) := by omega
  unfold heavyOneOk at hok
  simp only [hnotlt, ↓reduceIte] at hok
  dsimp only
  cases hk : (heavyLookup amask pw pd (jetDegree G)).kind with
  | early =>
    rw [hk] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨he0, hv0⟩, heok⟩ := hok
    rw [he0, hv0]
    exact piece_of_earlyEntryOk F Crt lo hi noPole residues prime slope jd2 heok le_rfl hsmax
      (fun sid _ hsid => by
        simp only [Bool.false_and, Bool.or_false] at hsid
        exact avoids_stageAllowed hi Crt (word M) amask pw pd hH hw4 hd4 hsid)
  | norm =>
    rw [hk] at hok
    exact piece_of_normEntryOk F Crt lo hi noPole residues prime slope hok le_rfl hsmax
      (fun sid _ hsid => by
        simp only [Bool.false_and, Bool.or_false] at hsid
        exact avoids_stageAllowed hi Crt (word M) amask pw pd hH hw4 hd4 hsid)
  | o2 => rw [hk] at hok; cases hok
  | lw => rw [hk] at hok; cases hok

theorem piece_of_heavyNoPair {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2316 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2350)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G) (sd56 : seedDegree G ≤ 56)
    (wtConst : jetDegree G * 128721 - 1 ≤
      RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hHvy : IsHeavy G)
    (amask : ℕ) (ham1 : 1 ≤ amask) (ham30 : amask ≤ 30)
    (hsmax : seedDegree G ≤ smaxMask (31 - amask) (jetDegree G))
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q) :
    ∃ iv ∈ heavyNoPairIvls amask,
      Nonempty (NormalPiece F Crt (zeroSet F G) iv.fee iv.eStop iv.vStop) := by
  have ham_mem : amask ∈ (List.range 30).map (· + 1) := by
    rw [List.mem_map]; exact ⟨amask - 1, List.mem_range.mpr (by omega), by omega⟩
  have hcov := List.all_eq_true.mp heavyNoPair_all_ok amask ham_mem
  unfold heavyNoPairCovers at hcov
  simp only [Bool.and_eq_true] at hcov
  obtain ⟨hallIvl, hcovA⟩ := hcov
  have ha_mem : jetDegree G ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) := by
    have : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨ jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
    rcases this with h | h | h | h | h | h <;> simp [h]
  have hcovS := List.all_eq_true.mp (List.all_eq_true.mp hcovA (jetDegree G) ha_mem)
    (seedDegree G) (List.mem_range.mpr (by omega))
  have hmin : heavyMinOf (jetDegree G) ≤ seedDegree G := heavyMinOf_le_seedDegree jd2 jd7 hHvy
  have hnotlt : ¬ seedDegree G < heavyMinOf (jetDegree G) := by omega
  simp only [hnotlt, ↓reduceIte] at hcovS
  -- Helper to convert any non-lw matching HeavyIvl into a NormalPiece
  have hNonLw : ∀ iv ∈ heavyNoPairIvls amask, iv.a = jetDegree G → iv.kind ≠ .lw →
      iv.slo ≤ seedDegree G → seedDegree G ≤ iv.shi →
      (jetDegree G = 2 → 31 ≤ iv.slo →
        299051 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw) →
      Nonempty (NormalPiece F Crt (zeroSet F G) iv.fee iv.eStop iv.vStop) := by
    intro iv hiv ha_eq hnlw hslo hshi hW31
    have hivOk := List.all_eq_true.mp hallIvl iv hiv
    unfold heavyIvlOk at hivOk
    cases hk : iv.kind with
    | lw => exact (hnlw hk).elim
    | o2 =>
      rw [hk] at hivOk
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hivOk
      obtain ⟨⟨⟨⟨⟨ha2, h30⟩, _⟩, he0⟩, hv0⟩, hcap⟩ := hivOk
      rw [he0, hv0]
      have hcard := seed_zero_card_le_30 F (filter_subset _ Γ) Crt (by omega) hi noPole residues
        (s := iv.shi) (by omega) h30 prime slope (by omega) hshi (fun γ hγ => (mem_filter.mp hγ).2)
      exact ⟨NormalPiece.ofCard F Crt (hcard.trans hcap)⟩
    | early =>
      rw [hk] at hivOk
      simp only [Bool.and_eq_true, beq_iff_eq] at hivOk
      obtain ⟨⟨he0, hv0⟩, heok⟩ := hivOk
      rw [he0, hv0]
      exact piece_of_earlyEntryOk F Crt lo hi noPole residues prime slope jd2 heok (by omega) hshi
        (fun sid _ hsid => by
          rcases Bool.or_eq_true_iff.mp hsid with hst | hso
          · exact avoids_stageAllowed hi Crt (word M) amask false false hH (by simp) (by simp) hst
          · exact avoids_soloAllowed lo hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
              amask iv.a iv.slo ha_eq.symm hslo hH (fun h2 => hW31 (by omega))
              (Bool.and_eq_true_iff.mp hso).2)
    | norm =>
      rw [hk] at hivOk
      exact piece_of_normEntryOk F Crt lo hi noPole residues prime slope hivOk (by omega) hshi
        (fun sid _ hsid => by
          rcases Bool.or_eq_true_iff.mp hsid with hst | hso
          · exact avoids_stageAllowed hi Crt (word M) amask false false hH (by simp) (by simp) hst
          · exact avoids_soloAllowed lo hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
              amask iv.a iv.slo ha_eq.symm hslo hH (fun h2 => hW31 (by omega))
              (Bool.and_eq_true_iff.mp hso).2)
  by_cases ha2s31 : jetDegree G = 2 ∧ 31 ≤ seedDegree G
  · split_ifs at hcovS with hif
    · simp only [Bool.and_eq_true] at hcovS
      by_cases hlow : RawPhysicalDegree.weight (131071 - M.overhead.toNat)
          (131071 - M.overhead.toNat - 1) phys.raw < _root_.Lower6960.Prefix6969Early.threshold ⟨55, by decide⟩
      · obtain ⟨iv, hiv, hmatch⟩ := List.any_eq_true.mp hcovS.1
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hmatch
        have hivOk := List.all_eq_true.mp hallIvl iv hiv
        unfold heavyIvlOk at hivOk
        rw [hmatch.1.1.2] at hivOk
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hivOk
        obtain ⟨⟨⟨⟨_, _⟩, he0⟩, hv0⟩, hcap⟩ := hivOk
        have hcard := LowWeight.low_count F (filter_subset _ Γ) lo hi noPole
          (fun γ hγ => residues γ (mem_filter.mp hγ).1) phys prime slope ha2s31.1 ⟨55, by decide⟩
          (by change seedDegree G ≤ 56; exact sd56) hlow (fun γ hγ => (mem_filter.mp hγ).2)
        have hlf : _root_.Lower6960.Prefix6969Early.lowFee = 21000000000000000 := rfl
        refine ⟨iv, hiv, ?_⟩
        rw [he0, hv0]
        exact ⟨NormalPiece.ofCard F Crt (hcard.trans (hlf.symm ▸ hcap))⟩
      · push Not at hlow
        have h299 : 299051 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat)
            (131071 - M.overhead.toNat - 1) phys.raw := by
          have ht : _root_.Lower6960.Prefix6969Early.threshold ⟨55, by decide⟩ = 299051 := by decide
          omega
        obtain ⟨iv, hiv, hmatch⟩ := List.any_eq_true.mp hcovS.2
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Nat.ble_eq] at hmatch
        exact ⟨iv, hiv, hNonLw iv hiv (by omega) hmatch.1.1.2 hmatch.1.2 hmatch.2 (fun _ _ => h299)⟩
    · exfalso; apply hif; simp [ha2s31.1, ha2s31.2]
  · split_ifs at hcovS with hif
    · exfalso; simp only [beq_iff_eq, decide_eq_true_eq] at hif; exact ha2s31 hif
    · obtain ⟨iv, hiv, hmatch⟩ := List.any_eq_true.mp hcovS
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Nat.ble_eq] at hmatch
      exact ⟨iv, hiv, hNonLw iv hiv hmatch.1.1.1 hmatch.1.1.2 hmatch.1.2 hmatch.2 (fun h2 h31 => by omega)⟩

end
end Koala6972.Band2316.PieceBridge
