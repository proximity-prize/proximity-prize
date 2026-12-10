import ProximityPrize.SubmissionLower.Band74M_RescueDataB
import ProximityPrize.SubmissionLower.Band74M_LowWeight
import ProximityPrize.SubmissionLower.Band74M_ClsSrc

namespace Band74M

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

/-!
# Semantic `NormalPiece` Builders (`Band74M_PieceBridge`)

Lightweight bridge (imports ONLY `Band74M_RescueDataB`, ZERO `WideProfiles`) connecting:
- `stageAllowedTight` → avoiding stage rows via `Helper5`, `PairBanks`, `HelperForbid`, `RescueSrc`
- `entryOk` → `NormalPiece` via `RescuePlans.early_card_of_entry`, `normal_piece_of_entry`,
  `Order2Small.seed_zero_card_le_60`
- `lightPerA` & `heavyIvls` (including `LowWeight.low_count` at `i = 34/40/47` and upgraded
  `WDeep`/`DDeep` tables!) → `ChoiceRec` + `NormalPiece` for BOTH `p1` and `p2`!
-/

namespace Koala6974.Band74M.PieceBridge
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open Koala6974.Band74M.Helper5 (helperBank helperCutoff helperReserve auxBank1 aux1Cutoff aux1Reserve)
open Koala6974.Band74M.HelperForbid2 (IsHeavy IsDeep)
open Koala6974.Band74M.NormalMerge (NormalPiece)
open Koala6974.Band74M.RescuePlans
  (StageId stageOfId avoids_helper_res0 avoids_helper_resR
   earlyAt normAt numEarly numNorm early_card_of_entry normal_piece_of_entry)
open Koala6974.Band74M.RescueTables
  (ChoiceRec smaxMask heavyMinOf isDeepOf stageAllowedTight entryOk choiceRecOk
   lightPerA lightKeyOk light_all_ok heavyIvls heavyKeyOk heavy_all_ok)
open Koala6974.Band74M.Order2Small (smallCap seed_zero_card_le_60)
open scoped Classical

/-- Convenience abbreviation for the zero locus of `G` inside `Γ`. -/
abbrev zeroSet {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ) (G : Jet) : Finset K :=
  Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)

/-! ### 1. Complete `stageAllowedTight` Avoidance Dispatcher -/

theorem avoids_stageAllowedTight {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128781 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (amask wMode dMode : ℕ) (hh1p allowS2 : Bool)
    (a slo : ℕ) (ha : jetDegree G = a) (hslo : slo ≤ seedDegree G)
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q)
    (hH1p : hh1p = true →
      ∃ Q ∈ evaluated Crt word auxBank1.shape (aux1Cutoff h), ¬ G ∣ Q)
    (hW4 : wMode = 1 →
      ∃ Q ∈ evaluated Crt word PairBanks.reqW4.bank.shape
        (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179691 h 836 - 1), ¬ G ∣ Q)
    (hD4 : dMode = 1 →
      ∃ Q ∈ evaluated Crt word PairBanks.reqD4.bank.shape
        (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179691 h 836 - 1), ¬ G ∣ Q)
    (hWD : wMode = 2 →
      ∃ Q ∈ evaluated Crt word PairBanks.bankWDeep.shape
        (Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179691 h PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : dMode = 2 →
      ∃ Q ∈ evaluated Crt word PairBanks.bankDDeep.shape
        (Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179691 h PairBanks.resDDeep - 1), ¬ G ∣ Q)
    (hS2_31 : allowS2 = true → a = 2 → slo = 31 →
      305026 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hS2_36 : allowS2 = true → a = 2 → slo = 36 →
      303743 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hS2_42 : allowS2 = true → a = 2 → slo = 42 →
      301991 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    {sid : StageId} (hal : stageAllowedTight amask wMode dMode hh1p a slo allowS2 sid = true) :
    ∃ Q ∈ evaluated Crt word (stageOfId sid).1.shape
      (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179691 h (stageOfId sid).2 - 1), ¬ G ∣ Q := by
  have hirr : Irreducible G := prime.irreducible
  have hsl : 0 < G.natDegree := by omega
  have hus : UsesSeed G := by
    by_contra hno
    have h0 : seedDegree G = 0 :=
      Nat.le_zero.mp ((K1_14_2_2_2_1.seedDegree_le G 0).2 fun j' i' => by
        by_contra hpos; exact hno ⟨j', i', by omega⟩)
    omega
  have hw2 : 257561 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    have := Nat.mul_le_mul_right 128781 jd2; omega
  have hw3 : 3 ≤ jetDegree G → 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h3; have := Nat.mul_le_mul_right 128781 h3; omega
  have hw4 : 4 ≤ jetDegree G → 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h4; have := Nat.mul_le_mul_right 128781 h4; omega
  have hw5 : 5 ≤ jetDegree G → 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h5; have := Nat.mul_le_mul_right 128781 h5; omega
  have hw6 : 6 ≤ jetDegree G → 772685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h6; have := Nat.mul_le_mul_right 128781 h6; omega
  have hw7 : 7 ≤ jetDegree G → 901466 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h7; have := Nat.mul_le_mul_right 128781 h7; omega
  have hS2_300 : allowS2 = true → a = 2 → (slo = 31 ∨ slo = 36 ∨ slo = 42) →
      300270 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro haS ha2 hopt
    rcases hopt with h31 | h36 | h42
    · have := hS2_31 haS ha2 h31; omega
    · have := hS2_36 haS ha2 h36; omega
    · have := hS2_42 haS ha2 h42; omega
  cases sid with
  | h0 k => exact avoids_helper_res0 hi Crt word k (hH k (by simpa [stageAllowedTight] using hal))
  | hR k => exact avoids_helper_resR Crt word k (hH k (by simpa [stageAllowedTight] using hal))
  | h1p  => exact hH1p (by simpa [stageAllowedTight] using hal)
  | w4   => exact hW4 (by simpa [stageAllowedTight] using hal)
  | d4   => exact hD4 (by simpa [stageAllowedTight] using hal)
  | wd   => exact hWD (by simpa [stageAllowedTight] using hal)
  | dd   => exact hDD (by simpa [stageAllowedTight] using hal)
  | k3   =>
    simp only [stageAllowedTight, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hal
    rcases hal with (((⟨ha2, hs⟩ | ⟨ha3, hs⟩) | ⟨ha4, hs⟩) | ⟨ha5, hs⟩) | ⟨ha6, hs⟩
    · exact HelperForbid.avoid_K3_a2 lo hi Crt word phys hirr hsl hus jd2 hw2 (by omega)
    · exact HelperForbid.avoid_K3_a3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega)
    · exact HelperForbid.avoid_K3_a4 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega)
    · exact HelperForbid.avoid_K3_a5 lo hi Crt word phys hirr hsl hus (by omega) (hw5 (by omega)) (by omega)
    · by_cases h7 : jetDegree G = 7
      · exact HelperForbid.avoid_K3_a7 lo hi Crt word phys hirr hsl hus (by omega) (hw7 (by omega)) sd1
      · exact HelperForbid.avoid_K3_a6 lo hi Crt word phys hirr hsl hus (by omega) (hw6 (by omega)) sd1
  | k3_49 =>
    simp only [stageAllowedTight, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hal
    exact HelperForbid.avoid_K3_a2_49 lo hi Crt word phys hirr hsl hus jd2 hw2 (by omega)
  | k3z  =>
    simp only [stageAllowedTight, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hal
    rcases hal with (((⟨ha2, hs⟩ | ⟨ha3, hs⟩) | ⟨ha4, hs⟩) | ⟨ha5, hs⟩) | ⟨ha6, hs⟩
    · exact RescuePlans.avoids_k3_res0 Crt word (HelperForbid.avoid_K3_a2 lo hi Crt word phys hirr hsl hus jd2 hw2 (by omega))
    · exact RescuePlans.avoids_k3_res0 Crt word (HelperForbid.avoid_K3_a3 lo hi Crt word phys hirr hsl hus (by omega) (hw3 (by omega)) (by omega))
    · exact RescuePlans.avoids_k3_res0 Crt word (HelperForbid.avoid_K3_a4 lo hi Crt word phys hirr hsl hus (by omega) (hw4 (by omega)) (by omega))
    · exact RescuePlans.avoids_k3_res0 Crt word (HelperForbid.avoid_K3_a5 lo hi Crt word phys hirr hsl hus (by omega) (hw5 (by omega)) (by omega))
    · by_cases h7 : jetDegree G = 7
      · exact RescuePlans.avoids_k3_res0 Crt word (HelperForbid.avoid_K3_a7 lo hi Crt word phys hirr hsl hus (by omega) (hw7 (by omega)) sd1)
      · exact RescuePlans.avoids_k3_res0 Crt word (HelperForbid.avoid_K3_a6 lo hi Crt word phys hirr hsl hus (by omega) (hw6 (by omega)) sd1)
  | cls idx =>
    clear hH hH1p hW4 hD4 hWD hDD wtConst
    have hal' : a = 3 ∧ 27 + idx.val / 4 ≤ slo := by
      have h0 : (a == 3 && Nat.ble (27 + idx.val / 4) slo) = true := hal
      simpa only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] using h0
    obtain ⟨ha3, hs⟩ := hal'
    rcases idx with ⟨n, hn⟩
    interval_cases n
    · exact RescueSrc.av_cls_0 lo hi Crt word phys hirr hsl hus (ha ▸ ha3 ▸ le_rfl) (hw3 (ha ▸ ha3 ▸ le_rfl)) (Nat.le_trans (by simpa using hs) hslo)
    · exact RescueSrc.av_cls_1 lo hi Crt word phys hirr hsl hus (ha ▸ ha3 ▸ le_rfl) (hw3 (ha ▸ ha3 ▸ le_rfl)) (Nat.le_trans (by simpa using hs) hslo)
    · exact RescueSrc.av_cls_2 lo hi Crt word phys hirr hsl hus (ha ▸ ha3 ▸ le_rfl) (hw3 (ha ▸ ha3 ▸ le_rfl)) (Nat.le_trans (by simpa using hs) hslo)
    · exact RescueSrc.av_cls_3 lo hi Crt word phys hirr hsl hus (ha ▸ ha3 ▸ le_rfl) (hw3 (ha ▸ ha3 ▸ le_rfl)) (Nat.le_trans (by simpa using hs) hslo)
    · exact RescueSrc.av_cls_4 lo hi Crt word phys hirr hsl hus (ha ▸ ha3 ▸ le_rfl) (hw3 (ha ▸ ha3 ▸ le_rfl)) (Nat.le_trans (by simpa using hs) hslo)
    · exact RescueSrc.av_cls_5 lo hi Crt word phys hirr hsl hus (ha ▸ ha3 ▸ le_rfl) (hw3 (ha ▸ ha3 ▸ le_rfl)) (Nat.le_trans (by simpa using hs) hslo)
    · exact RescueSrc.av_cls_6 lo hi Crt word phys hirr hsl hus (ha ▸ ha3 ▸ le_rfl) (hw3 (ha ▸ ha3 ▸ le_rfl)) (Nat.le_trans (by simpa using hs) hslo)
    · exact RescueSrc.av_cls_7 lo hi Crt word phys hirr hsl hus (ha ▸ ha3 ▸ le_rfl) (hw3 (ha ▸ ha3 ▸ le_rfl)) (Nat.le_trans (by simpa using hs) hslo)
  | solo idx =>
    clear hH hH1p hW4 hD4 hWD hDD wtConst
    rcases idx with ⟨n, hn⟩
    by_cases hlt_0_60 : n < 31
    ·
      by_cases hlt_0_30 : n < 16
      ·
        by_cases hlt_0_15 : n < 8
        ·
          by_cases hlt_0_7 : n < 4
          ·
            by_cases hlt_0_3 : n < 2
            ·
              by_cases hlt_0_1 : n < 1
              ·
                have hne : n = 0 := by omega
                subst hne
                have hal : (allowS2 = true ∧ a = 2) ∧ ((slo = 31 ∨ slo = 36) ∨ slo = 42) := by
                  have h0 : (allowS2 && (a == 2) && (slo == 31 || slo == 36 || slo == 42)) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_0 lo hi Crt word phys hirr hsl hus jd2 (hS2_300 hal.1.1 hal.1.2 (hal.2.elim (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr h)))) (Nat.le_trans (hal.2.elim (fun h => h.elim (fun h => h ▸ le_rfl) (fun h => h ▸ by decide)) (fun h => h ▸ by decide)) hslo)
              ·
                have hne : n = 1 := by omega
                subst hne
                have hal : (allowS2 = true ∧ a = 2) ∧ ((slo = 31 ∨ slo = 36) ∨ slo = 42) := by
                  have h0 : (allowS2 && (a == 2) && (slo == 31 || slo == 36 || slo == 42)) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_1 lo hi Crt word phys hirr hsl hus jd2 (hS2_300 hal.1.1 hal.1.2 (hal.2.elim (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr h)))) (Nat.le_trans (hal.2.elim (fun h => h.elim (fun h => h ▸ le_rfl) (fun h => h ▸ by decide)) (fun h => h ▸ by decide)) hslo)
            ·
              by_cases hlt_2_3 : n < 3
              ·
                have hne : n = 2 := by omega
                subst hne
                have hal : (allowS2 = true ∧ a = 2) ∧ ((slo = 31 ∨ slo = 36) ∨ slo = 42) := by
                  have h0 : (allowS2 && (a == 2) && (slo == 31 || slo == 36 || slo == 42)) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_2 lo hi Crt word phys hirr hsl hus jd2 (hS2_300 hal.1.1 hal.1.2 (hal.2.elim (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr h)))) (Nat.le_trans (hal.2.elim (fun h => h.elim (fun h => h ▸ le_rfl) (fun h => h ▸ by decide)) (fun h => h ▸ by decide)) hslo)
              ·
                have hne : n = 3 := by omega
                subst hne
                have hal : (allowS2 = true ∧ a = 2) ∧ ((slo = 31 ∨ slo = 36) ∨ slo = 42) := by
                  have h0 : (allowS2 && (a == 2) && (slo == 31 || slo == 36 || slo == 42)) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_3 lo hi Crt word phys hirr hsl hus jd2 (hS2_300 hal.1.1 hal.1.2 (hal.2.elim (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr h)))) (Nat.le_trans (hal.2.elim (fun h => h.elim (fun h => h ▸ le_rfl) (fun h => h ▸ by decide)) (fun h => h ▸ by decide)) hslo)
          ·
            by_cases hlt_4_7 : n < 6
            ·
              by_cases hlt_4_5 : n < 5
              ·
                have hne : n = 4 := by omega
                subst hne
                have hal : (allowS2 = true ∧ a = 2) ∧ ((slo = 31 ∨ slo = 36) ∨ slo = 42) := by
                  have h0 : (allowS2 && (a == 2) && (slo == 31 || slo == 36 || slo == 42)) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_4 lo hi Crt word phys hirr hsl hus jd2 (hS2_300 hal.1.1 hal.1.2 (hal.2.elim (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr h)))) (Nat.le_trans (hal.2.elim (fun h => h.elim (fun h => h ▸ le_rfl) (fun h => h ▸ by decide)) (fun h => h ▸ by decide)) hslo)
              ·
                have hne : n = 5 := by omega
                subst hne
                have hal : (allowS2 = true ∧ a = 2) ∧ slo = 31 := by
                  have h0 : (allowS2 && (a == 2) && (slo == 31)) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_5 lo hi Crt word phys hirr hsl hus jd2 (hS2_31 hal.1.1 hal.1.2 hal.2) (hal.2 ▸ hslo)
            ·
              by_cases hlt_6_7 : n < 7
              ·
                have hne : n = 6 := by omega
                subst hne
                have hal : (allowS2 = true ∧ a = 2) ∧ slo = 36 := by
                  have h0 : (allowS2 && (a == 2) && (slo == 36)) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_6 lo hi Crt word phys hirr hsl hus jd2 (hS2_36 hal.1.1 hal.1.2 hal.2) (hal.2 ▸ hslo)
              ·
                have hne : n = 7 := by omega
                subst hne
                have hal : (allowS2 = true ∧ a = 2) ∧ slo = 42 := by
                  have h0 : (allowS2 && (a == 2) && (slo == 42)) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_7 lo hi Crt word phys hirr hsl hus jd2 (hS2_42 hal.1.1 hal.1.2 hal.2) (hal.2 ▸ hslo)
        ·
          by_cases hlt_8_15 : n < 12
          ·
            by_cases hlt_8_11 : n < 10
            ·
              by_cases hlt_8_9 : n < 9
              ·
                have hne : n = 8 := by omega
                subst hne
                cases hal
              ·
                have hne : n = 9 := by omega
                subst hne
                have hal : a = 3 ∧ 24 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 24 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_9 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_10_11 : n < 11
              ·
                have hne : n = 10 := by omega
                subst hne
                have hal : a = 3 ∧ 24 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 24 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_10 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 11 := by omega
                subst hne
                have hal : a = 3 ∧ 24 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 24 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_11 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
          ·
            by_cases hlt_12_15 : n < 14
            ·
              by_cases hlt_12_13 : n < 13
              ·
                have hne : n = 12 := by omega
                subst hne
                have hal : a = 3 ∧ 24 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 24 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_12 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 13 := by omega
                subst hne
                have hal : a = 3 ∧ 24 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 24 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_13 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_14_15 : n < 15
              ·
                have hne : n = 14 := by omega
                subst hne
                have hal : a = 3 ∧ 24 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 24 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_14 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 15 := by omega
                subst hne
                have hal : a = 3 ∧ 26 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 26 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_15 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
      ·
        by_cases hlt_16_30 : n < 24
        ·
          by_cases hlt_16_23 : n < 20
          ·
            by_cases hlt_16_19 : n < 18
            ·
              by_cases hlt_16_17 : n < 17
              ·
                have hne : n = 16 := by omega
                subst hne
                have hal : a = 3 ∧ 26 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 26 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_16 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 17 := by omega
                subst hne
                have hal : a = 3 ∧ 26 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 26 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_17 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_18_19 : n < 19
              ·
                have hne : n = 18 := by omega
                subst hne
                have hal : a = 3 ∧ 26 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 26 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_18 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 19 := by omega
                subst hne
                have hal : a = 3 ∧ 26 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 26 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_19 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
          ·
            by_cases hlt_20_23 : n < 22
            ·
              by_cases hlt_20_21 : n < 21
              ·
                have hne : n = 20 := by omega
                subst hne
                have hal : a = 3 ∧ 26 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 26 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_20 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 21 := by omega
                subst hne
                have hal : a = 3 ∧ 29 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 29 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_21 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_22_23 : n < 23
              ·
                have hne : n = 22 := by omega
                subst hne
                have hal : a = 3 ∧ 35 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 35 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_22 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 23 := by omega
                subst hne
                have hal : a = 3 ∧ 40 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 40 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_23 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
        ·
          by_cases hlt_24_30 : n < 28
          ·
            by_cases hlt_24_27 : n < 26
            ·
              by_cases hlt_24_25 : n < 25
              ·
                have hne : n = 24 := by omega
                subst hne
                have hal : a = 4 ∧ 16 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 16 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_24 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 25 := by omega
                subst hne
                have hal : a = 4 ∧ 16 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 16 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_25 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_26_27 : n < 27
              ·
                have hne : n = 26 := by omega
                subst hne
                have hal : a = 4 ∧ 16 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 16 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_26 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 27 := by omega
                subst hne
                have hal : a = 4 ∧ 16 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 16 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_27 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
          ·
            by_cases hlt_28_30 : n < 30
            ·
              by_cases hlt_28_29 : n < 29
              ·
                have hne : n = 28 := by omega
                subst hne
                have hal : a = 4 ∧ 16 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 16 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_28 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 29 := by omega
                subst hne
                have hal : a = 4 ∧ 16 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 16 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_29 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              have hne : n = 30 := by omega
              subst hne
              have hal : a = 4 ∧ 20 ≤ slo := by
                have h0 : (a == 4 && Nat.ble 20 slo) = true := hal
                simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
              exact RescueSrc.av_solo_30 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
    ·
      by_cases hlt_31_60 : n < 46
      ·
        by_cases hlt_31_45 : n < 39
        ·
          by_cases hlt_31_38 : n < 35
          ·
            by_cases hlt_31_34 : n < 33
            ·
              by_cases hlt_31_32 : n < 32
              ·
                have hne : n = 31 := by omega
                subst hne
                have hal : a = 4 ∧ 26 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 26 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_31 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 32 := by omega
                subst hne
                have hal : a = 4 ∧ 34 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 34 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_32 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_33_34 : n < 34
              ·
                have hne : n = 33 := by omega
                subst hne
                have hal : a = 4 ∧ 37 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 37 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_33 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 34 := by omega
                subst hne
                have hal : a = 4 ∧ 38 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 38 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_34 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
          ·
            by_cases hlt_35_38 : n < 37
            ·
              by_cases hlt_35_36 : n < 36
              ·
                have hne : n = 35 := by omega
                subst hne
                have hal : a = 4 ∧ 39 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 39 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_35 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 36 := by omega
                subst hne
                have hal : a = 4 ∧ 44 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 44 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_36 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_37_38 : n < 38
              ·
                have hne : n = 37 := by omega
                subst hne
                have hal : a = 5 ∧ 13 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 13 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_37 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 38 := by omega
                subst hne
                have hal : a = 5 ∧ 13 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 13 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_38 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
        ·
          by_cases hlt_39_45 : n < 43
          ·
            by_cases hlt_39_42 : n < 41
            ·
              by_cases hlt_39_40 : n < 40
              ·
                have hne : n = 39 := by omega
                subst hne
                have hal : a = 5 ∧ 13 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 13 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_39 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 40 := by omega
                subst hne
                have hal : a = 5 ∧ 13 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 13 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_40 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_41_42 : n < 42
              ·
                have hne : n = 41 := by omega
                subst hne
                have hal : a = 5 ∧ 13 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 13 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_41 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 42 := by omega
                subst hne
                have hal : a = 5 ∧ 13 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 13 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_42 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
          ·
            by_cases hlt_43_45 : n < 45
            ·
              by_cases hlt_43_44 : n < 44
              ·
                have hne : n = 43 := by omega
                subst hne
                have hal : a = 5 ∧ 9 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 9 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_43 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 44 := by omega
                subst hne
                have hal : a = 6 ∧ 9 ≤ slo := by
                  have h0 : (a == 6 && Nat.ble 9 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_44 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw6 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              have hne : n = 45 := by omega
              subst hne
              have hal : a = 6 ∧ 9 ≤ slo := by
                have h0 : (a == 6 && Nat.ble 9 slo) = true := hal
                simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
              exact RescueSrc.av_solo_45 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw6 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
      ·
        by_cases hlt_46_60 : n < 54
        ·
          by_cases hlt_46_53 : n < 50
          ·
            by_cases hlt_46_49 : n < 48
            ·
              by_cases hlt_46_47 : n < 47
              ·
                have hne : n = 46 := by omega
                subst hne
                have hal : a = 6 ∧ 9 ≤ slo := by
                  have h0 : (a == 6 && Nat.ble 9 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_46 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw6 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 47 := by omega
                subst hne
                have hal : a = 6 ∧ 9 ≤ slo := by
                  have h0 : (a == 6 && Nat.ble 9 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_47 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw6 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_48_49 : n < 49
              ·
                have hne : n = 48 := by omega
                subst hne
                have hal : a = 6 ∧ 9 ≤ slo := by
                  have h0 : (a == 6 && Nat.ble 9 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_48 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw6 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 49 := by omega
                subst hne
                have hal : a = 6 ∧ 9 ≤ slo := by
                  have h0 : (a == 6 && Nat.ble 9 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_49 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw6 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
          ·
            by_cases hlt_50_53 : n < 52
            ·
              by_cases hlt_50_51 : n < 51
              ·
                have hne : n = 50 := by omega
                subst hne
                have hal : a = 6 ∧ 7 ≤ slo := by
                  have h0 : (a == 6 && Nat.ble 7 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_50 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw6 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 51 := by omega
                subst hne
                have hal : a = 7 ∧ 6 ≤ slo := by
                  have h0 : (a == 7 && Nat.ble 6 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_51 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw7 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_52_53 : n < 53
              ·
                have hne : n = 52 := by omega
                subst hne
                have hal : a = 3 ∧ 43 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 43 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_52 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 53 := by omega
                subst hne
                have hal : a = 3 ∧ 45 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 45 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_53 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
        ·
          by_cases hlt_54_60 : n < 58
          ·
            by_cases hlt_54_57 : n < 56
            ·
              by_cases hlt_54_55 : n < 55
              ·
                have hne : n = 54 := by omega
                subst hne
                have hal : a = 5 ∧ 25 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 25 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_54 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 55 := by omega
                subst hne
                have hal : a = 5 ∧ 35 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 35 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_55 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_56_57 : n < 57
              ·
                have hne : n = 56 := by omega
                subst hne
                have hal : a = 3 ∧ 33 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 33 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_56 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 57 := by omega
                subst hne
                have hal : a = 4 ∧ 20 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 20 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_57 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
          ·
            by_cases hlt_58_60 : n < 60
            ·
              by_cases hlt_58_59 : n < 59
              ·
                have hne : n = 58 := by omega
                subst hne
                have hal : a = 4 ∧ 26 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 26 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_58 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 59 := by omega
                subst hne
                have hal : a = 4 ∧ 31 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 31 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_59 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              have hne : n = 60 := by omega
              subst hne
              have hal : a = 3 ∧ 31 ≤ slo := by
                have h0 : (a == 3 && Nat.ble 31 slo) = true := hal
                simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
              exact RescueSrc.av_solo_60 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)

/-! ### 2. `piece_of_entryOk` (Early / Normal / Order2Small) -/

theorem piece_of_entryOk {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2277 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2290)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1) (jd2 : 2 ≤ jetDegree G)
    {amask wMode dMode : ℕ} {hh1p allowS2 : Bool}
    {a slo shi k idx f e v : ℕ}
    (hok : entryOk amask wMode dMode hh1p allowS2 a slo shi k idx f e v = true)
    (ha : jetDegree G = a) (hshi : seedDegree G ≤ shi)
    (hallow : ∀ sid : StageId,
      stageAllowedTight amask wMode dMode hh1p a slo allowS2 sid = true →
      ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
        (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179691 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q) :
    Nonempty (NormalPiece F Crt (zeroSet F G) f e v) := by
  unfold entryOk at hok
  split_ifs at hok with hk0 hk1 hk2
  · simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, List.all_eq_true] at hok
    obtain ⟨hidx, ⟨⟨⟨⟨⟨hae, hse⟩, hfe⟩, he0⟩, hv0⟩, hids⟩⟩ := hok
    have hcard := early_card_of_entry F Crt idx (by omega) lo hi noPole residues prime slope jd2
      (by omega) (by omega) (fun sid hmem => hallow sid (hids sid hmem))
    rw [he0, hv0]
    exact ⟨NormalPiece.ofCard F Crt (hcard.trans hfe)⟩
  · simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, List.all_eq_true] at hok
    obtain ⟨hidx, ⟨⟨⟨⟨⟨hae, hse⟩, hfe⟩, hee⟩, hve⟩, hids⟩⟩ := hok
    obtain ⟨P⟩ := normal_piece_of_entry F Crt idx (by omega) lo hi noPole residues prime slope
      (by omega) (by omega) (fun sid hmem => hallow sid (hids sid hmem))
    exact ⟨P.mono Subset.rfl hfe hee hve⟩
  · simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨ha2, ha7⟩, hs1⟩, hs30⟩, hsi⟩, hcap⟩, he0⟩, hv0⟩ := hok
    have hcard := seed_zero_card_le_60 F (filter_subset _ Γ) Crt lo hi noPole residues
      ha2 ha7 hs1 hs30 prime slope ha (by omega) (fun γ hγ => (mem_filter.mp hγ).2)
    rw [he0, hv0]
    exact ⟨NormalPiece.ofCard F Crt (hcard.trans hcap)⟩

/-! ### 3. `ChoiceRec` Semantic Bridges (`light`, `heavy`, and upgraded `heavy`) -/

theorem heavyMinOf_le_of_isHeavy {G : Jet} (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7)
    (sd1 : 1 ≤ seedDegree G) (hHvy : IsHeavy G) : heavyMinOf (jetDegree G) ≤ seedDegree G := by
  rcases hHvy with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ha
  · rw [ha]; exact hs
  · rw [ha]; exact hs
  · rw [ha]; exact hs
  · rw [ha]; exact hs
  · rw [ha]; exact hs
  · have : jetDegree G = 7 := by omega
    rw [this]; unfold heavyMinOf; omega

theorem isDeepOf_eq_true_iff {G : Jet} (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) :
    isDeepOf (jetDegree G) (seedDegree G) = true ↔ IsDeep G := by
  unfold isDeepOf IsDeep
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
  tauto

theorem seed_lt_heavyMin_of_not_isHeavy {G : Jet} (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7)
    (hnh : ¬ IsHeavy G) : jetDegree G ≤ 6 ∧ seedDegree G ≤ heavyMinOf (jetDegree G) - 1 := by
  have h7 : jetDegree G ≠ 7 := by
    intro h; apply hnh; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  refine ⟨by omega, ?_⟩
  generalize ha : jetDegree G = a at jd2 jd7 h7 hnh
  interval_cases a
  · change seedDegree G ≤ 14; by_contra h; apply hnh; exact Or.inl ⟨ha, by omega⟩
  · change seedDegree G ≤ 10; by_contra h; apply hnh; exact Or.inr (Or.inl ⟨ha, by omega⟩)
  · change seedDegree G ≤ 9; by_contra h; apply hnh; exact Or.inr (Or.inr (Or.inl ⟨ha, by omega⟩))
  · change seedDegree G ≤ 7; by_contra h; apply hnh; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by omega⟩)))
  · change seedDegree G ≤ 6; by_contra h; apply hnh; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by omega⟩))))
  · exact (h7 rfl).elim

theorem heavy_upgraded_noLW :
    ((List.range 30).map (· + 1)).all (fun am =>
      [0, 1, 2].all (fun wm =>
        [0, 1, 2].all (fun dm =>
          if wm == 0 && dm == 0 then true
          else [false, true].all (fun hh1p =>
            [false, true].all (fun idp =>
              (heavyIvls am wm dm hh1p idp).all (fun iv => !iv.isLW)))))) = true := by
  decide +kernel

theorem piece_of_light_mem {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2277 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2290)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128781 - 1 ≤
      RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    {amask wm dm : ℕ} (ham1 : 1 ≤ amask) (ham30 : amask ≤ 30) (hwm : wm ≤ 2) (hdm : dm ≤ 2)
    {iv : ChoiceRec} (hiv : iv ∈ lightPerA amask wm dm)
    (ha : iv.a = jetDegree G) (hslo : iv.slo ≤ seedDegree G) (hshi : seedDegree G ≤ iv.shi)
    (hnlw : iv.isLW = false)
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q)
    (hW4 : wm = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179691 M.overhead.toNat 836 - 1), ¬ G ∣ Q)
    (hD4 : dm = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179691 M.overhead.toNat 836 - 1), ¬ G ∣ Q)
    (hWD : wm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankWDeep.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179691 M.overhead.toNat PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : dm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankDDeep.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179691 M.overhead.toNat PairBanks.resDDeep - 1), ¬ G ∣ Q)
    (c : Bool) (hc : c = true → iv.has2 = true) :
    Nonempty (NormalPiece F Crt (zeroSet F G) (iv.pick c).f (iv.pick c).e (iv.pick c).v) := by
  have hne : (lightPerA amask wm dm).isEmpty = false := by
    cases h : lightPerA amask wm dm with
    | nil => rw [h] at hiv; cases hiv
    | cons _ _ => rfl
  have ham_mem : amask ∈ (List.range 30).map (· + 1) :=
    List.mem_map.mpr ⟨amask - 1, List.mem_range.mpr (by omega), by omega⟩
  have hwm_mem : wm ∈ ([0, 1, 2] : List ℕ) := by simp; omega
  have hdm_mem : dm ∈ ([0, 1, 2] : List ℕ) := by simp; omega
  have hkey := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp light_all_ok amask ham_mem) wm hwm_mem) dm hdm_mem
  simp only [hne, Bool.false_eq_true, ↓reduceIte, lightKeyOk, Bool.and_eq_true, List.all_eq_true] at hkey
  have hok := hkey.1 iv hiv
  unfold choiceRecOk at hok
  simp only [hnlw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
  have hav := fun (sid : StageId) hsid => avoids_stageAllowedTight lo hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
    amask wm dm false false iv.a iv.slo ha.symm hslo hH (by simp) hW4 hD4 hWD hDD (by simp) (by simp) (by simp) (sid := sid) hsid
  cases c
  · exact piece_of_entryOk F Crt lo hi noPole residues prime slope jd2 hok.1 ha.symm hshi hav
  · have h2 := hc rfl
    rcases hok.2 with hcontra | hok2
    · rw [h2] at hcontra; cases hcontra
    · exact piece_of_entryOk F Crt lo hi noPole residues prime slope jd2 hok2 ha.symm hshi hav

theorem choiceRec_of_light {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2277 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2290)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128781 - 1 ≤
      RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hnh : ¬ IsHeavy G)
    {amask wm dm : ℕ} (ham1 : 1 ≤ amask) (ham30 : amask ≤ 30) (hwm : wm ≤ 2) (hdm : dm ≤ 2)
    (hne : (lightPerA amask wm dm).isEmpty = false)
    (hsmax : seedDegree G ≤ smaxMask (31 - amask) (jetDegree G))
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q)
    (hW4 : wm = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179691 M.overhead.toNat 836 - 1), ¬ G ∣ Q)
    (hD4 : dm = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179691 M.overhead.toNat 836 - 1), ¬ G ∣ Q)
    (hWD : wm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankWDeep.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179691 M.overhead.toNat PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : dm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankDDeep.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179691 M.overhead.toNat PairBanks.resDDeep - 1), ¬ G ∣ Q) :
    ∃ iv ∈ lightPerA amask wm dm,
      iv.a = jetDegree G ∧ iv.slo ≤ seedDegree G ∧ seedDegree G ≤ iv.shi ∧ iv.isLW = false ∧
      (∀ c : Bool, (c = true → iv.has2 = true) →
        Nonempty (NormalPiece F Crt (zeroSet F G) (iv.pick c).f (iv.pick c).e (iv.pick c).v)) := by
  have ⟨ha6, hs_lt⟩ := seed_lt_heavyMin_of_not_isHeavy jd2 jd7 hnh
  have ham_mem : amask ∈ (List.range 30).map (· + 1) :=
    List.mem_map.mpr ⟨amask - 1, List.mem_range.mpr (by omega), by omega⟩
  have hwm_mem : wm ∈ ([0, 1, 2] : List ℕ) := by simp; omega
  have hdm_mem : dm ∈ ([0, 1, 2] : List ℕ) := by simp; omega
  have ha_mem : jetDegree G ∈ ([2, 3, 4, 5, 6] : List ℕ) := by simp; omega
  have hkey := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp light_all_ok amask ham_mem) wm hwm_mem) dm hdm_mem
  simp only [hne, Bool.false_eq_true, ↓reduceIte, lightKeyOk, Bool.and_eq_true, List.all_eq_true] at hkey
  have hcov := hkey.2 (jetDegree G) ha_mem
  have h1le : 1 ≤ min (smaxMask (31 - amask) (jetDegree G)) (heavyMinOf (jetDegree G) - 1) := by omega
  simp only [Nat.ble_eq.mpr h1le, ↓reduceIte] at hcov
  obtain ⟨iv, hiv, hmatch⟩ := List.any_eq_true.mp hcov
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Bool.not_eq_true'] at hmatch
  obtain ⟨⟨⟨haeq, hslo1⟩, hshi_ge⟩, hnlw⟩ := hmatch
  have hslo : iv.slo ≤ seedDegree G := by omega
  have hshi : seedDegree G ≤ iv.shi := by omega
  exact ⟨iv, hiv, haeq, hslo, hshi, hnlw, fun c hc =>
    piece_of_light_mem F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst
      ham1 ham30 hwm hdm hiv haeq hslo hshi hnlw hH hW4 hD4 hWD hDD c hc⟩

theorem piece_of_heavy_upgraded {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2277 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2290)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128781 - 1 ≤
      RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    {amask wm dm : ℕ} {hh1p idp : Bool}
    (ham1 : 1 ≤ amask) (ham30 : amask ≤ 30) (hwm : wm ≤ 2) (hdm : dm ≤ 2)
    (hup : wm ≠ 0 ∨ dm ≠ 0)
    {iv : ChoiceRec} (hiv : iv ∈ heavyIvls amask wm dm hh1p idp)
    (ha : iv.a = jetDegree G) (hslo : iv.slo ≤ seedDegree G) (hshi : seedDegree G ≤ iv.shi)
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q)
    (hH1p : hh1p = true → ∃ Q ∈ evaluated Crt (word M) auxBank1.shape (aux1Cutoff M.overhead.toNat), ¬ G ∣ Q)
    (hW4 : wm = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179691 M.overhead.toNat 836 - 1), ¬ G ∣ Q)
    (hD4 : dm = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179691 M.overhead.toNat 836 - 1), ¬ G ∣ Q)
    (hWD : wm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankWDeep.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179691 M.overhead.toNat PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : dm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankDDeep.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179691 M.overhead.toNat PairBanks.resDDeep - 1), ¬ G ∣ Q)
    (c : Bool) (hc : c = true → iv.has2 = true) :
    Nonempty (NormalPiece F Crt (zeroSet F G) (iv.pick c).f (iv.pick c).e (iv.pick c).v) := by
  have hne : (heavyIvls amask wm dm hh1p idp).isEmpty = false := by
    cases h : heavyIvls amask wm dm hh1p idp with
    | nil => rw [h] at hiv; cases hiv
    | cons _ _ => rfl
  have hkey := heavy_all_ok amask wm dm hh1p idp ham1 ham30 hwm hdm hne
  simp only [heavyKeyOk, Bool.and_eq_true, List.all_eq_true] at hkey
  have hnoLW : ∀ x ∈ heavyIvls amask wm dm hh1p idp, x.isLW = false := by
    have ham_mem : amask ∈ (List.range 30).map (· + 1) :=
      List.mem_map.mpr ⟨amask - 1, List.mem_range.mpr (by omega), by omega⟩
    have hwm_mem : wm ∈ ([0, 1, 2] : List ℕ) := by simp; omega
    have hdm_mem : dm ∈ ([0, 1, 2] : List ℕ) := by simp; omega
    have hh1_mem : hh1p ∈ ([false, true] : List Bool) := by cases hh1p <;> simp
    have hid_mem : idp ∈ ([false, true] : List Bool) := by cases idp <;> simp
    have r := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp heavy_upgraded_noLW amask ham_mem) wm hwm_mem) dm hdm_mem
    have hnot00 : (wm == 0 && dm == 0) = false := by
      cases hwm0 : (wm == 0) <;> cases hdm0 : (dm == 0) <;> simp_all
    simp only [hnot00, Bool.false_eq_true, ↓reduceIte] at r
    have r2 := List.all_eq_true.mp (List.all_eq_true.mp r hh1p hh1_mem) idp hid_mem
    intro x hx; simpa using List.all_eq_true.mp r2 x hx
  have hok := hkey.1 iv hiv
  have hhasLW_f : (heavyIvls amask wm dm hh1p idp).any
      (fun lw => lw.isLW && lw.a == iv.a && lw.slo == iv.slo && lw.shi == iv.shi) = false := by
    rw [List.any_eq_false]; intro lw hlw
    simp [hnoLW lw hlw]
  have hnlw := hnoLW iv hiv
  rw [hhasLW_f] at hok
  unfold choiceRecOk at hok
  simp only [hnlw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
  have hav := fun (sid : StageId) hsid => avoids_stageAllowedTight lo hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
    amask wm dm hh1p false iv.a iv.slo ha.symm hslo hH hH1p hW4 hD4 hWD hDD (by simp) (by simp) (by simp) (sid := sid) hsid
  cases c
  · exact piece_of_entryOk F Crt lo hi noPole residues prime slope jd2 hok.1 ha.symm hshi hav
  · have h2 := hc rfl
    rcases hok.2 with hcontra | hok2
    · rw [h2] at hcontra; cases hcontra
    · exact piece_of_entryOk F Crt lo hi noPole residues prime slope jd2 hok2 ha.symm hshi hav

theorem choiceRec_of_heavy {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2277 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2290)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128781 - 1 ≤
      RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hHvy : IsHeavy G)
    {amask wm dm : ℕ} {hh1p : Bool}
    (ham1 : 1 ≤ amask) (ham30 : amask ≤ 30) (hwm : wm ≤ 2) (hdm : dm ≤ 2)
    (hne : (heavyIvls amask wm dm hh1p (isDeepOf (jetDegree G) (seedDegree G))).isEmpty = false)
    (hsmax : seedDegree G ≤ smaxMask (31 - amask) (jetDegree G))
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q)
    (hH1p : hh1p = true → ∃ Q ∈ evaluated Crt (word M) auxBank1.shape (aux1Cutoff M.overhead.toNat), ¬ G ∣ Q)
    (hW4 : wm = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179691 M.overhead.toNat 836 - 1), ¬ G ∣ Q)
    (hD4 : dm = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179691 M.overhead.toNat 836 - 1), ¬ G ∣ Q)
    (hWD : wm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankWDeep.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179691 M.overhead.toNat PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : dm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankDDeep.shape
      (Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179691 M.overhead.toNat PairBanks.resDDeep - 1), ¬ G ∣ Q) :
    let idp := isDeepOf (jetDegree G) (seedDegree G)
    ∃ iv ∈ heavyIvls amask wm dm hh1p idp,
      iv.a = jetDegree G ∧ iv.slo ≤ seedDegree G ∧ seedDegree G ≤ iv.shi ∧
      (∀ c : Bool, (c = true → iv.has2 = true) →
        Nonempty (NormalPiece F Crt (zeroSet F G) (iv.pick c).f (iv.pick c).e (iv.pick c).v)) := by
  set idp := isDeepOf (jetDegree G) (seedDegree G)
  have hkey := heavy_all_ok amask wm dm hh1p idp ham1 ham30 hwm hdm hne
  simp only [heavyKeyOk, Bool.and_eq_true, List.all_eq_true] at hkey
  have ha_mem : jetDegree G ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) := by simp; omega
  have hmin : heavyMinOf (jetDegree G) ≤ seedDegree G := heavyMinOf_le_of_isHeavy jd2 jd7 sd1 hHvy
  have hcovA := hkey.2 (jetDegree G) ha_mem
  have hle : heavyMinOf (jetDegree G) ≤ smaxMask (31 - amask) (jetDegree G) := by omega
  simp only [Nat.ble_eq.mpr hle, ↓reduceIte, List.all_eq_true] at hcovA
  have hd_mem : seedDegree G - heavyMinOf (jetDegree G) ∈
      List.range (smaxMask (31 - amask) (jetDegree G) + 1 - heavyMinOf (jetDegree G)) :=
    List.mem_range.mpr (by omega)
  have hcovS := hcovA _ hd_mem
  have hs_eq : heavyMinOf (jetDegree G) + (seedDegree G - heavyMinOf (jetDegree G)) = seedDegree G := by omega
  simp only [hs_eq, idp, beq_self_eq_true, ↓reduceIte] at hcovS
  obtain ⟨iv, hiv, hmatch⟩ := List.any_eq_true.mp hcovS
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.ble_eq] at hmatch
  obtain ⟨⟨⟨hnlw, haeq⟩, hslo⟩, hshi⟩ := hmatch
  have hok := hkey.1 iv hiv
  -- Case split on whether `iv` has a companion `isLW = true` entry in `heavyIvls`!
  cases hhasLW : (heavyIvls amask wm dm hh1p idp).any
      (fun lw => lw.isLW && lw.a == iv.a && lw.slo == iv.slo && lw.shi == iv.shi) with
  | false =>
    rw [hhasLW] at hok
    unfold choiceRecOk at hok
    simp only [hnlw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
    have hav := fun (sid : StageId) hsid => avoids_stageAllowedTight lo hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
      amask wm dm hh1p false iv.a iv.slo haeq.symm hslo hH hH1p hW4 hD4 hWD hDD (by simp) (by simp) (by simp) (sid := sid) hsid
    refine ⟨iv, hiv, haeq, hslo, hshi, fun c hc => ?_⟩
    cases c
    · exact piece_of_entryOk F Crt lo hi noPole residues prime slope jd2 hok.1 haeq.symm hshi hav
    · have h2 := hc rfl
      rcases hok.2 with hcontra | hok2
      · rw [h2] at hcontra; cases hcontra
      · exact piece_of_entryOk F Crt lo hi noPole residues prime slope jd2 hok2 haeq.symm hshi hav
  | true =>
    obtain ⟨lw, hlw_mem, hlw_match⟩ := List.any_eq_true.mp hhasLW
    simp only [Bool.and_eq_true, beq_iff_eq] at hlw_match
    obtain ⟨⟨⟨hlw_is, hlw_a⟩, hlw_slo⟩, hlw_shi⟩ := hlw_match
    have hlw_ok := hkey.1 lw hlw_mem
    unfold choiceRecOk at hlw_ok
    simp only [hlw_is, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, Bool.not_eq_true'] at hlw_ok
    obtain ⟨⟨⟨⟨⟨⟨hlw_a2, hlw_rng⟩, _⟩, hlw_f⟩, hlw_e0⟩, hlw_v0⟩, hlw_nh2⟩ := hlw_ok
    -- Pick the exact Fin 56 LowWeight index (`34 / 40 / 47`) matching `lw.slo` (`31 / 36 / 42`)!
    let lwIdx : Fin 56 :=
      if lw.slo = 31 then ⟨34, by decide⟩
      else if lw.slo = 36 then ⟨40, by decide⟩
      else ⟨47, by decide⟩
    have hsd_le : seedDegree G ≤ _root_.Lower6960.Prefix6969Early.seed lwIdx := by
      rcases hlw_rng with (⟨h31, h35⟩ | ⟨h36, h41⟩) | ⟨h42, h48⟩
      · have : lwIdx = ⟨34, by decide⟩ := by dsimp [lwIdx]; rw [if_pos h31]
        rw [this]; change seedDegree G ≤ 35; omega
      · have : lwIdx = ⟨40, by decide⟩ := by dsimp [lwIdx]; rw [if_neg (by omega), if_pos h36]
        rw [this]; change seedDegree G ≤ 41; omega
      · have : lwIdx = ⟨47, by decide⟩ := by dsimp [lwIdx]; rw [if_neg (by omega), if_neg (by omega)]
        rw [this]; change seedDegree G ≤ 48; omega
    by_cases hlow : RawPhysicalDegree.weight (131071 - M.overhead.toNat)
        (131071 - M.overhead.toNat - 1) phys.raw < LowWeight.threshold lwIdx
    · -- LowWeight branch! Use `lw ∈ heavyIvls`!
      have hcard := LowWeight.low_count F (filter_subset _ Γ) lo hi noPole
        (fun γ hγ => residues γ (mem_filter.mp hγ).1) phys prime slope (by omega) lwIdx
        hsd_le hlow (fun γ hγ => (mem_filter.mp hγ).2)
      refine ⟨lw, hlw_mem, by omega, by omega, by omega, fun c hc => ?_⟩
      cases c
      · simp only [ChoiceRec.pick, ChoiceRec.box1, Bool.false_eq_true, ↓reduceIte, hlw_e0, hlw_v0]
        exact ⟨NormalPiece.ofCard F Crt (hcard.trans hlw_f)⟩
      · have := hc rfl; rw [hlw_nh2] at this; cases this
    · -- HighWeight branch! Use `iv ∈ heavyIvls` with `allowS2 = true`!
      push_neg at hlow
      have hW31 : true = true → iv.a = 2 → iv.slo = 31 →
          305026 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
        intro _ _ h31
        have : lwIdx = ⟨34, by decide⟩ := by dsimp [lwIdx]; rw [if_pos (by omega)]
        rw [this] at hlow
        have ht : LowWeight.threshold ⟨34, by decide⟩ = 305026 := by decide
        omega
      have hW36 : true = true → iv.a = 2 → iv.slo = 36 →
          303743 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
        intro _ _ h36
        have : lwIdx = ⟨40, by decide⟩ := by dsimp [lwIdx]; rw [if_neg (by omega), if_pos (by omega)]
        rw [this] at hlow
        have ht : LowWeight.threshold ⟨40, by decide⟩ = 303743 := by decide
        omega
      have hW42 : true = true → iv.a = 2 → iv.slo = 42 →
          301991 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
        intro _ _ h42
        have : lwIdx = ⟨47, by decide⟩ := by dsimp [lwIdx]; rw [if_neg (by omega), if_neg (by omega)]
        rw [this] at hlow
        have ht : LowWeight.threshold ⟨47, by decide⟩ = 301991 := by decide
        omega
      rw [hhasLW] at hok
      unfold choiceRecOk at hok
      simp only [hnlw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
      have hav := fun (sid : StageId) hsid => avoids_stageAllowedTight lo hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
        amask wm dm hh1p true iv.a iv.slo haeq.symm hslo hH hH1p hW4 hD4 hWD hDD hW31 hW36 hW42 (sid := sid) hsid
      refine ⟨iv, hiv, haeq, hslo, hshi, fun c hc => ?_⟩
      cases c
      · exact piece_of_entryOk F Crt lo hi noPole residues prime slope jd2 hok.1 haeq.symm hshi hav
      · have h2 := hc rfl
        rcases hok.2 with hcontra | hok2
        · rw [h2] at hcontra; cases hcontra
        · exact piece_of_entryOk F Crt lo hi noPole residues prime slope jd2 hok2 haeq.symm hshi hav

end
end Koala6974.Band74M.PieceBridge

end Band74M
