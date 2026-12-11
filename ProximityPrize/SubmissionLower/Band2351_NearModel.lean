import ProximityPrize.SubmissionLower.Band2351_CaseI2Cert
import ProximityPrize.SubmissionLower.Band2351_CaseI2_0
import ProximityPrize.SubmissionLower.Band2351_CaseI2_1
import ProximityPrize.SubmissionLower.Band2351_CaseI2_6
import ProximityPrize.SubmissionLower.Band2351_CaseI2_7
import ProximityPrize.SubmissionLower.Band2351_LowWeight
import ProximityPrize.SubmissionLower.Band2351_Slots
import ProximityPrize.SubmissionLower.MasterBridge6976

set_option Elab.async true
-- merged module: Band2351_PieceBridge
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

/-!
# Semantic `NormalPiece` Builders (`Band2351_PieceBridge`)

Lightweight bridge (imports ONLY `Band2351_RescueDataB`, ZERO `WideProfiles`) connecting:
- `stageAllowedTight` → avoiding stage rows via `Helper5`, `PairBanks`, `HelperForbid2`, `RescueSrc` (77 solo stages!)
- `entryOk` → `NormalPiece` via `RescuePlans.early_card_of_entry`, `normal_piece_of_entry`,
  `Order2Small.seed_zero_card_le_78`
- `lightPerA` & `heavyIvls` (including `LowWeight.low_count` at `i = 34/40/47/53` and upgraded
  `WDeep`/`DDeep` tables!) → `ChoiceRec` + `NormalPiece` for BOTH `p1` and `p2`!
-/

namespace Koala6976.Band2351.PieceBridge
open B2351
noncomputable section

open Finset Polynomial
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open B2351.Lower6960.Far6969RescueGeometry (Model Family word)
open Koala6976.Band2351.Helper5 (helperBank helperCutoff helperReserve)
open Koala6976.Band2351.HelperForbid2 (IsHeavy IsDeep auxBank1 aux1Cutoff aux1Reserve)
open Koala6976.Band2351.NormalMerge (NormalPiece)
open Koala6976.Band2351.RescuePlans
  (StageId stageOfId avoids_helper_res0 avoids_helper_resR
   earlyAt normAt numEarly numNorm early_card_of_entry normal_piece_of_entry)
open Koala6976.Band2351.RescueTables
  (ChoiceRec smaxMask heavyMinOf isDeepOf stageAllowedTight entryOk choiceRecOk
   lightPerA lightKeyOk light_all_ok heavyIvls heavyKeyOk heavy_all_ok)
open Koala6976.Band2351.Order2Small (smallCap seed_zero_card_le_78)
open scoped Classical

abbrev zeroSet {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ) (G : Jet) : Finset K :=
  Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)

/-! ### 1. Complete `stageAllowedTight` Avoidance Dispatcher (77 Solo Stages) -/

theorem avoids_stageAllowedTight {h : ℕ} (lo : 2351 ≤ h) (hi : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128643 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (amask wMode dMode : ℕ) (hh1p allowS2 : Bool)
    (a slo : ℕ) (ha : jetDegree G = a) (hslo : slo ≤ seedDegree G)
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q)
    (hH1p : hh1p = true →
      ∃ Q ∈ evaluated Crt word auxBank1.shape (aux1Cutoff h), ¬ G ∣ Q)
    (hW4 : wMode = 1 →
      ∃ Q ∈ evaluated Crt word PairBanks.reqW4.bank.shape
        (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179672 h 375 - 1), ¬ G ∣ Q)
    (hD4 : dMode = 1 →
      ∃ Q ∈ evaluated Crt word PairBanks.reqD4.bank.shape
        (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179672 h 521 - 1), ¬ G ∣ Q)
    (hWD : wMode = 2 →
      ∃ Q ∈ evaluated Crt word PairBanks.bankWDeep.shape
        (_root_.Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179672 h PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : dMode = 2 →
      ∃ Q ∈ evaluated Crt word PairBanks.bankDDeep.shape
        (_root_.Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179672 h PairBanks.resDDeep - 1), ¬ G ∣ Q)
    (hS2_31 : allowS2 = true → a = 2 → slo = 31 →
      304443 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hS2_36 : allowS2 = true → a = 2 → slo = 36 →
      303093 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hS2_42 : allowS2 = true → a = 2 → slo = 42 →
      301248 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hS2_49 : allowS2 = true → a = 2 → slo = 49 →
      298785 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    {sid : StageId} (hal : stageAllowedTight amask wMode dMode hh1p a slo allowS2 sid = true) :
    ∃ Q ∈ evaluated Crt word (stageOfId sid).1.shape
      (_root_.Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179672 h (stageOfId sid).2 - 1), ¬ G ∣ Q := by
  have hirr : Irreducible G := prime.irreducible
  have hsl : 0 < G.natDegree := by omega
  have hus : UsesSeed G := by
    by_contra hno
    have h0 : seedDegree G = 0 :=
      Nat.le_zero.mp ((K1_14_2_2_2_1.seedDegree_le G 0).2 fun j' i' => by
        by_contra hpos; exact hno ⟨j', i', by omega⟩)
    omega
  have hw3 : 3 ≤ jetDegree G → 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h3; have := Nat.mul_le_mul_right 128643 h3; omega
  have hw4 : 4 ≤ jetDegree G → 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h4; have := Nat.mul_le_mul_right 128643 h4; omega
  have hw5 : 5 ≤ jetDegree G → 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h5; have := Nat.mul_le_mul_right 128643 h5; omega
  have hw6 : 6 ≤ jetDegree G → 771857 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h6; have := Nat.mul_le_mul_right 128643 h6; omega
  have hw7 : 7 ≤ jetDegree G → 900500 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h7; have := Nat.mul_le_mul_right 128643 h7; omega
  cases sid with
  | h0 k => exact avoids_helper_res0 hi Crt word k (hH k (by simpa [stageAllowedTight] using hal))
  | hR k => exact avoids_helper_resR Crt word k (hH k (by simpa [stageAllowedTight] using hal))
  | h1p  => exact hH1p (by simpa [stageAllowedTight] using hal)
  | w4   => exact hW4 (by simpa [stageAllowedTight] using hal)
  | d4   => exact hD4 (by simpa [stageAllowedTight] using hal)
  | wd   => exact hWD (by simpa [stageAllowedTight] using hal)
  | dd   => exact hDD (by simpa [stageAllowedTight] using hal)
  | solo idx =>
    clear hH hH1p hW4 hD4 hWD hDD wtConst
    rcases idx with ⟨n, hn⟩
    by_cases hlt_0_76 : n < 38
    ·
      by_cases hlt_0_37 : n < 19
      ·
        by_cases hlt_0_18 : n < 9
        ·
          by_cases hlt_0_8 : n < 4
          ·
            by_cases hlt_0_3 : n < 2
            ·
              by_cases hlt_0_1 : n < 1
              ·
                have hne : n = 0 := by omega
                subst hne
                have hal : (allowS2 = true ∧ a = 2) ∧ (((slo = 31 ∨ slo = 36) ∨ slo = 42) ∨ slo = 49) := by
                  have h0 : (allowS2 && (a == 2) && (slo == 31 || slo == 36 || slo == 42 || slo == 49)) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                have hw : 298785 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
                  rcases hal.2 with ((h31 | h36) | h42) | h49
                  · have := hS2_31 hal.1.1 hal.1.2 h31; omega
                  · have := hS2_36 hal.1.1 hal.1.2 h36; omega
                  · have := hS2_42 hal.1.1 hal.1.2 h42; omega
                  · have := hS2_49 hal.1.1 hal.1.2 h49; omega
                have hs31 : 31 ≤ seedDegree G := by
                  rcases hal.2 with ((h31 | h36) | h42) | h49 <;> omega
                exact RescueSrc.av_solo_0 lo hi Crt word phys hirr hsl hus jd2 hw hs31
              ·
                have hne : n = 1 := by omega
                subst hne
                have hal : (allowS2 = true ∧ a = 2) ∧ (((slo = 31 ∨ slo = 36) ∨ slo = 42) ∨ slo = 49) := by
                  have h0 : (allowS2 && (a == 2) && (slo == 31 || slo == 36 || slo == 42 || slo == 49)) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                have hw : 298785 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
                  rcases hal.2 with ((h31 | h36) | h42) | h49
                  · have := hS2_31 hal.1.1 hal.1.2 h31; omega
                  · have := hS2_36 hal.1.1 hal.1.2 h36; omega
                  · have := hS2_42 hal.1.1 hal.1.2 h42; omega
                  · have := hS2_49 hal.1.1 hal.1.2 h49; omega
                have hs31 : 31 ≤ seedDegree G := by
                  rcases hal.2 with ((h31 | h36) | h42) | h49 <;> omega
                exact RescueSrc.av_solo_1 lo hi Crt word phys hirr hsl hus jd2 hw hs31
            ·
              by_cases hlt_2_3 : n < 3
              ·
                have hne : n = 2 := by omega
                subst hne
                have hal : (allowS2 = true ∧ a = 2) ∧ (((slo = 31 ∨ slo = 36) ∨ slo = 42) ∨ slo = 49) := by
                  have h0 : (allowS2 && (a == 2) && (slo == 31 || slo == 36 || slo == 42 || slo == 49)) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                have hw : 298785 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
                  rcases hal.2 with ((h31 | h36) | h42) | h49
                  · have := hS2_31 hal.1.1 hal.1.2 h31; omega
                  · have := hS2_36 hal.1.1 hal.1.2 h36; omega
                  · have := hS2_42 hal.1.1 hal.1.2 h42; omega
                  · have := hS2_49 hal.1.1 hal.1.2 h49; omega
                have hs31 : 31 ≤ seedDegree G := by
                  rcases hal.2 with ((h31 | h36) | h42) | h49 <;> omega
                exact RescueSrc.av_solo_2 lo hi Crt word phys hirr hsl hus jd2 hw hs31
              ·
                have hne : n = 3 := by omega
                subst hne
                have hal : (allowS2 = true ∧ a = 2) ∧ (((slo = 31 ∨ slo = 36) ∨ slo = 42) ∨ slo = 49) := by
                  have h0 : (allowS2 && (a == 2) && (slo == 31 || slo == 36 || slo == 42 || slo == 49)) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                have hw : 298785 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
                  rcases hal.2 with ((h31 | h36) | h42) | h49
                  · have := hS2_31 hal.1.1 hal.1.2 h31; omega
                  · have := hS2_36 hal.1.1 hal.1.2 h36; omega
                  · have := hS2_42 hal.1.1 hal.1.2 h42; omega
                  · have := hS2_49 hal.1.1 hal.1.2 h49; omega
                have hs31 : 31 ≤ seedDegree G := by
                  rcases hal.2 with ((h31 | h36) | h42) | h49 <;> omega
                exact RescueSrc.av_solo_3 lo hi Crt word phys hirr hsl hus jd2 hw hs31
          ·
            by_cases hlt_4_8 : n < 6
            ·
              by_cases hlt_4_5 : n < 5
              ·
                have hne : n = 4 := by omega
                subst hne
                have hal : (allowS2 = true ∧ a = 2) ∧ (((slo = 31 ∨ slo = 36) ∨ slo = 42) ∨ slo = 49) := by
                  have h0 : (allowS2 && (a == 2) && (slo == 31 || slo == 36 || slo == 42 || slo == 49)) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                have hw : 298785 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
                  rcases hal.2 with ((h31 | h36) | h42) | h49
                  · have := hS2_31 hal.1.1 hal.1.2 h31; omega
                  · have := hS2_36 hal.1.1 hal.1.2 h36; omega
                  · have := hS2_42 hal.1.1 hal.1.2 h42; omega
                  · have := hS2_49 hal.1.1 hal.1.2 h49; omega
                have hs31 : 31 ≤ seedDegree G := by
                  rcases hal.2 with ((h31 | h36) | h42) | h49 <;> omega
                exact RescueSrc.av_solo_4 lo hi Crt word phys hirr hsl hus jd2 hw hs31
              ·
                have hne : n = 5 := by omega
                subst hne
                have hal : (allowS2 = true ∧ a = 2) ∧ slo = 31 := by
                  have h0 : (allowS2 && (a == 2) && (slo == 31)) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_5 lo hi Crt word phys hirr hsl hus jd2 (hS2_31 hal.1.1 hal.1.2 hal.2) (hal.2 ▸ hslo)
            ·
              by_cases hlt_6_8 : n < 7
              ·
                have hne : n = 6 := by omega
                subst hne
                have hal : (allowS2 = true ∧ a = 2) ∧ slo = 36 := by
                  have h0 : (allowS2 && (a == 2) && (slo == 36)) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_6 lo hi Crt word phys hirr hsl hus jd2 (hS2_36 hal.1.1 hal.1.2 hal.2) (hal.2 ▸ hslo)
              ·
                by_cases hlt_7_8 : n < 8
                ·
                  have hne : n = 7 := by omega
                  subst hne
                  have hal : (allowS2 = true ∧ a = 2) ∧ slo = 42 := by
                    have h0 : (allowS2 && (a == 2) && (slo == 42)) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_7 lo hi Crt word phys hirr hsl hus jd2 (hS2_42 hal.1.1 hal.1.2 hal.2) (hal.2 ▸ hslo)
                ·
                  have hne : n = 8 := by omega
                  subst hne
                  have hal : (allowS2 = true ∧ a = 2) ∧ slo = 49 := by
                    have h0 : (allowS2 && (a == 2) && (slo == 49)) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_8 lo hi Crt word phys hirr hsl hus jd2 (hS2_49 hal.1.1 hal.1.2 hal.2) (hal.2 ▸ hslo)
        ·
          by_cases hlt_9_18 : n < 14
          ·
            by_cases hlt_9_13 : n < 11
            ·
              by_cases hlt_9_10 : n < 10
              ·
                have hne : n = 9 := by omega
                subst hne
                have hal : a = 3 ∧ 24 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 24 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_9 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 10 := by omega
                subst hne
                have hal : a = 3 ∧ 24 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 24 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_10 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_11_13 : n < 12
              ·
                have hne : n = 11 := by omega
                subst hne
                have hal : a = 3 ∧ 24 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 24 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_11 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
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
            by_cases hlt_14_18 : n < 16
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
              by_cases hlt_16_18 : n < 17
              ·
                have hne : n = 16 := by omega
                subst hne
                have hal : a = 3 ∧ 26 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 26 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_16 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                by_cases hlt_17_18 : n < 18
                ·
                  have hne : n = 17 := by omega
                  subst hne
                  have hal : a = 3 ∧ 26 ≤ slo := by
                    have h0 : (a == 3 && Nat.ble 26 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_17 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
                ·
                  have hne : n = 18 := by omega
                  subst hne
                  have hal : a = 3 ∧ 26 ≤ slo := by
                    have h0 : (a == 3 && Nat.ble 26 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_18 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
      ·
        by_cases hlt_19_37 : n < 28
        ·
          by_cases hlt_19_27 : n < 23
          ·
            by_cases hlt_19_22 : n < 21
            ·
              by_cases hlt_19_20 : n < 20
              ·
                have hne : n = 19 := by omega
                subst hne
                have hal : a = 3 ∧ 26 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 26 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_19 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 20 := by omega
                subst hne
                have hal : a = 3 ∧ 26 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 26 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_20 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_21_22 : n < 22
              ·
                have hne : n = 21 := by omega
                subst hne
                have hal : a = 3 ∧ 29 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 29 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_21 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 22 := by omega
                subst hne
                have hal : a = 3 ∧ 35 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 35 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_22 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
          ·
            by_cases hlt_23_27 : n < 25
            ·
              by_cases hlt_23_24 : n < 24
              ·
                have hne : n = 23 := by omega
                subst hne
                have hal : a = 3 ∧ 40 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 40 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_23 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 24 := by omega
                subst hne
                have hal : a = 4 ∧ 16 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 16 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_24 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_25_27 : n < 26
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
          by_cases hlt_28_37 : n < 33
          ·
            by_cases hlt_28_32 : n < 30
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
              by_cases hlt_30_32 : n < 31
              ·
                have hne : n = 30 := by omega
                subst hne
                have hal : a = 4 ∧ 20 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 20 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_30 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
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
            by_cases hlt_33_37 : n < 35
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
              by_cases hlt_35_37 : n < 36
              ·
                have hne : n = 35 := by omega
                subst hne
                have hal : a = 4 ∧ 39 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 39 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_35 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                by_cases hlt_36_37 : n < 37
                ·
                  have hne : n = 36 := by omega
                  subst hne
                  have hal : a = 4 ∧ 44 ≤ slo := by
                    have h0 : (a == 4 && Nat.ble 44 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_36 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
                ·
                  have hne : n = 37 := by omega
                  subst hne
                  have hal : a = 5 ∧ 13 ≤ slo := by
                    have h0 : (a == 5 && Nat.ble 13 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_37 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
    ·
      by_cases hlt_38_76 : n < 57
      ·
        by_cases hlt_38_56 : n < 47
        ·
          by_cases hlt_38_46 : n < 42
          ·
            by_cases hlt_38_41 : n < 40
            ·
              by_cases hlt_38_39 : n < 39
              ·
                have hne : n = 38 := by omega
                subst hne
                have hal : a = 5 ∧ 13 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 13 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_38 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 39 := by omega
                subst hne
                have hal : a = 5 ∧ 13 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 13 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_39 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_40_41 : n < 41
              ·
                have hne : n = 40 := by omega
                subst hne
                have hal : a = 5 ∧ 13 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 13 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_40 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 41 := by omega
                subst hne
                have hal : a = 5 ∧ 13 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 13 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_41 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
          ·
            by_cases hlt_42_46 : n < 44
            ·
              by_cases hlt_42_43 : n < 43
              ·
                have hne : n = 42 := by omega
                subst hne
                have hal : a = 5 ∧ 13 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 13 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_42 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 43 := by omega
                subst hne
                have hal : a = 5 ∧ 9 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 9 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_43 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_44_46 : n < 45
              ·
                have hne : n = 44 := by omega
                subst hne
                have hal : a = 6 ∧ 9 ≤ slo := by
                  have h0 : (a == 6 && Nat.ble 9 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_44 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw6 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                by_cases hlt_45_46 : n < 46
                ·
                  have hne : n = 45 := by omega
                  subst hne
                  have hal : a = 6 ∧ 9 ≤ slo := by
                    have h0 : (a == 6 && Nat.ble 9 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_45 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw6 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
                ·
                  have hne : n = 46 := by omega
                  subst hne
                  have hal : a = 6 ∧ 9 ≤ slo := by
                    have h0 : (a == 6 && Nat.ble 9 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_46 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw6 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
        ·
          by_cases hlt_47_56 : n < 52
          ·
            by_cases hlt_47_51 : n < 49
            ·
              by_cases hlt_47_48 : n < 48
              ·
                have hne : n = 47 := by omega
                subst hne
                have hal : a = 6 ∧ 9 ≤ slo := by
                  have h0 : (a == 6 && Nat.ble 9 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_47 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw6 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 48 := by omega
                subst hne
                have hal : a = 6 ∧ 9 ≤ slo := by
                  have h0 : (a == 6 && Nat.ble 9 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_48 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw6 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_49_51 : n < 50
              ·
                have hne : n = 49 := by omega
                subst hne
                have hal : a = 6 ∧ 9 ≤ slo := by
                  have h0 : (a == 6 && Nat.ble 9 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_49 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw6 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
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
            by_cases hlt_52_56 : n < 54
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
              by_cases hlt_54_56 : n < 55
              ·
                have hne : n = 54 := by omega
                subst hne
                have hal : a = 5 ∧ 25 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 25 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_54 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                by_cases hlt_55_56 : n < 56
                ·
                  have hne : n = 55 := by omega
                  subst hne
                  have hal : a = 5 ∧ 35 ≤ slo := by
                    have h0 : (a == 5 && Nat.ble 35 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_55 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
                ·
                  have hne : n = 56 := by omega
                  subst hne
                  have hal : a = 3 ∧ 21 ≤ slo := by
                    have h0 : (a == 3 && Nat.ble 21 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_56 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
      ·
        by_cases hlt_57_76 : n < 67
        ·
          by_cases hlt_57_66 : n < 62
          ·
            by_cases hlt_57_61 : n < 59
            ·
              by_cases hlt_57_58 : n < 58
              ·
                have hne : n = 57 := by omega
                subst hne
                have hal : a = 4 ∧ 13 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 13 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_57 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 58 := by omega
                subst hne
                have hal : a = 4 ∧ 15 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 15 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_58 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_59_61 : n < 60
              ·
                have hne : n = 59 := by omega
                subst hne
                have hal : a = 5 ∧ 10 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 10 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_59 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                by_cases hlt_60_61 : n < 61
                ·
                  have hne : n = 60 := by omega
                  subst hne
                  have hal : a = 6 ∧ 7 ≤ slo := by
                    have h0 : (a == 6 && Nat.ble 7 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_60 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw6 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
                ·
                  have hne : n = 61 := by omega
                  subst hne
                  have hal : a = 3 ∧ 16 ≤ slo := by
                    have h0 : (a == 3 && Nat.ble 16 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_61 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
          ·
            by_cases hlt_62_66 : n < 64
            ·
              by_cases hlt_62_63 : n < 63
              ·
                have hne : n = 62 := by omega
                subst hne
                have hal : a = 4 ∧ 13 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 13 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_62 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 63 := by omega
                subst hne
                have hal : a = 3 ∧ 29 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 29 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_63 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_64_66 : n < 65
              ·
                have hne : n = 64 := by omega
                subst hne
                have hal : a = 4 ∧ 10 ≤ slo := by
                  have h0 : (a == 4 && Nat.ble 10 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_64 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                by_cases hlt_65_66 : n < 66
                ·
                  have hne : n = 65 := by omega
                  subst hne
                  have hal : a = 4 ∧ 13 ≤ slo := by
                    have h0 : (a == 4 && Nat.ble 13 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_65 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
                ·
                  have hne : n = 66 := by omega
                  subst hne
                  have hal : a = 4 ∧ 15 ≤ slo := by
                    have h0 : (a == 4 && Nat.ble 15 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_66 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw4 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
        ·
          by_cases hlt_67_76 : n < 72
          ·
            by_cases hlt_67_71 : n < 69
            ·
              by_cases hlt_67_68 : n < 68
              ·
                have hne : n = 67 := by omega
                subst hne
                have hal : a = 3 ∧ 24 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 24 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_67 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 68 := by omega
                subst hne
                have hal : a = 3 ∧ 26 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 26 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_68 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_69_71 : n < 70
              ·
                have hne : n = 69 := by omega
                subst hne
                have hal : a = 5 ∧ 25 ≤ slo := by
                  have h0 : (a == 5 && Nat.ble 25 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_69 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw5 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                by_cases hlt_70_71 : n < 71
                ·
                  have hne : n = 70 := by omega
                  subst hne
                  have hal : a = 3 ∧ 45 ≤ slo := by
                    have h0 : (a == 3 && Nat.ble 45 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_70 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
                ·
                  have hne : n = 71 := by omega
                  subst hne
                  have hal : a = 3 ∧ 24 ≤ slo := by
                    have h0 : (a == 3 && Nat.ble 24 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_71 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
          ·
            by_cases hlt_72_76 : n < 74
            ·
              by_cases hlt_72_73 : n < 73
              ·
                have hne : n = 72 := by omega
                subst hne
                have hal : a = 3 ∧ 25 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 25 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_72 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                have hne : n = 73 := by omega
                subst hne
                have hal : a = 3 ∧ 24 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 24 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_73 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
            ·
              by_cases hlt_74_76 : n < 75
              ·
                have hne : n = 74 := by omega
                subst hne
                have hal : a = 3 ∧ 24 ≤ slo := by
                  have h0 : (a == 3 && Nat.ble 24 slo) = true := hal
                  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                exact RescueSrc.av_solo_74 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
              ·
                by_cases hlt_75_76 : n < 76
                ·
                  have hne : n = 75 := by omega
                  subst hne
                  have hal : a = 3 ∧ 24 ≤ slo := by
                    have h0 : (a == 3 && Nat.ble 24 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_75 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)
                ·
                  have hne : n = 76 := by omega
                  subst hne
                  have hal : a = 3 ∧ 24 ≤ slo := by
                    have h0 : (a == 3 && Nat.ble 24 slo) = true := hal
                    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] using h0
                  exact RescueSrc.av_solo_76 lo hi Crt word phys hirr hsl hus (ha ▸ hal.1 ▸ le_rfl) (hw3 (ha ▸ hal.1 ▸ le_rfl)) (Nat.le_trans hal.2 hslo)

/-! ### 2. `piece_of_entryOk` (Early / Normal / Order2Small) -/

theorem piece_of_entryOk {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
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
        (_root_.Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179672 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q) :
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
    have hcard := seed_zero_card_le_78 (Koala6976.Closing.liftFamily76_77 F) (filter_subset _ Γ) Crt lo (hi.trans (by decide)) noPole residues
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
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128643 - 1 ≤
      RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    {amask wm dm : ℕ} (ham1 : 1 ≤ amask) (ham30 : amask ≤ 30) (hwm : wm ≤ 2) (hdm : dm ≤ 2)
    {iv : ChoiceRec} (hiv : iv ∈ lightPerA amask wm dm)
    (ha : iv.a = jetDegree G) (hslo : iv.slo ≤ seedDegree G) (hshi : seedDegree G ≤ iv.shi)
    (hnlw : iv.isLW = false)
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q)
    (hW4 : wm = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179672 M.overhead.toNat 375 - 1), ¬ G ∣ Q)
    (hD4 : dm = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179672 M.overhead.toNat 521 - 1), ¬ G ∣ Q)
    (hWD : wm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankWDeep.shape
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179672 M.overhead.toNat PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : dm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankDDeep.shape
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179672 M.overhead.toNat PairBanks.resDDeep - 1), ¬ G ∣ Q)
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
    amask wm dm false false iv.a iv.slo ha.symm hslo hH (by simp) hW4 hD4 hWD hDD (by simp) (by simp) (by simp) (by simp) (sid := sid) hsid
  cases c
  · exact piece_of_entryOk F Crt lo hi noPole residues prime slope jd2 hok.1 ha.symm hshi hav
  · have h2 := hc rfl
    rcases hok.2 with hcontra | hok2
    · rw [h2] at hcontra; cases hcontra
    · exact piece_of_entryOk F Crt lo hi noPole residues prime slope jd2 hok2 ha.symm hshi hav

theorem choiceRec_of_light {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128643 - 1 ≤
      RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hnh : ¬ IsHeavy G)
    {amask wm dm : ℕ} (ham1 : 1 ≤ amask) (ham30 : amask ≤ 30) (hwm : wm ≤ 2) (hdm : dm ≤ 2)
    (hne : (lightPerA amask wm dm).isEmpty = false)
    (hsmax : seedDegree G ≤ smaxMask (31 - amask) (jetDegree G))
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q)
    (hW4 : wm = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179672 M.overhead.toNat 375 - 1), ¬ G ∣ Q)
    (hD4 : dm = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179672 M.overhead.toNat 521 - 1), ¬ G ∣ Q)
    (hWD : wm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankWDeep.shape
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179672 M.overhead.toNat PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : dm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankDDeep.shape
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179672 M.overhead.toNat PairBanks.resDDeep - 1), ¬ G ∣ Q) :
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
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128643 - 1 ≤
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
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179672 M.overhead.toNat 375 - 1), ¬ G ∣ Q)
    (hD4 : dm = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179672 M.overhead.toNat 521 - 1), ¬ G ∣ Q)
    (hWD : wm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankWDeep.shape
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179672 M.overhead.toNat PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : dm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankDDeep.shape
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179672 M.overhead.toNat PairBanks.resDDeep - 1), ¬ G ∣ Q)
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
    amask wm dm hh1p false iv.a iv.slo ha.symm hslo hH hH1p hW4 hD4 hWD hDD (by simp) (by simp) (by simp) (by simp) (sid := sid) hsid
  cases c
  · exact piece_of_entryOk F Crt lo hi noPole residues prime slope jd2 hok.1 ha.symm hshi hav
  · have h2 := hc rfl
    rcases hok.2 with hcontra | hok2
    · rw [h2] at hcontra; cases hcontra
    · exact piece_of_entryOk F Crt lo hi noPole residues prime slope jd2 hok2 ha.symm hshi hav

theorem choiceRec_of_heavy {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j idx, (D.block j).eval (nodeL idx) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128643 - 1 ≤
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
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179672 M.overhead.toNat 375 - 1), ¬ G ∣ Q)
    (hD4 : dm = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179672 M.overhead.toNat 521 - 1), ¬ G ∣ Q)
    (hWD : wm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankWDeep.shape
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179672 M.overhead.toNat PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : dm = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankDDeep.shape
      (_root_.Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179672 M.overhead.toNat PairBanks.resDDeep - 1), ¬ G ∣ Q) :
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
  cases hhasLW : (heavyIvls amask wm dm hh1p idp).any
      (fun lw => lw.isLW && lw.a == iv.a && lw.slo == iv.slo && lw.shi == iv.shi) with
  | false =>
    rw [hhasLW] at hok
    unfold choiceRecOk at hok
    simp only [hnlw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
    have hav := fun (sid : StageId) hsid => avoids_stageAllowedTight lo hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
      amask wm dm hh1p false iv.a iv.slo haeq.symm hslo hH hH1p hW4 hD4 hWD hDD (by simp) (by simp) (by simp) (by simp) (sid := sid) hsid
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
    -- Pick exact Fin 56 LowWeight index (34 / 40 / 47 / 53) matching lw.slo (31 / 36 / 42 / 49)!
    let lwIdx : Fin 56 :=
      if lw.slo = 31 then ⟨34, by decide⟩
      else if lw.slo = 36 then ⟨40, by decide⟩
      else if lw.slo = 42 then ⟨47, by decide⟩
      else ⟨55, by decide⟩
    have hsd_le : seedDegree G ≤ _root_.B2351.Lower6960.Prefix6969Early.seed lwIdx := by
      rcases hlw_rng with ((⟨h31, h35⟩ | ⟨h36, h41⟩) | ⟨h42, h48⟩) | ⟨h49, h56⟩
      · have : lwIdx = ⟨34, by decide⟩ := by dsimp [lwIdx]; rw [if_pos h31]
        rw [this]; change seedDegree G ≤ 35; omega
      · have : lwIdx = ⟨40, by decide⟩ := by dsimp [lwIdx]; rw [if_neg (by omega), if_pos h36]
        rw [this]; change seedDegree G ≤ 41; omega
      · have : lwIdx = ⟨47, by decide⟩ := by dsimp [lwIdx]; rw [if_neg (by omega), if_neg (by omega), if_pos h42]
        rw [this]; change seedDegree G ≤ 48; omega
      · have : lwIdx = ⟨55, by decide⟩ := by dsimp [lwIdx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [this]; change seedDegree G ≤ 56; omega
    by_cases hlow : RawPhysicalDegree.weight (131071 - M.overhead.toNat)
        (131071 - M.overhead.toNat - 1) phys.raw < _root_.B2351.Lower6960.Prefix6969Early.threshold lwIdx
    · have hcard := LowWeight.low_count F (filter_subset _ Γ) lo hi noPole
        (fun γ hγ => residues γ (mem_filter.mp hγ).1) phys prime slope (by omega) lwIdx
        hsd_le hlow (fun γ hγ => (mem_filter.mp hγ).2)
      refine ⟨lw, hlw_mem, by omega, by omega, by omega, fun c hc => ?_⟩
      cases c
      · simp only [ChoiceRec.pick, ChoiceRec.box1, Bool.false_eq_true, ↓reduceIte, hlw_e0, hlw_v0]
        exact ⟨NormalPiece.ofCard F Crt (hcard.trans hlw_f)⟩
      · have := hc rfl; rw [hlw_nh2] at this; cases this
    · push_neg at hlow
      have hW31 : true = true → iv.a = 2 → iv.slo = 31 →
          304443 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
        intro _ _ h31
        have : lwIdx = ⟨34, by decide⟩ := by dsimp [lwIdx]; rw [if_pos (by omega)]
        rw [this] at hlow
        have ht : _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨34, by decide⟩ = 304443 := by decide
        omega
      have hW36 : true = true → iv.a = 2 → iv.slo = 36 →
          303093 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
        intro _ _ h36
        have : lwIdx = ⟨40, by decide⟩ := by dsimp [lwIdx]; rw [if_neg (by omega), if_pos (by omega)]
        rw [this] at hlow
        have ht : _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨40, by decide⟩ = 303093 := by decide
        omega
      have hW42 : true = true → iv.a = 2 → iv.slo = 42 →
          301248 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
        intro _ _ h42
        have : lwIdx = ⟨47, by decide⟩ := by dsimp [lwIdx]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        rw [this] at hlow
        have ht : _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨47, by decide⟩ = 301248 := by decide
        omega
      have hW49 : true = true → iv.a = 2 → iv.slo = 49 →
          298785 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
        intro _ _ h49
        have : lwIdx = ⟨55, by decide⟩ := by dsimp [lwIdx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [this] at hlow
        have ht : _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨55, by decide⟩ = 298785 := by decide
        omega
      rw [hhasLW] at hok
      unfold choiceRecOk at hok
      simp only [hnlw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
      have hav := fun (sid : StageId) hsid => avoids_stageAllowedTight lo hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
        amask wm dm hh1p true iv.a iv.slo haeq.symm hslo hH hH1p hW4 hD4 hWD hDD hW31 hW36 hW42 hW49 (sid := sid) hsid
      refine ⟨iv, hiv, haeq, hslo, hshi, fun c hc => ?_⟩
      cases c
      · exact piece_of_entryOk F Crt lo hi noPole residues prime slope jd2 hok.1 haeq.symm hshi hav
      · have h2 := hc rfl
        rcases hok.2 with hcontra | hok2
        · rw [h2] at hcontra; cases hcontra
        · exact piece_of_entryOk F Crt lo hi noPole residues prime slope jd2 hok2 haeq.symm hshi hav

end
end Koala6976.Band2351.PieceBridge

end

-- merged module: Band2351_CaseI2_2
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Koala6976.Band2351.RescueTables
open B2351

theorem partI2_169_ok : checkPartI2Cert [1, 2, 4, 24] [(.S 3 24897651072 (.S 3 2 (.L 0) (.E [0,0,0,0])) (.S 0 24 (.S 1 28 (.S 3 66912224 (.S 2 28 (.S 1 6 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 2 6 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))) (.S 3 2 (.L 0) (.L 0))) (.S 2 28 (.S 1 6 (.S 2 6 (.S 3 16 (.L 0) (.L 0)) (.S 3 16 (.L 0) (.L 0))) (.S 2 6 (.S 3 16 (.L 0) (.L 0)) (.S 3 16 (.L 0) (.L 0)))) (.S 1 6 (.S 3 16 (.L 0) (.L 0)) (.S 3 16 (.L 0) (.L 0))))) (.S 2 28 (.S 3 66912224 (.S 3 2 (.L 0) (.L 0)) (.S 2 6 (.S 3 16 (.L 0) (.L 0)) (.S 3 16 (.L 0) (.L 0)))) (.S 3 80 (.L 0) (.L 0)))) (.S 1 24 (.S 2 28 (.S 3 66912224 (.S 0 4 (.S 2 6 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.L 0))) (.S 2 6 (.S 0 4 (.S 3 16 (.L 0) (.L 0)) (.S 3 16 (.L 0) (.L 0))) (.S 0 4 (.S 3 16 (.L 0) (.L 0)) (.S 3 16 (.L 0) (.L 0))))) (.S 0 4 (.S 3 66912224 (.S 3 2 (.L 0) (.L 0)) (.S 3 16 (.L 0) (.L 0))) (.S 3 80 (.L 0) (.L 0)))) (.S 2 24 (.S 0 4 (.S 3 66912224 (.S 1 4 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.L 0))) (.S 1 4 (.S 3 16 (.L 0) (.L 0)) (.S 3 16 (.L 0) (.L 0)))) (.S 1 4 (.S 3 66912224 (.S 3 2 (.L 0) (.L 0)) (.S 3 16 (.L 0) (.L 0))) (.S 3 80 (.L 0) (.L 0)))) (.S 3 80 (.L 0) (.L 0)))))), (.S 3 34356036088 (.S 3 6079024 (.S 3 2 (.L 0) (.E [0,0,0,0])) (.S 1 24 (.S 0 484 (.S 2 28 (.S 3 16380 (.S 0 24 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])) (.S 2 6 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,1])))) (.S 0 24 (.S 2 6 (.S 3 2 (.L 0) (.L 0)) (.S 3 2 (.L 0) (.L 0))) (.S 2 6 (.S 3 2 (.L 0) (.L 0)) (.S 3 2 (.L 0) (.L 0))))) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,1]))) (.S 2 28 (.S 3 16380 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 6 (.S 3 2 (.L 0) (.L 0)) (.S 3 2 (.L 0) (.L 0)))) (.S 3 10 (.L 0) (.E [0,0,0,1])))) (.S 2 24 (.S 0 484 (.S 1 4 (.S 3 16380 (.S 0 24 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,1]))) (.S 0 24 (.S 3 2 (.L 0) (.L 0)) (.S 3 2 (.L 0) (.L 0)))) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,1]))) (.S 1 4 (.S 3 16380 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.L 0))) (.S 3 10 (.L 0) (.E [0,0,0,1])))) (.S 3 10 (.L 0) (.S 3 63 (.L 1) (.L 0)))))) (.L 1)), (.S 3 34359214078 (.S 3 6224478400 (.S 0 3112206368 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 1 24 (.S 2 28 (.S 0 16728048 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 2 6 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 24 (.S 1 4 (.S 0 16728048 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.E [0,0,0,0]))))) (.S 0 3112206368 (.S 1 24 (.S 2 28 (.S 3 16744432 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 2 6 (.S 3 8 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 8 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))) (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 24 (.S 1 4 (.S 3 16744432 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 8 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 40 (.L 0) (.S 3 2047 (.L 0) (.E [0,0,0,0]))))) (.S 1 24 (.S 2 28 (.S 3 16744432 (.S 0 16728048 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 2 6 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))) (.S 0 16728048 (.S 2 6 (.S 3 8 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 8 (.L 0) (.L 0))) (.S 2 6 (.S 3 8 (.L 0) (.L 0)) (.S 3 8 (.L 0) (.L 0))))) (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 24 (.S 1 4 (.S 3 16744432 (.S 0 16728048 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 0 16728048 (.S 3 8 (.L 0) (.L 0)) (.S 3 8 (.L 0) (.L 0)))) (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 40 (.L 0) (.S 3 2047 (.L 0) (.E [0,0,0,0]))))))) (.L 0)), (.S 0 4294901758 (.S 1 4294504504 (.S 0 1073641500 (.S 0 759876 (.S 1 759876 (.S 3 15 (.L 8) (.S 2 16 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 3 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)))) (.S 2 24 (.S 3 484 (.L 8) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 15 (.L 8) (.S 3 3 (.E [0,0,0,0,0,0,0,0,0]) (.L 8))))) (.S 1 759876 (.S 2 24 (.S 3 484 (.L 8) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 15 (.L 8) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 759876 (.S 3 448 (.L 8) (.E [0,0,0,0])) (.S 3 448 (.L 8) (.E [0,0,0,0])))) (.S 0 1073641500 (.S 0 759876 (.S 3 384 (.L 8) (.E [0,0,0,0])) (.S 3 384 (.L 8) (.E [0,0,0,0]))) (.E [0,0,0,0]))) (.S 1 4294901758 (.E [1,1,1,1]) (.L 2))), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 3 34356036088 (.S 3 6079024 (.S 3 2 (.L 0) (.E [0,0,0,0])) (.S 0 24 (.S 2 484 (.S 1 28 (.S 3 16380 (.S 2 24 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 1 6 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))) (.S 2 24 (.S 1 6 (.S 3 2 (.L 0) (.L 0)) (.S 3 2 (.L 0) (.L 0))) (.S 1 6 (.S 3 2 (.L 0) (.L 0)) (.S 3 2 (.L 0) (.L 0))))) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 28 (.S 3 16380 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 1 6 (.S 3 2 (.L 0) (.L 0)) (.S 3 2 (.L 0) (.L 0)))) (.S 3 10 (.L 0) (.E [0,0,0,0])))) (.S 1 24 (.S 2 484 (.S 0 4 (.S 3 16380 (.S 2 24 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 24 (.S 3 2 (.L 0) (.L 0)) (.S 3 2 (.L 0) (.L 0)))) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 0 4 (.S 3 16380 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.L 0))) (.S 3 10 (.L 0) (.E [0,0,0,0])))) (.S 3 10 (.L 0) (.S 3 63 (.L 4) (.E [0,0,0,0])))))) (.L 0)), (.S 3 34359214078 (.S 3 6224478400 (.S 2 3112206368 (.S 3 2 (.L 0) (.S 3 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 0 24 (.S 1 28 (.S 2 16728048 (.S 3 2 (.L 0) (.S 3 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 1 6 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 24 (.S 0 4 (.S 2 16728048 (.S 3 2 (.L 0) (.S 3 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.S 3 15 (.L 0) (.E [0,0,0,0])))))) (.S 2 3112206368 (.S 0 24 (.S 1 28 (.S 3 16744432 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 1 6 (.S 3 8 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 8 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))) (.S 3 40 (.L 0) (.S 3 2047 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))) (.S 1 24 (.S 0 4 (.S 3 16744432 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 8 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 40 (.L 0) (.S 3 2047 (.L 0) (.S 3 31 (.E [0,0,0,0]) (.S 0 4 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))))))) (.S 0 24 (.S 1 28 (.S 3 16744432 (.S 2 16728048 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 1 6 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))) (.S 2 16728048 (.S 1 6 (.S 3 8 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 8 (.L 0) (.L 0))) (.S 1 6 (.S 3 8 (.L 0) (.L 0)) (.S 3 8 (.L 0) (.L 0))))) (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 24 (.S 0 4 (.S 3 16744432 (.S 2 16728048 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 16728048 (.S 3 8 (.L 0) (.L 0)) (.S 3 8 (.L 0) (.L 0)))) (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 40 (.L 0) (.S 3 2047 (.L 0) (.S 3 31 (.L 0) (.S 0 4 (.E [0,0,0,0]) (.E [0,0,0,0]))))))))) (.L 0)), (.S 0 4294504504 (.S 0 759876 (.S 2 384 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 384 (.L 8) (.E [0,0,0,0]))) (.E [0,0,0,4])) (.L 4)), (.S 2 4294504504 (.S 2 759876 (.S 0 384 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 384 (.L 8) (.E [0,0,0,0]))) (.E [0,0,0,1])) (.L 1)), (.S 0 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.S 0 759876 (.S 2 759876 (.S 3 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 16 (.S 3 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 3 (.S 0 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,8])))) (.S 1 24 (.S 3 484 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 2 759876 (.S 1 24 (.S 3 484 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 24 (.S 3 484 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 15 (.L 8) (.E [0,0,0,0,0,0,0,0,0]))))) (.S 2 759876 (.S 3 448 (.L 8) (.E [0,0,0,0])) (.S 3 448 (.L 8) (.E [0,0,0,0])))) (.S 0 1073641500 (.S 0 759876 (.S 3 384 (.L 8) (.E [0,0,0,0])) (.S 3 384 (.L 8) (.E [0,0,0,0]))) (.E [0,0,0,0]))) (.S 2 4294901758 (.S 2 1073641500 (.S 2 759876 (.S 3 384 (.L 8) (.E [0,0,0,0])) (.E [0,0,0,1])) (.L 1)) (.L 0))), (.S 3 34356036088 (.S 3 6079024 (.S 0 384 (.S 1 28 (.S 2 384 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 384 (.S 1 28 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.E [0,0,0,0])))) (.S 0 384 (.S 1 28 (.S 3 16380 (.S 2 384 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,4]))) (.S 2 384 (.S 1 6 (.S 3 2 (.L 0) (.L 0)) (.S 3 2 (.L 0) (.L 0))) (.S 1 6 (.S 2 100 (.S 3 2 (.L 0) (.L 0)) (.S 3 2 (.L 0) (.L 0))) (.S 3 2 (.L 0) (.L 0))))) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,4]))) (.S 2 384 (.S 1 28 (.S 3 16380 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,4])) (.S 1 6 (.S 0 100 (.S 3 2 (.L 0) (.L 0)) (.S 3 2 (.L 0) (.L 0))) (.S 3 2 (.L 0) (.L 0)))) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,4]))) (.S 1 24 (.S 0 100 (.S 2 100 (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 100 (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 10 (.L 0) (.E [0,0,0,0])))) (.S 3 10 (.L 0) (.S 3 63 (.E [0,0,0,0]) (.L 0))))))) (.L 4)), (.S 3 34359214078 (.S 3 8589132028 (.S 0 4294504504 (.S 3 6079024 (.S 0 759876 (.S 3 2 (.L 0) (.S 3 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 24 (.S 2 484 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))) (.S 0 759876 (.S 1 24 (.S 2 484 (.S 3 10 (.L 0) (.S 3 63 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 3 10 (.L 0) (.S 3 63 (.E [0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 3 10 (.L 0) (.S 3 63 (.E [0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 1 24 (.S 2 484 (.S 3 10 (.L 0) (.S 3 63 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 3 10 (.L 0) (.S 3 63 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 3 10 (.L 0) (.S 3 63 (.E [0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,0])))))) (.S 3 6079024 (.S 2 384 (.S 1 28 (.S 0 2552 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 1 6 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 24 (.S 2 100 (.S 0 2532 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.E [0,0,0,0])))) (.S 2 384 (.S 1 28 (.S 3 16380 (.S 0 2552 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])) (.S 1 6 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,4])))) (.S 0 2552 (.S 1 6 (.S 3 2 (.L 0) (.L 0)) (.S 3 2 (.L 0) (.L 0))) (.S 1 6 (.S 3 2 (.L 0) (.L 0)) (.S 3 2 (.L 0) (.L 0))))) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,4]))) (.S 1 24 (.S 2 100 (.S 0 2532 (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 10 (.L 0) (.S 3 63 (.E [0,0,0,0]) (.E [0,0,0,0]))))))) (.E [0,0,0,4])) (.S 0 4294901758 (.E [0,0,0,0]) (.L 4))), (.S 3 34359214078 (.S 3 8589132028 (.S 2 4294504504 (.S 3 6079024 (.S 2 759876 (.S 3 2 (.L 0) (.S 3 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 24 (.S 0 484 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.S 3 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))))) (.S 2 759876 (.S 1 24 (.S 0 484 (.S 3 10 (.L 0) (.S 3 63 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 3 10 (.L 0) (.S 3 63 (.E [0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 3 10 (.L 0) (.S 3 63 (.E [0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 1 24 (.S 0 484 (.S 3 10 (.L 0) (.S 3 63 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 3 10 (.L 0) (.S 3 63 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 3 10 (.L 0) (.S 3 63 (.E [0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,0])))))) (.S 3 6079024 (.S 0 384 (.S 1 28 (.S 2 2552 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 1 6 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 24 (.S 0 100 (.S 2 2532 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.E [0,0,0,0])))) (.S 0 384 (.S 1 28 (.S 3 16380 (.S 2 2552 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])) (.S 1 6 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,1])))) (.S 2 2552 (.S 1 6 (.S 3 2 (.L 0) (.L 0)) (.S 3 2 (.L 0) (.L 0))) (.S 1 6 (.S 3 2 (.L 0) (.L 0)) (.S 3 2 (.L 0) (.L 0))))) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,1]))) (.S 1 24 (.S 0 100 (.S 2 2532 (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 10 (.L 0) (.S 3 63 (.E [0,0,0,0]) (.E [0,0,0,0]))))))) (.E [0,0,0,1])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 4))), (.S 3 34359214078 (.S 0 4294901758 (.S 3 6224478400 (.S 2 3112206368 (.S 0 778059792 (.S 3 2 (.L 0) (.S 3 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 1 24 (.S 3 2 (.L 0) (.S 3 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.S 3 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))))) (.S 0 778059792 (.S 1 24 (.S 3 2 (.L 0) (.S 3 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.S 3 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))) (.S 1 24 (.S 3 2 (.L 0) (.S 3 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 3 2 (.L 0) (.S 3 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))))) (.S 2 3112206368 (.S 0 778059792 (.S 1 24 (.S 3 40 (.L 0) (.S 3 2047 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32]) (.S 3 31 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 3 40 (.L 0) (.S 3 2047 (.E [0,0,0,0,0,0,0,0,32]) (.S 3 31 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))))) (.S 1 24 (.S 3 40 (.L 0) (.S 3 2047 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 31 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 3 40 (.L 0) (.S 3 2047 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 31 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))))) (.S 0 778059792 (.S 1 24 (.S 3 40 (.L 0) (.S 3 2047 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 31 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 3 40 (.L 0) (.S 3 2047 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 31 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))))) (.S 1 24 (.S 3 40 (.L 0) (.S 3 2047 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 3 40 (.L 0) (.S 3 2047 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 31 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))))))) (.S 2 4294901758 (.S 3 6224478400 (.S 2 778059792 (.S 1 24 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 24 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))) (.S 2 778059792 (.S 1 24 (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])) (.S 3 40 (.L 0) (.S 3 2047 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 1 24 (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])) (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,1]))))) (.S 3 6224478400 (.S 1 24 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.L 0))) (.S 1 24 (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 40 (.L 0) (.E [0,0,0,0])))))) (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0))), (.S 1 4294901758 (.S 2 4294504504 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,32]) (.E [0,0,0,0])) (.S 1 1073641500 (.E [0,0,0,0]) (.L 32))) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 3 34356036088 (.S 3 6079024 (.S 1 384 (.S 0 28 (.S 2 384 (.S 3 2 (.L 0) (.L 32)) (.S 3 2 (.L 0) (.L 32))) (.S 3 2 (.L 0) (.L 32))) (.S 2 384 (.S 0 28 (.S 3 2 (.L 0) (.L 32)) (.S 3 2 (.L 0) (.L 32))) (.S 3 2 (.L 0) (.L 32)))) (.S 1 384 (.S 0 28 (.S 3 16380 (.S 2 384 (.S 3 2 (.L 0) (.L 36)) (.S 3 2 (.L 0) (.L 36))) (.S 2 384 (.E [0,0,0,0,0,0,0,0,38]) (.E [0,0,0,0,0,0,0,0,34]))) (.S 3 10 (.L 0) (.L 36))) (.S 2 384 (.S 0 28 (.S 3 16380 (.S 3 2 (.L 0) (.L 36)) (.E [0,0,0,0,0,0,0,0,36])) (.S 3 10 (.L 0) (.L 36))) (.S 0 24 (.S 1 100 (.S 2 100 (.S 3 10 (.L 0) (.L 36)) (.S 3 10 (.L 0) (.L 34))) (.S 2 100 (.S 3 10 (.L 0) (.L 36)) (.S 3 10 (.L 0) (.E [0,0,0,6])))) (.S 3 10 (.L 0) (.E [0,0,0,32])))))) (.L 32)), (.S 3 34359214078 (.S 3 8589132028 (.S 2 4294504504 (.S 3 6079024 (.S 2 759876 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,32])) (.S 0 24 (.S 1 484 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,32]))) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,32])))) (.S 2 759876 (.S 0 24 (.S 1 484 (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34])) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,32]))) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,34]))) (.S 0 24 (.S 1 484 (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,32]))) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,32]))))) (.S 3 6079024 (.S 1 384 (.S 0 28 (.S 2 2552 (.S 3 2 (.L 0) (.L 32)) (.S 0 6 (.S 3 2 (.L 0) (.L 32)) (.S 3 2 (.L 0) (.L 32)))) (.S 3 2 (.L 0) (.L 32))) (.S 0 24 (.S 1 100 (.S 2 2532 (.S 3 2 (.L 0) (.L 32)) (.S 3 2 (.L 0) (.L 32))) (.S 3 2 (.L 0) (.L 32))) (.S 3 2 (.L 0) (.L 32)))) (.S 1 384 (.S 0 28 (.S 3 16380 (.S 2 2552 (.S 3 2 (.L 0) (.L 34)) (.S 0 6 (.S 3 2 (.L 0) (.L 34)) (.S 3 2 (.L 0) (.L 34)))) (.E [0,0,0,0,0,0,0,0,34])) (.S 3 10 (.L 0) (.L 34))) (.S 0 24 (.S 1 100 (.S 2 2532 (.S 3 10 (.L 0) (.L 34)) (.S 3 10 (.L 0) (.L 34))) (.S 3 10 (.L 0) (.E [0,0,0,0,0,0,0,0,32]))) (.S 3 10 (.L 0) (.E [0,0,0,32])))))) (.L 34)) (.L 32)), (.S 3 34359214078 (.S 1 4294901758 (.S 3 6224478400 (.S 2 3112206368 (.S 1 778059792 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 0 24 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])))) (.S 1 778059792 (.S 0 24 (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 0 24 (.S 3 2 (.L 0) (.L 32)) (.S 3 2 (.L 0) (.L 32))))) (.S 2 3112206368 (.S 1 778059792 (.S 0 24 (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])) (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,32]))) (.S 0 24 (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])) (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,32])))) (.S 1 778059792 (.S 0 24 (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])) (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,32]))) (.S 0 24 (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])) (.S 3 40 (.L 0) (.E [0,0,0,0,0,0,0,0,32])))))) (.S 2 4294901758 (.S 3 6224478400 (.S 2 778059792 (.S 0 24 (.S 3 2 (.L 0) (.L 32)) (.S 3 2 (.L 0) (.L 32))) (.S 0 24 (.S 3 2 (.L 0) (.L 32)) (.S 3 2 (.L 0) (.L 32)))) (.S 2 778059792 (.S 0 24 (.S 3 40 (.L 0) (.L 34)) (.S 3 40 (.L 0) (.L 34))) (.S 0 24 (.S 3 40 (.L 0) (.L 32)) (.S 3 40 (.L 0) (.L 32))))) (.S 3 6224478400 (.E [0,0,0,32]) (.E [0,0,0,32])))) (.L 32)), (.S 1 4294901758 (.S 2 4294504504 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,32]) (.E [0,0,0,32])) (.S 1 1073641500 (.E [0,0,0,32]) (.L 32))) (.S 2 4294901758 (.E [32,32,32,32]) (.L 32))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32]) (.E [0,0,0,0,0,0,0,0,32])) (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,32]) (.E [0,0,0,0,0,0,0,0,0]))) (.S 0 1073641500 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,32]) (.L 32)) (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 32)))) (.S 2 4294901758 (.E [32,2,32,32,2,32,32,32,32]) (.L 32))) (.S 1 4294901758 (.S 2 4294901758 (.S 1 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,4,4])) (.S 2 4294901758 (.E [2,2,0,0]) (.L 0)))), (.S 3 34356036088 (.S 0 384 (.S 1 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6])) (.S 2 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6])) (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,32])))) (.S 1 384 (.S 2 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6])) (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,36]))) (.S 2 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,36])) (.S 3 42 (.L 0) (.E [0,0,0,32]))))) (.L 6)), (.S 3 34359214078 (.S 3 8589132028 (.S 0 4294504504 (.S 1 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36])) (.S 2 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36])) (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,32])))) (.S 1 384 (.S 2 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6])) (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,36]))) (.S 2 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,36])) (.S 3 42 (.L 0) (.E [0,0,0,32]))))) (.L 32)) (.L 32)), (.S 3 34359214078 (.S 3 8589132028 (.S 2 4294504504 (.S 0 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3])) (.S 1 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3])) (.S 3 42 (.L 0) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,2]) (.E [0,0,0,0,0,0,0,0,0]))))) (.S 0 384 (.S 1 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2])) (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,2]))) (.S 1 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,2])) (.S 3 42 (.L 0) (.E [0,0,0,2]))))) (.L 3)) (.L 2)), (.S 3 34359214078 (.S 0 4294901758 (.S 3 8589132028 (.S 2 4294504504 (.S 0 1073641500 (.S 3 42 (.L 0) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32]))) (.S 1 448 (.S 3 42 (.L 0) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 3 42 (.L 0) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,2]) (.E [0,0,0,0,0,0,0,0,0]))))) (.S 0 1073641500 (.S 1 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])) (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,32]))) (.S 1 448 (.S 2 4094 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])) (.S 1 6 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])) (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,4])))) (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,32]))))) (.L 34)) (.S 2 4294901758 (.S 3 8589132028 (.S 2 1073641500 (.S 1 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3])) (.S 3 42 (.L 0) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,2]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 1 448 (.S 1 6 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2])) (.S 0 2 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2])) (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,2])))) (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,1])))) (.L 34)) (.S 3 8589132028 (.S 1 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,4])) (.S 3 42 (.L 0) (.E [0,0,0,4]))) (.L 4)))) (.L 32)), (.S 3 34359214078 (.S 1 4294901758 (.S 3 8589132028 (.S 2 4294504504 (.S 1 1073641500 (.S 3 42 (.L 0) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32]))) (.S 0 448 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])) (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,32])))) (.S 1 1073641500 (.S 0 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])) (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,32]))) (.S 0 448 (.S 2 4094 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])) (.S 0 6 (.S 3 42 (.L 0) (.L 32)) (.S 3 42 (.L 0) (.L 32)))) (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,32]))))) (.L 32)) (.S 2 4294901758 (.S 3 8589132028 (.S 2 1073641500 (.S 0 384 (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3])) (.S 3 42 (.L 0) (.E [0,0,0,0,0,0,0,0,32]))) (.S 0 448 (.S 0 6 (.S 3 42 (.L 0) (.L 32)) (.S 1 2 (.S 3 42 (.L 0) (.L 32)) (.S 3 42 (.L 0) (.L 32)))) (.S 3 42 (.L 0) (.L 32)))) (.L 32)) (.S 3 8589132028 (.S 0 384 (.S 3 42 (.L 0) (.L 32)) (.S 3 42 (.L 0) (.L 32))) (.L 4)))) (.L 32)), (.S 3 34359214078 (.S 0 4294901758 (.S 1 4294901758 (.S 3 168 (.L 0) (.S 3 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32]))) (.S 2 4294901758 (.S 3 168 (.L 0) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])) (.S 3 168 (.L 0) (.L 32)))) (.S 1 4294901758 (.S 2 4294901758 (.S 3 168 (.L 0) (.S 3 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32]))) (.S 3 168 (.L 0) (.E [0,0,0,0,0,0,0,0,5]))) (.S 2 4294901758 (.S 3 168 (.L 0) (.E [0,0,0,0,0,0,0,0,3])) (.S 3 168 (.L 0) (.L 32))))) (.L 32))] = true := by decide +kernel
theorem partI2_170_h23_d0_23_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 23 0 23 [(.S 0 4294901758 (.E [16,0,16,0]) (.L 16)), (.S 0 4294901758 (.E [0,16,0,16]) (.L 16)), (.S 0 4294901758 (.E [16,16,16,16]) (.L 16)), (.S 0 4294901758 (.E [20,20,20,20]) (.L 16)), (.S 1 4294901758 (.E [16,16,16,16]) (.L 16)), (.S 1 4294901758 (.E [16,0,16,16]) (.L 16)), (.S 1 4294901758 (.E [16,16,0,16]) (.L 16)), (.S 1 4294901758 (.E [17,17,17,17]) (.L 16)), (.S 0 4294901758 (.E [16,0,16,16]) (.L 16)), (.S 0 4294901758 (.E [16,0,16,16]) (.L 16)), (.S 0 4294901758 (.E [16,0,16,16]) (.L 16)), (.S 0 4294901758 (.E [16,0,16,16]) (.L 16)), (.S 0 4294901758 (.E [16,0,16,16]) (.L 16)), (.S 0 4294901758 (.E [0,0,16,16]) (.L 1)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,16,0,0,0,0]) (.L 18)) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,16,0,0,0,0]) (.L 16)) (.L 17)), (.S 0 4294901758 (.E [0,0,16,16]) (.L 1)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,16,0,0,0,0]) (.L 16)) (.L 17)), (.S 0 4294901758 (.E [0,0,16,16]) (.L 1)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,16]) (.L 2)) (.L 17)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,16]) (.E [0,0,0,16])) (.S 1 4294901758 (.E [0,0,0,16]) (.L 16))), (.S 0 4294901758 (.E [0,0,16,16]) (.L 1)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,16]) (.L 18)) (.L 17)), (.S 0 4294901758 (.E [16,0,16,16]) (.L 16)), (.S 0 4294901758 (.E [0,0,16,16]) (.L 17)), (.S 0 4294901758 (.E [0,0,16,16]) (.L 17)), (.S 0 4294901758 (.E [0,0,16,16]) (.L 16)), (.S 0 4294901758 (.E [16,16,16,16]) (.L 16)), (.S 0 4294901758 (.S 1 4294901758 (.E [16,16,16,16,16,16,16,16,16]) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,16]) (.L 16))), (.S 0 4294901758 (.S 1 4294901758 (.E [16,16,16,16,16,16,16,16,16]) (.E [0,0,0,16])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 16))), (.S 0 4294901758 (.S 1 4294901758 (.E [16,16,16,16,16,16,16,16,16]) (.E [0,0,0,16])) (.S 1 4294901758 (.E [0,0,0,16]) (.L 16))), (.S 0 4294901758 (.S 1 4294901758 (.E [16,16,16,16,16,16,16,16,16]) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 16))), (.S 0 4294901758 (.S 1 4294901758 (.E [16,16,16,16,16,16,16,16,16]) (.E [16,16,16,16])) (.S 1 4294901758 (.E [16,16,16,16]) (.L 16))), (.S 0 4294901758 (.S 4 4294504504 (.E [0,0,0,4]) (.L 4)) (.S 4 4294901758 (.E [0,0,0,4]) (.L 0))), (.S 1 4294901758 (.S 4 4294504504 (.E [0,0,0,5]) (.L 5)) (.S 4 4294901758 (.E [0,0,0,6]) (.L 0))), (.S 0 4294901758 (.E [4,0,4,4]) (.L 5)), (.S 0 4294901758 (.E [4,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [4,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [4,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [4,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 1)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,4,0,0,0,0]) (.L 6)) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,4,0,0,0,0]) (.L 4)) (.L 5)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 1)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,4,0,0,0,0]) (.L 4)) (.L 5)), (.S 0 4294901758 (.E [4,4,4,4]) (.L 1)), (.S 0 4294901758 (.S 1 4294901758 (.E [4,4,4,4,4,4,4,4,4]) (.L 2)) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.E [4,4,4,4]) (.L 5)), (.S 0 4294901758 (.E [4,4,4,4]) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.E [4,4,4,4,4,4,4,4,4]) (.E [0,0,0,4])) (.S 1 4294901758 (.E [0,0,0,4]) (.L 0))), (.S 0 4294901758 (.E [4,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 5)), (.S 0 4294901758 (.E [4,4,4,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 5)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 5)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,4]) (.L 6)) (.L 5)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,4]) (.L 6)) (.L 5)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 5)), (.S 0 4294901758 (.S 1 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.S 0 759876 (.S 1 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.S 3 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.S 4 63 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])))) (.S 4 759876 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.S 3 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])))) (.S 1 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.S 3 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]))) (.S 4 759876 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])))) (.S 0 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,4])) (.E [0,0,0,0,0,0,0,0,4]))) (.S 1 1073641500 (.S 1 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,4])) (.E [0,0,0,0,0,0,0,0,4])) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,4])) (.S 4 4294901758 (.S 0 1073641500 (.S 4 1073641500 (.E [0,0,0,0,0,0,0,0,6]) (.L 6)) (.E [0,0,0,0,0,0,0,0,4])) (.L 16))) (.S 1 4294901758 (.S 4 4294901758 (.S 1 1073641500 (.S 4 1073641500 (.E [0,0,0,0,0,0,0,0,5]) (.L 5)) (.E [0,0,0,0,0,0,0,0,4])) (.L 16)) (.S 4 4294901758 (.E [0,0,0,4]) (.L 0)))), (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 2 4294901758 (.S 4 4294504504 (.E [0,0,0,2]) (.L 2)) (.S 4 4294901758 (.E [0,0,0,2]) (.L 0))), (.S 0 4294901758 (.E [0,0,0,0]) (.L 2)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 2)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 2)), (.S 0 4294901758 (.E [0,0,0,2]) (.L 0)), (.S 0 4294901758 (.E [0,2,2,2]) (.L 2)), (.S 0 4294901758 (.E [0,0,0,2]) (.L 2)), (.S 0 4294901758 (.E [0,0,0,2]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,2]) (.L 2)), (.S 0 4294901758 (.E [0,0,0,2]) (.L 2)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.L 2)), (.S 0 4294901758 (.E [0,0,0,2]) (.L 2)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 2)), (.S 0 4294901758 (.E [0,0,0,2]) (.L 2)), (.S 0 4294901758 (.E [0,0,0,2]) (.L 2)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,2]) (.L 2)), (.S 0 4294901758 (.E [0,0,0,2]) (.L 2)), (.S 0 4294901758 (.E [0,0,0,2]) (.L 2)), (.S 0 4294901758 (.E [0,0,0,2]) (.L 2)), (.S 0 4294901758 (.S 2 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.S 0 759876 (.S 2 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2])) (.S 4 759876 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 2 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2]))) (.E [0,0,0,0,0,0,0,0,2])) (.E [0,0,0,0,0,0,0,0,2])) (.E [0,0,0,0,0,0,0,0,0])) (.S 4 4294901758 (.E [0,0,0,0,0,0,0,0,2]) (.L 0))) (.S 2 4294901758 (.S 4 4294901758 (.E [0,0,0,0,0,0,0,0,2]) (.L 0)) (.S 4 4294901758 (.E [0,0,0,0]) (.L 0)))), (.S 1 4294901758 (.E [1,1,1,1]) (.L 3)), (.S 1 4294901758 (.E [1,1,1,1]) (.L 2)), (.S 1 4294901758 (.S 2 4294901758 (.E [1,1,1,1,1,1,1,1,1]) (.L 4)) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 1 4294901758 (.E [1,1,1,1]) (.L 2)), (.S 1 4294901758 (.S 2 4294901758 (.E [1,1,1,1,1,1,1,1,1]) (.E [0,0,0,4])) (.S 2 4294901758 (.E [0,0,0,2]) (.L 0))), (.S 1 4294901758 (.E [1,0,1,1]) (.L 1)), (.S 1 4294901758 (.E [1,0,1,1]) (.L 3)), (.S 1 4294901758 (.E [1,0,1,1]) (.L 1)), (.S 1 4294901758 (.E [1,0,1,1]) (.L 1)), (.S 1 4294901758 (.E [1,0,1,1]) (.L 1)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,1,0,0,0,0]) (.L 1)) (.L 3)), (.S 1 4294901758 (.E [0,0,1,1]) (.L 2)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,1,0,0,0,0]) (.L 5)) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 1 4294901758 (.E [0,0,1,1]) (.L 2)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,1,0,0,0,0]) (.L 1)) (.L 3)), (.S 1 4294901758 (.E [1,1,1,1]) (.L 1)), (.S 1 4294901758 (.E [1,0,1,1]) (.L 1)), (.S 1 4294901758 (.E [0,0,1,1]) (.L 3)), (.S 1 4294901758 (.E [0,0,1,1]) (.L 1)), (.S 1 4294901758 (.E [0,0,1,1]) (.L 3)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,1]) (.L 5)) (.L 3)), (.S 1 4294901758 (.E [0,0,1,1]) (.L 3)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,1]) (.L 5)) (.L 3)), (.S 1 4294901758 (.E [0,0,1,1]) (.L 3)), (.S 1 4294901758 (.S 2 4294901758 (.S 4 4294504504 (.S 1 1073641500 (.S 2 1073641500 (.S 1 759876 (.S 2 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.S 3 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.S 4 63 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])))) (.S 4 759876 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.S 3 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])))) (.S 2 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.S 3 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]))) (.S 4 759876 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])))) (.S 1 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,1])) (.E [0,0,0,0,0,0,0,0,1]))) (.S 2 1073641500 (.S 2 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,1])) (.E [0,0,0,0,0,0,0,0,1])) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,1])) (.S 4 4294901758 (.S 1 1073641500 (.S 4 1073641500 (.E [0,0,0,0,0,0,0,0,5]) (.L 5)) (.E [0,0,0,0,0,0,0,0,1])) (.L 16))) (.S 2 4294901758 (.S 4 4294901758 (.S 2 1073641500 (.S 4 1073641500 (.E [0,0,0,0,0,0,0,0,3]) (.L 3)) (.E [0,0,0,0,0,0,0,0,1])) (.L 16)) (.S 4 4294901758 (.E [0,0,0,4]) (.L 0))))] = true := by decide +kernel
theorem partI2_31_ok : checkPartI2Cert [2, 4, 8] [(.S 0 3112206368 (.E [0,0,0,0]) (.L 0)), (.S 1 3112206368 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.S 0 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.S 0 759876 (.S 2 3 (.E [0,0,0,0]) (.S 1 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.E [0,0,0,0])) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.S 1 759876 (.S 2 3 (.E [0,0,0,0]) (.S 0 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.E [0,0,0,0])) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.S 1 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 3112206368 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.S 0 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.S 0 759876 (.S 1 3 (.E [0,0,0,0]) (.S 2 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.E [0,0,0,0])) (.L 0)), (.S 2 4294504504 (.S 2 759876 (.S 1 3 (.E [0,0,0,0]) (.S 0 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.E [0,0,0,0])) (.L 0)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.S 2 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.S 1 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.S 1 759876 (.S 0 3 (.E [0,0,0,0]) (.S 2 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.E [0,0,0,0])) (.L 0)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.S 2 759876 (.S 0 3 (.E [0,0,0,0]) (.S 1 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.E [0,0,0,0])) (.L 0)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.S 2 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 384 (.L 1) (.S 1 384 (.L 2) (.S 2 384 (.L 4) (.L 0)))), (.S 0 384 (.E [0,0,0,0]) (.L 2)), (.S 0 384 (.E [0,0,0,0]) (.L 4)), (.S 0 384 (.L 1) (.S 1 384 (.L 4) (.L 0))), (.S 0 384 (.E [0,0,0,0]) (.S 1 384 (.L 2) (.S 2 384 (.L 4) (.L 0)))), (.S 0 384 (.E [0,0,0,0]) (.L 4)), (.S 0 384 (.L 1) (.S 1 384 (.L 2) (.L 0))), (.S 0 384 (.E [0,0,0,0]) (.L 2)), (.S 0 384 (.E [0,0,0,0]) (.S 1 384 (.E [0,0,0,0]) (.S 2 384 (.L 4) (.L 0)))), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,32]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,32]) (.L 1))] = true := by decide +kernel
theorem partI2_145_ok : checkPartI2Cert [1, 2, 4] [(.S 0 3112206368 (.E [0,0,0,0]) (.L 0)), (.S 1 3112206368 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.S 0 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.S 0 759876 (.S 2 3 (.E [0,0,0,0]) (.S 1 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.E [0,0,0,0])) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.S 1 759876 (.S 2 3 (.E [0,0,0,0]) (.S 0 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.E [0,0,0,0])) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.S 1 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 3112206368 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.S 0 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.S 0 759876 (.S 1 3 (.E [0,0,0,0]) (.S 2 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.E [0,0,0,0])) (.L 0)), (.S 2 4294504504 (.S 2 759876 (.S 1 3 (.E [0,0,0,0]) (.S 0 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.E [0,0,0,0])) (.L 0)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.S 2 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.S 2 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.S 1 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.S 1 759876 (.S 0 3 (.E [0,0,0,0]) (.S 2 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.E [0,0,0,0])) (.L 0)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.S 2 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 2 4294504504 (.S 2 759876 (.S 0 3 (.E [0,0,0,0]) (.S 1 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.E [0,0,0,0])) (.L 0)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.S 2 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 0 384 (.L 1) (.S 1 384 (.L 2) (.S 2 384 (.L 4) (.L 0)))), (.S 0 384 (.E [0,0,0,0]) (.L 2)), (.S 0 384 (.E [0,0,0,0]) (.L 4)), (.S 0 384 (.L 1) (.S 1 384 (.L 4) (.L 0))), (.S 0 384 (.E [0,0,0,0]) (.S 1 384 (.L 2) (.S 2 384 (.L 4) (.L 0)))), (.S 0 384 (.E [0,0,0,0]) (.L 4)), (.S 0 384 (.L 1) (.S 1 384 (.L 2) (.L 0))), (.S 0 384 (.E [0,0,0,0]) (.L 2)), (.S 0 384 (.E [0,0,0,0]) (.S 1 384 (.E [0,0,0,0]) (.S 2 384 (.L 4) (.L 0)))), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0))] = true := by decide +kernel
theorem partI2_116_ok : checkPartI2Cert [29, 2] [(.S 0 49795302144 (.S 0 2 (.L 0) (.S 0 15 (.L 0) (.E [0,0,0,0]))) (.S 1 24 (.S 0 168 (.L 0) (.S 0 4095 (.S 0 63 (.S 0 7 (.L 0) (.L 0)) (.L 0)) (.L 0))) (.S 0 168 (.L 0) (.S 0 4095 (.S 0 63 (.S 0 7 (.L 0) (.L 0)) (.L 0)) (.L 0))))), (.S 0 68712072176 (.S 0 42 (.L 0) (.S 0 1023 (.L 0) (.S 0 31 (.L 0) (.S 0 3 (.L 0) (.S 0 1 (.L 0) (.S 0 1 (.L 0) (.L 2))))))) (.S 1 384 (.S 0 8 (.L 0) (.L 2)) (.S 0 8 (.L 0) (.S 0 63 (.L 0) (.L 0))))), (.S 1 4294504504 (.S 0 15 (.L 1) (.S 0 3 (.L 1) (.S 0 1 (.L 0) (.S 0 1 (.L 1) (.L 0))))) (.S 0 384 (.S 0 1 (.L 1) (.L 0)) (.L 1))), (.S 0 68718428158 (.S 0 340 (.L 0) (.S 0 32767 (.S 0 127 (.S 0 7 (.E [0,0,0,0]) (.S 0 3 (.L 0) (.L 0))) (.E [0,0,0,0])) (.S 0 127 (.L 0) (.S 0 15 (.L 0) (.S 0 3 (.L 0) (.S 0 1 (.L 0) (.L 1))))))) (.L 0))] = true := by decide +kernel
theorem partI2_143_ok : checkPartI2Cert [1, 6, 24] [(.S 2 34356036088 (.S 2 6079024 (.S 2 2 (.L 0) (.L 0)) (.S 1 24 (.S 0 484 (.S 2 10 (.L 0) (.L 1)) (.S 2 10 (.L 0) (.L 1))) (.S 2 10 (.L 0) (.L 1)))) (.L 0)), (.S 2 34359214078 (.S 2 6224478400 (.S 0 3112206368 (.S 2 2 (.L 0) (.L 0)) (.S 1 24 (.S 2 2 (.L 0) (.L 0)) (.S 2 2 (.L 0) (.L 0)))) (.S 0 3112206368 (.S 1 24 (.S 2 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 40 (.L 0) (.E [0,0,0,0]))) (.S 1 24 (.S 2 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 40 (.L 0) (.E [0,0,0,0]))))) (.L 0))] = true := by decide +kernel
theorem partI2_93_ok : checkPartI2Cert [3, 4, 8, 16] [(.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 2)) (.L 1)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.L 1))] = true := by decide +kernel
theorem partI2_159_ok : checkPartI2Cert [1, 10, 4, 16] [(.S 2 4294901758 (.E [0,0,0,1]) (.L 4)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)))] = true := by decide +kernel
theorem partI2_87_ok : checkPartI2Cert [3, 28] [(.S 1 24897651072 (.S 1 2 (.L 0) (.E [0,0,0,0])) (.S 0 24 (.S 1 80 (.L 0) (.L 0)) (.S 1 80 (.L 0) (.L 0))))] = true := by decide +kernel
theorem partI2_146_ok : checkPartI2Cert [17, 2, 4] [(.S 0 4294901758 (.E [0,0,0,0]) (.L 0))] = true := by decide +kernel
theorem partI2_105_ok : checkPartI2Cert [1, 10, 16] [] = true := by decide +kernel
theorem partI2_156_ok : checkPartI2Cert [17, 10, 4] [] = true := by decide +kernel
theorem partI2_88_ok : checkPartI2Cert [3, 12, 16] [] = true := by decide +kernel
theorem partI2_141_ok : checkPartI2Cert [17, 6, 8] [] = true := by decide +kernel
theorem partI2_18_ok : checkPartI2Cert [6, 8, 16] [] = true := by decide +kernel
theorem partI2_123_ok : checkPartI2Cert [5, 2, 8] [] = true := by decide +kernel
theorem partI2_137_ok : checkPartI2Cert [17, 14] [] = true := by decide +kernel
theorem partI2_83_ok : checkPartI2Cert [11, 20] [] = true := by decide +kernel
theorem partI2_115_ok : checkPartI2Cert [13, 2] [] = true := by decide +kernel
theorem partI2_136_ok : checkPartI2Cert [1, 14] [] = true := by decide +kernel
theorem partI2_20_ok : checkPartI2Cert [18, 4] [] = true := by decide +kernel
theorem partI2_42_ok : checkPartI2Cert [5, 16] [] = true := by decide +kernel
theorem partI2_68_ok : checkPartI2Cert [19, 8] [] = true := by decide +kernel
theorem partI2_81_ok : checkPartI2Cert [11, 4] [] = true := by decide +kernel
theorem partI2_128_ok : checkPartI2Cert [1, 6] [] = true := by decide +kernel
theorem partI2_48_ok : checkPartI2Cert [1, 4] [] = true := by decide +kernel
theorem partI2_9_ok : checkPartI2Cert [2, 8] [] = true := by decide +kernel

end Koala6976.Band2351.RescueTables

end

-- merged module: Band2351_CaseI2_3
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Koala6976.Band2351.RescueTables
open B2351

theorem partI2_64_h15_d13_16_ok : checkPartI2CertRangeD [1, 4, 8, 16] 15 13 16 [(.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.E [2,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.E [0,0,2,2]) (.L 2)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 2)) (.L 2)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 2)) (.L 2)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.L 1)), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 4))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.E [0,0,0,2]) (.L 2)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 2)) (.L 2)), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 2)) (.L 2)), (.S 0 4294901758 (.E [0,0,0,2]) (.L 2)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,2]) (.L 2)) (.L 2)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 2)) (.L 2)), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2]) (.S 3 31 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))) (.S 1 448 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 2 1073641500 (.S 1 448 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,2]))) (.E [0,0,0,0,0,0,0,0,2])) (.S 3 4294901758 (.S 0 1073641500 (.S 3 1073641500 (.S 1 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2]) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.L 2)) (.S 3 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 0))) (.L 2))) (.S 2 4294901758 (.S 3 4294901758 (.S 2 1073641500 (.S 3 1073641500 (.S 1 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2]) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.L 2)) (.S 3 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 0))) (.L 2)) (.S 3 4294901758 (.S 3 1073641500 (.E [0,0,0,0]) (.L 0)) (.L 0)))), (.S 1 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 1 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 4))), (.S 1 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.L 2)), (.S 1 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 1 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 1 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 1 4294901758 (.E [1,0,1,1]) (.L 1)), (.S 1 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 1 1073641500 (.E [1,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 1)) (.L 1)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 1)) (.L 1)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,1,0,0,0,0]) (.L 1)) (.L 1)), (.S 1 4294901758 (.E [0,0,0,1]) (.L 1)), (.S 1 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 1 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 1)) (.L 1)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,1]) (.L 1)) (.L 1)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.L 1)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 1)) (.L 1)), (.S 1 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 1 1073641500 (.S 2 1073641500 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.S 3 31 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))) (.S 0 448 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 2 1073641500 (.S 0 448 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,1]))) (.E [0,0,0,0,0,0,0,0,1])) (.S 3 4294901758 (.S 1 1073641500 (.S 3 1073641500 (.S 0 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.L 1)) (.S 3 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 0))) (.L 1))) (.S 2 4294901758 (.S 3 4294901758 (.S 2 1073641500 (.S 3 1073641500 (.S 0 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.L 1)) (.S 3 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 0))) (.L 1)) (.S 3 4294901758 (.S 3 1073641500 (.E [0,0,0,0]) (.L 0)) (.L 0)))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 65535 (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 1 32767 (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 255 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 2 32767 (.S 3 255 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 3 255 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))))) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4))) (.S 1 4294901758 (.E [0,0,0,0]) (.L 1))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 65535 (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 0 32767 (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 255 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 2 32767 (.S 3 255 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.S 1 4294901758 (.E [0,0,0,0]) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4))) (.S 1 4294901758 (.E [0,0,0,0]) (.L 1))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4))) (.S 1 4294901758 (.E [0,0,0,0]) (.L 1))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 2))) (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 1)) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 2))) (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 65535 (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 1 32767 (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 255 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 0 32767 (.S 3 255 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 3 255 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))))) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 2))) (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,1]) (.L 4)) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,2]) (.L 4))) (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,4])) (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4))) (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.S 3 65535 (.S 3 255 (.S 1 32767 (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))))) (.S 0 32767 (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))))) (.S 2 32767 (.S 1 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))) (.S 1 127 (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 1 15 (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 3 (.S 1 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.S 1 3 (.S 1 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))) (.S 2 127 (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 2 15 (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.S 0 3 (.S 0 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.S 0 3 (.S 0 1 (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))))))) (.S 1 32767 (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 0 32767 (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))))))))))) (.S 3 255 (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 15 (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.S 0 3 (.S 0 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))))))))) (.S 3 15 (.S 1 32767 (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))))) (.S 0 32767 (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))))) (.S 2 32767 (.S 1 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))) (.S 1 127 (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 1 15 (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 3 (.S 1 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.S 1 3 (.S 1 1 (.S 3 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))) (.S 2 127 (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 2 15 (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.S 3 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.S 3 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 3 (.S 0 1 (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))))))) (.S 3 3 (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 15 (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.S 0 3 (.S 0 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))))))))) (.S 3 1 (.S 1 32767 (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))))) (.S 0 32767 (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))))) (.S 2 32767 (.S 1 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))) (.S 1 127 (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 1 15 (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 3 (.S 1 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.S 1 3 (.S 1 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.S 0 3 (.S 0 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8])))))) (.S 3 4294901758 (.S 3 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.S 3 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.L 8)))))) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 4294901758 (.S 3 4294901758 (.S 3 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2]) (.S 3 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.L 8)))))) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 4294901758 (.S 3 32767 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.L 0)))) (.S 1 4294901758 (.S 2 4294901758 (.S 3 4294901758 (.S 3 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.S 3 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.L 8)))))) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 4294901758 (.S 3 32767 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.L 4))) (.S 2 4294901758 (.S 3 4294901758 (.S 3 32767 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.L 0)) (.S 3 4294901758 (.E [0,0,0,0]) (.L 0)))))] = true := by decide +kernel
theorem partI2_35_ok : checkPartI2Cert [2, 4, 8, 16] [(.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 2 3112206368 (.S 1 778059792 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.E [0,0,0,0])) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 2 3112206368 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 2 3112206368 (.S 1 778059792 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.E [0,0,0,0])) (.L 0)), (.S 1 4294901758 (.S 2 3112206368 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,32]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,32]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 1)), (.S 3 4294504504 (.S 3 759876 (.L 0) (.L 0)) (.L 0)), (.S 1 4294901758 (.S 3 3112206368 (.E [0,0,0,0]) (.E [0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 1 4294901758 (.S 3 4294504504 (.E [0,0,0,0]) (.L 0)) (.S 3 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 3 4294504504 (.S 3 759876 (.L 0) (.L 0)) (.L 0)), (.S 2 4294901758 (.S 3 3112206368 (.E [0,0,0,0]) (.E [0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 2 4294504504 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0)) (.L 0)), (.S 1 4294901758 (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 2 4294504504 (.S 1 1073641500 (.S 1 759876 (.S 2 759876 (.S 0 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 3 4294504504 (.S 3 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 3 4294504504 (.S 1 1073641500 (.S 1 759876 (.S 3 759876 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 24 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 63 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 3 759876 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 759876 (.E [0,0,0,0]) (.E [0,0,0,0]))) (.L 0)) (.S 3 4294901758 (.S 3 1073641500 (.E [0,0,0,0]) (.L 0)) (.L 0))), (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 2 4294901758 (.S 3 4294504504 (.S 2 1073641500 (.S 2 759876 (.S 3 759876 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 24 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 63 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 3 759876 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.S 3 759876 (.E [0,0,0,0]) (.E [0,0,0,0]))) (.L 0)) (.S 3 4294901758 (.S 3 1073641500 (.E [0,0,0,0]) (.L 0)) (.L 0))), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0)), (.S 1 4294901758 (.S 2 4294901758 (.S 3 3112206368 (.S 1 778059792 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.L 0)) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 2 4294901758 (.S 3 3112206368 (.S 1 778059792 (.S 2 778059792 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.L 0)) (.L 0)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0)), (.S 1 4294901758 (.S 2 4294901758 (.S 3 3112206368 (.S 1 778059792 (.S 2 778059792 (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))) (.S 0 24 (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 2 778059792 (.S 0 24 (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 778059792 (.S 2 778059792 (.S 0 24 (.S 3 4095 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 63 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 7 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))) (.S 3 4095 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 63 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 4 (.S 3 7 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 3 7 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))))))) (.S 0 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 4095 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 63 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 4 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))))) (.S 2 778059792 (.S 0 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 4095 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 63 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 4 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))))) (.S 0 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 4095 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 63 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 4 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))))))) (.S 3 4294901758 (.S 1 778059792 (.S 3 778059792 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 778059792 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.L 0))) (.S 2 4294901758 (.S 3 4294901758 (.S 2 778059792 (.S 3 778059792 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 778059792 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.L 0)) (.S 3 4294901758 (.E [0,0,0,0]) (.L 0)))), (.S 0 4294901758 (.E [8,8,8,8]) (.L 8)), (.S 1 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 1 4294901758 (.E [40,40,40,40]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,8,8]) (.L 8)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,8,0,0,0,0]) (.L 8)) (.L 8)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,8]) (.L 8)) (.L 8)), (.S 0 4294901758 (.S 1 4294901758 (.E [8,8,8,8,8,8,8,8,8]) (.L 8)) (.L 8)), (.S 3 4294504504 (.E [0,0,0,0]) (.L 4)), (.S 0 4294901758 (.S 3 4294504504 (.E [0,0,0,0]) (.L 4)) (.L 4)), (.S 1 4294901758 (.E [4,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 3 4294504504 (.E [0,0,0,4]) (.L 36)) (.S 3 4294901758 (.E [0,0,0,36]) (.L 0))), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.S 3 4294504504 (.E [0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,4])) (.S 1 4294901758 (.E [0,0,0,4]) (.L 4))), (.S 2 4294901758 (.S 3 4294504504 (.E [0,0,0,2]) (.L 34)) (.L 34)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,32]) (.L 36)) (.L 34)), (.S 1 4294901758 (.E [0,0,0,32]) (.L 1)), (.S 1 4294901758 (.E [0,0,0,33]) (.L 32)), (.S 1 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.E [0,0,0,0,0,0,0,0,33]) (.L 33)) (.E [0,0,0,33])) (.S 2 4294901758 (.E [0,0,0,33]) (.L 36))), (.S 0 4294901758 (.E [0,0,0,0]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,32]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,32]) (.L 32)), (.S 0 4294901758 (.E [0,0,0,32]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,32]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,32]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,32]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,32]) (.L 32)), (.S 0 4294901758 (.E [0,0,0,32]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,32]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,32]) (.L 1)), (.S 0 4294901758 (.E [0,0,0,32]) (.L 1)), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32]) (.E [0,0,0,0,0,0,0,0,32])) (.E [0,0,0,34])) (.S 1 4294901758 (.E [0,0,0,33]) (.L 34)))] = true := by decide +kernel
theorem partI2_165_ok : checkPartI2Cert [1, 2, 4, 8] [(.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0)), (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [8,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 0)), (.S 0 4294901758 (.E [4,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [4,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 2 4294901758 (.E [1,0,0,0]) (.L 0)), (.S 2 4294901758 (.E [0,0,0,1]) (.L 0)), (.S 2 4294901758 (.E [1,0,0,0]) (.L 0)), (.S 2 4294901758 (.E [0,0,0,1]) (.L 4)), (.S 0 4294901758 (.S 2 4294901758 (.S 3 3112206368 (.S 0 778059792 (.S 2 778059792 (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 1 24 (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 778059792 (.S 1 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 1 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))))) (.S 0 778059792 (.S 2 778059792 (.S 1 24 (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 778059792 (.S 1 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0])))) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.L 1)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.L 1)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.L 1)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.S 3 3112206368 (.S 0 778059792 (.S 2 778059792 (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 1 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))))) (.S 2 778059792 (.S 1 24 (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.S 1 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))))) (.S 0 778059792 (.S 2 778059792 (.S 1 24 (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.S 1 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 2 778059792 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.S 3 3112206368 (.S 0 778059792 (.S 2 778059792 (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 1 24 (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 778059792 (.S 1 24 (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0]))) (.S 0 778059792 (.S 2 778059792 (.S 1 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 4095 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 1 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 4095 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))))) (.S 2 778059792 (.S 1 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 4095 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.E [0,0,0,0,0,0,0,0,0])))) (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0))) (.S 2 4294901758 (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 4))), (.S 1 4294901758 (.E [32,0,0,0]) (.L 2)), (.S 1 4294901758 (.E [0,0,0,32]) (.L 32)), (.S 1 4294901758 (.E [0,0,0,32]) (.L 32)), (.S 0 4294901758 (.E [8,0,8,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,8,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,8,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,8,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,8,8]) (.L 8)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,8,0,0,0,0]) (.L 8)) (.L 9)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,8,0,0,0,0]) (.L 8)) (.L 8)), (.S 0 4294901758 (.E [0,0,8,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,8,8]) (.L 8)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,8]) (.L 8)) (.L 8)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,8]) (.L 10)) (.L 9)), (.S 0 4294901758 (.E [0,0,8,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,8,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,8,8]) (.L 9)), (.S 0 4294901758 (.E [8,0,8,8]) (.L 9)), (.S 0 4294901758 (.E [8,8,8,8]) (.L 8)), (.S 0 4294901758 (.E [4,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [4,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [4,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [4,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,4,0,0,0,0]) (.L 4)) (.L 5)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,4,0,0,0,0]) (.L 4)) (.L 4)), (.S 0 4294901758 (.E [4,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [4,0,4,4]) (.L 5)), (.S 0 4294901758 (.E [4,4,4,4]) (.L 4)), (.S 0 4294901758 (.E [4,0,4,4]) (.L 5)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,4]) (.L 4)) (.L 4)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,4]) (.L 6)) (.L 5)), (.S 1 4294901758 (.E [1,0,1,1]) (.L 2)), (.S 1 4294901758 (.E [0,0,1,32]) (.L 32)), (.S 1 4294901758 (.E [0,0,1,32]) (.L 32)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,32,0,32,32,32]) (.L 32)) (.S 1 4294901758 (.E [0,0,0,1]) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,32,32,32]) (.L 32)) (.S 1 4294901758 (.E [0,0,0,32]) (.L 32))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,32,32,32]) (.L 32)) (.S 1 4294901758 (.E [0,0,0,32]) (.L 32)))] = true := by decide +kernel
theorem partI2_92_ok : checkPartI2Cert [3, 4, 24] [(.S 2 34356036088 (.S 2 6079024 (.S 2 2 (.L 0) (.L 0)) (.S 0 24 (.S 1 484 (.S 2 10 (.L 0) (.L 0)) (.S 2 10 (.L 0) (.L 0))) (.S 2 10 (.L 0) (.L 0)))) (.L 0)), (.S 2 34359214078 (.S 2 6224478400 (.S 1 3112206368 (.S 2 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 0 24 (.S 2 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 2 (.L 0) (.L 0)))) (.S 1 3112206368 (.S 0 24 (.S 2 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 40 (.L 0) (.E [0,0,0,0]))) (.S 0 24 (.S 2 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 40 (.L 0) (.E [0,0,0,0]))))) (.L 0)), (.S 2 34359214078 (.S 0 4294901758 (.S 2 168 (.L 0) (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 4294901758 (.S 2 168 (.L 0) (.L 1)) (.E [0,0,0,0]))) (.L 0))] = true := by decide +kernel
theorem partI2_3_ok : checkPartI2Cert [4, 8] [(.S 0 4294901758 (.S 0 32767 (.E [0,0,0,0]) (.S 1 65535 (.E [0,0,0,0]) (.S 0 127 (.L 0) (.S 1 255 (.L 0) (.S 0 15 (.L 0) (.S 1 15 (.E [0,0,0,0]) (.S 0 3 (.E [0,0,0,0]) (.E [0,0,0,0])))))))) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 1 65535 (.E [0,0,0,0]) (.S 0 32767 (.E [0,0,0,0]) (.S 1 255 (.L 0) (.S 0 127 (.L 0) (.S 0 15 (.E [0,0,0,0]) (.S 1 15 (.L 0) (.S 0 3 (.E [0,0,0,0]) (.E [0,0,0,0])))))))) (.L 0))] = true := by decide +kernel
theorem partI2_12_ok : checkPartI2Cert [2, 8, 16] [(.S 0 3112206368 (.E [0,0,0,0]) (.L 0)), (.S 0 3112206368 (.E [0,0,0,0]) (.L 4)), (.S 1 3112206368 (.E [0,0,0,0]) (.L 0)), (.S 1 3112206368 (.E [0,0,0,0]) (.L 4)), (.S 0 384 (.L 1) (.L 0)), (.S 0 384 (.E [0,0,0,0]) (.L 0)), (.S 0 384 (.E [0,0,0,1]) (.S 2 384 (.L 4) (.L 0))), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))] = true := by decide +kernel
theorem partI2_126_ok : checkPartI2Cert [5, 2, 24] [(.S 2 34359214078 (.S 0 4294901758 (.S 2 168 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 1 4294901758 (.S 2 168 (.L 0) (.L 1)) (.E [0,0,0,0]))) (.L 0))] = true := by decide +kernel
theorem partI2_55_ok : checkPartI2Cert [9, 4, 16] [(.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0))] = true := by decide +kernel
theorem partI2_147_ok : checkPartI2Cert [1, 18, 4] [(.S 0 4294901758 (.E [0,0,0,0]) (.L 0))] = true := by decide +kernel
theorem partI2_139_ok : checkPartI2Cert [1, 14, 16] [] = true := by decide +kernel
theorem partI2_84_ok : checkPartI2Cert [11, 4, 16] [] = true := by decide +kernel
theorem partI2_135_ok : checkPartI2Cert [9, 6, 16] [] = true := by decide +kernel
theorem partI2_160_ok : checkPartI2Cert [1, 2, 12] [] = true := by decide +kernel
theorem partI2_91_ok : checkPartI2Cert [3, 20, 8] [] = true := by decide +kernel
theorem partI2_120_ok : checkPartI2Cert [21, 10] [] = true := by decide +kernel
theorem partI2_66_ok : checkPartI2Cert [11, 16] [] = true := by decide +kernel
theorem partI2_112_ok : checkPartI2Cert [21, 2] [] = true := by decide +kernel
theorem partI2_133_ok : checkPartI2Cert [25, 6] [] = true := by decide +kernel
theorem partI2_16_ok : checkPartI2Cert [22, 8] [] = true := by decide +kernel
theorem partI2_37_ok : checkPartI2Cert [9, 16] [] = true := by decide +kernel
theorem partI2_56_ok : checkPartI2Cert [1, 12] [] = true := by decide +kernel
theorem partI2_78_ok : checkPartI2Cert [19, 4] [] = true := by decide +kernel
theorem partI2_99_ok : checkPartI2Cert [25, 2] [] = true := by decide +kernel
theorem partI2_38_ok : checkPartI2Cert [1, 8] [] = true := by decide +kernel
theorem partI2_94_ok : checkPartI2Cert [1, 2] [] = true := by decide +kernel

end Koala6976.Band2351.RescueTables

end

-- merged module: Band2351_CaseI2_5
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Koala6976.Band2351.RescueTables
open B2351

theorem partI2_170_h29_d0_26_ok : checkPartI2CertRangeD [1, 2, 4, 8, 16] 29 0 26 [(.S 0 4294504504 (.E [0,0,0,16]) (.L 16)), (.S 2 4294504504 (.E [0,0,0,16]) (.L 16)), (.S 0 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 16)) (.L 16)) (.L 0)), (.S 0 4294901758 (.E [16,0,0,16]) (.L 0)), (.S 0 4294901758 (.E [16,0,0,16]) (.L 16)), (.S 0 4294901758 (.S 2 4294504504 (.E [0,0,0,0]) (.L 16)) (.L 16)), (.S 0 4294901758 (.E [16,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,16]) (.L 0)), (.S 0 4294901758 (.E [8,16,16,8]) (.L 16)), (.S 0 4294901758 (.E [16,16,16,16]) (.L 0)), (.S 0 4294901758 (.E [8,8,8,8]) (.L 16)), (.S 0 4294901758 (.E [8,8,8,8]) (.L 16)), (.S 0 4294901758 (.E [8,8,8,8]) (.L 8)), (.S 0 4294901758 (.E [8,8,8,8]) (.L 8)), (.S 0 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.S 0 759876 (.S 2 759876 (.S 3 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,16])) (.E [0,0,0,0,0,0,0,0,16])) (.E [0,0,0,0,0,0,0,0,16])) (.E [0,0,0,16])) (.E [16,16,16,16])) (.S 2 4294901758 (.E [16,16,16,16]) (.L 0))), (.S 3 4294504504 (.E [0,0,0,16]) (.L 16)), (.S 0 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 16)) (.L 16)) (.L 0)), (.S 0 4294901758 (.E [16,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,16]) (.L 0)), (.S 0 4294901758 (.E [16,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [16,16,16,16]) (.L 16)), (.S 0 4294901758 (.E [0,0,0,16]) (.L 0)), (.S 0 4294901758 (.E [16,16,16,16]) (.L 0)), (.S 0 4294901758 (.S 3 4294504504 (.E [0,0,0,0]) (.L 16)) (.L 16)), (.S 0 4294901758 (.E [4,4,4,4]) (.L 16)), (.S 0 4294901758 (.E [4,4,4,4]) (.L 16)), (.S 0 4294901758 (.E [4,4,4,4]) (.L 4)), (.S 0 4294901758 (.E [4,4,4,4]) (.L 4)), (.S 0 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 0 759876 (.S 3 759876 (.S 2 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,16])) (.E [0,0,0,0,0,0,0,0,16])) (.E [0,0,0,0,0,0,0,0,16])) (.E [0,0,0,16])) (.E [16,16,16,16])) (.S 3 4294901758 (.E [16,16,16,16]) (.L 0))), (.S 2 4294901758 (.E [1,16,16,1]) (.L 16)), (.S 2 4294901758 (.E [16,0,0,0]) (.L 0)), (.S 2 4294901758 (.E [0,0,0,16]) (.L 0)), (.S 2 4294901758 (.E [16,16,16,16]) (.L 0)), (.S 2 4294901758 (.E [16,0,0,16]) (.L 0)), (.S 2 4294901758 (.E [16,0,0,16]) (.L 0)), (.S 2 4294901758 (.S 3 4294504504 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 16)) (.L 16)) (.L 0)), (.S 2 4294901758 (.S 3 4294504504 (.E [0,0,0,0]) (.L 16)) (.L 16)), (.S 2 4294901758 (.E [1,1,1,1]) (.L 1)), (.S 2 4294901758 (.E [1,1,1,1]) (.L 16)), (.S 2 4294901758 (.E [1,1,1,1]) (.L 16)), (.S 2 4294901758 (.E [1,1,1,1]) (.L 1)), (.S 2 4294901758 (.S 3 4294504504 (.S 2 1073641500 (.S 2 759876 (.S 3 759876 (.S 0 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,16])) (.E [0,0,0,0,0,0,0,0,16])) (.E [0,0,0,0,0,0,0,0,16])) (.E [0,0,0,16])) (.E [1,16,16,16])) (.S 3 4294901758 (.E [16,16,16,16]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [16,0,0,0,0,0,0,0,0])) (.E [16,0,0,0])) (.S 2 4294901758 (.E [0,0,0,16]) (.L 16))), (.S 0 4294901758 (.E [16,0,16,16]) (.L 16)), (.S 0 4294901758 (.S 2 4294901758 (.E [16,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.E [16,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 16))), (.S 0 4294901758 (.E [16,0,16,16]) (.S 2 4294901758 (.E [0,0,0,0]) (.L 16))), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 16)) (.E [0,0,0,0,0,0,0,0,0])) (.L 16)) (.L 16)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 16)) (.L 16)), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.L 16)) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.L 16)) (.L 16)), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.E [0,0,0,0,0,0,0,0,0]) (.L 16)) (.L 16)) (.L 16)), (.S 0 4294901758 (.S 2 4294901758 (.E [16,0,0,0,16,0,0,0,16]) (.L 16)) (.L 16)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,16,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,16,0,0,0,0]) (.L 16)) (.L 16)), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,16])) (.E [0,0,0,0,16,0,0,0,0])) (.E [0,0,0,16])) (.S 2 4294901758 (.E [16,0,0,0]) (.L 16))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,16,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 16))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,16,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 16))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,16]) (.E [0,0,0,16])) (.S 2 4294901758 (.E [0,0,0,16]) (.L 16))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,16]) (.L 16)) (.L 16)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,16]) (.E [0,0,0,16])) (.S 2 4294901758 (.E [0,0,0,16]) (.L 16))), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,16])) (.S 2 4294901758 (.E [0,0,0,16]) (.L 16))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,16]) (.E [0,0,0,16])) (.S 2 4294901758 (.E [0,0,0,16]) (.L 16))), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,16,16])) (.S 2 4294901758 (.E [0,0,16,1]) (.L 16))), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,16,16])) (.S 2 4294901758 (.E [0,0,16,16]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,16,4])) (.S 2 4294901758 (.E [0,0,16,16]) (.L 16))), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,16,4])) (.S 2 4294901758 (.E [0,0,16,1]) (.L 16))), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.S 0 759876 (.S 2 759876 (.S 3 759876 (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16]) (.S 4 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16])) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))) (.S 1 24 (.S 4 484 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 3 759876 (.S 1 24 (.S 4 484 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 2 759876 (.S 3 759876 (.S 1 24 (.S 4 484 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,16])) (.S 2 1073641500 (.S 2 759876 (.S 3 759876 (.S 4 448 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,16]))) (.E [0,0,0,0,0,0,0,0,16])) (.E [0,0,0,0,0,0,0,0,16])) (.E [0,0,0,0,0,0,0,0,0]))) (.S 0 1073641500 (.S 2 1073641500 (.S 0 759876 (.S 2 759876 (.S 4 384 (.L 16) (.S 1 24 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,16]))) (.E [0,0,0,0,0,0,0,0,16])) (.E [0,0,0,0,0,0,0,0,16])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,16,0,0,0,0]))) (.S 3 4294901758 (.E [16,16,16,16,16,16,16,16,16]) (.L 16))) (.S 2 4294901758 (.S 3 4294901758 (.E [16,16,16,16,16,16,16,16,16]) (.L 16)) (.L 16))), (.S 4 4294504504 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)) (.L 8)) (.L 0)), (.S 0 4294901758 (.E [8,0,0,8]) (.L 0)), (.S 0 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [4,4,4,4]) (.L 8)), (.S 0 4294901758 (.E [8,8,8,8]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 0)), (.S 0 4294901758 (.E [4,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [4,8,8,4]) (.L 0)), (.S 0 4294901758 (.E [8,8,8,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 0)), (.S 0 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 0 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.S 0 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,8])) (.S 4 759876 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0])) (.E [0,0,0,8])) (.S 4 4294901758 (.S 4 1073641500 (.E [0,0,0,0]) (.L 8)) (.L 16))), (.S 2 4294901758 (.E [1,1,1,1]) (.L 8)), (.S 2 4294901758 (.E [8,0,0,0]) (.L 0)), (.S 2 4294901758 (.E [8,8,8,8]) (.L 0)), (.S 2 4294901758 (.E [0,0,0,8]) (.L 0)), (.S 2 4294901758 (.E [8,0,0,8]) (.L 0)), (.S 2 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 2 4294901758 (.S 4 4294504504 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)) (.L 8)) (.L 0)), (.S 2 4294901758 (.E [0,0,0,8]) (.L 0)), (.S 2 4294901758 (.E [1,1,1,1]) (.L 0)), (.S 2 4294901758 (.E [1,0,0,0]) (.L 0)), (.S 2 4294901758 (.E [8,8,8,8]) (.L 8)), (.S 2 4294901758 (.E [0,0,0,1]) (.L 0)), (.S 2 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 2 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 2 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 2 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 2 4294901758 (.S 4 4294504504 (.S 2 1073641500 (.S 2 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,8])) (.S 4 759876 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0])) (.E [0,0,0,8])) (.S 4 4294901758 (.S 4 1073641500 (.E [0,0,0,0]) (.L 8)) (.L 16))), (.S 0 4294901758 (.S 2 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.E [8,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [8,0,0,0,0,0,0,0,0])) (.E [8,0,0,0])) (.S 2 4294901758 (.E [0,0,0,8]) (.L 8))), (.S 0 4294901758 (.E [8,0,8,8]) (.L 8)), (.S 0 4294901758 (.S 2 4294901758 (.E [8,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.E [8,0,8,8]) (.S 2 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 2 4294901758 (.E [8,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,8]) (.L 8))), (.S 0 4294901758 (.S 2 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)) (.E [0,0,0,0,0,0,0,0,0])) (.L 8)) (.L 8)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)) (.L 8)), (.S 0 4294901758 (.S 2 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.L 8)) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.L 8)) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.E [8,8,8,8,8,8,8,8,8]) (.L 8)) (.L 8)), (.S 0 4294901758 (.S 2 4294901758 (.S 4 4294504504 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)) (.L 8)) (.S 2 4294901758 (.E [0,0,0,8]) (.L 0))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,8,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,8,0,0,0,0]) (.L 8)) (.L 8)), (.S 0 4294901758 (.S 2 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,8,0,0,0,0])) (.E [0,0,0,0,8,0,0,0,0])) (.E [0,0,0,8])) (.S 2 4294901758 (.E [8,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,8,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,8,0,0,0,0]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 2 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.E [0,0,0,0,8,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 2 4294901758 (.E [8,8,8,8,8,8,8,8,8]) (.L 8)) (.L 8)), (.S 0 4294901758 (.S 2 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 2 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,8,8,0,0,0,0])) (.E [8,8,8,8,8,8,0,0,0])) (.E [0,0,8,8])) (.S 2 4294901758 (.E [0,0,8,8]) (.L 8))), (.S 0 4294901758 (.S 2 4294901758 (.S 4 4294504504 (.E [8,0,0,0,8,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,8]) (.L 8))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,8])) (.S 2 4294901758 (.E [0,0,0,8]) (.L 8))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,8]) (.L 8)) (.L 8)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,8])) (.S 2 4294901758 (.E [0,0,0,8]) (.L 8))), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,8])) (.S 2 4294901758 (.E [0,0,0,8]) (.L 8))), (.S 0 4294901758 (.S 2 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.S 2 1073641500 (.S 0 759876 (.S 2 759876 (.S 4 759876 (.S 4 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8])) (.S 1 24 (.S 3 484 (.S 4 63 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8])) (.S 4 63 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]))) (.S 4 63 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]) (.S 1 4 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]))))) (.S 4 759876 (.S 1 24 (.S 3 484 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]) (.S 4 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 4 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]))) (.S 2 759876 (.S 4 759876 (.S 1 24 (.S 3 484 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]) (.S 4 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 4 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8])) (.S 4 759876 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8])))) (.S 0 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,8])) (.E [0,0,0,0,0,0,0,0,8]))) (.S 2 1073641500 (.S 2 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,8])) (.E [0,0,0,0,0,0,0,0,8])) (.E [0,0,0,0,0,0,0,0,8]))) (.E [0,0,0,0,0,0,0,0,8])) (.S 4 4294901758 (.S 0 1073641500 (.S 4 1073641500 (.S 0 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,8])) (.E [0,0,0,0,0,0,0,0,0])) (.S 4 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 8))) (.E [0,0,0,0]))) (.S 2 4294901758 (.S 4 4294901758 (.S 2 1073641500 (.S 4 1073641500 (.S 2 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,8])) (.E [0,0,0,0,0,0,0,0,0])) (.S 4 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 8))) (.E [0,0,0,0])) (.S 4 4294901758 (.E [0,0,0,8]) (.L 0)))), (.S 3 4294901758 (.E [1,4,1,1]) (.L 8)), (.S 3 4294901758 (.E [4,4,4,4]) (.L 0)), (.S 3 4294901758 (.E [4,0,0,0]) (.L 0)), (.S 3 4294901758 (.E [0,0,0,4]) (.L 0)), (.S 3 4294901758 (.E [4,0,0,4]) (.L 0)), (.S 3 4294901758 (.E [4,0,0,4]) (.L 8)), (.S 3 4294901758 (.E [1,4,4,1]) (.L 0)), (.S 3 4294901758 (.E [4,4,4,4]) (.L 8)), (.S 3 4294901758 (.E [1,0,0,0]) (.L 0)), (.S 3 4294901758 (.E [0,0,0,1]) (.L 0)), (.S 3 4294901758 (.S 4 4294504504 (.S 3 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.L 4)) (.L 0)), (.S 3 4294901758 (.E [4,0,0,4]) (.L 8)), (.S 3 4294901758 (.E [0,0,0,4]) (.L 8)), (.S 3 4294901758 (.E [4,0,0,4]) (.L 8)), (.S 3 4294901758 (.E [4,0,0,4]) (.L 8)), (.S 3 4294901758 (.S 4 4294504504 (.S 3 1073641500 (.S 3 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,4])) (.S 4 759876 (.E [0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0])) (.E [0,0,0,4])) (.S 4 4294901758 (.S 4 1073641500 (.E [0,0,0,0]) (.L 8)) (.L 16))), (.S 0 4294901758 (.S 3 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.E [4,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [4,0,0,0,0,0,0,0,0])) (.E [8,0,0,0])) (.S 3 4294901758 (.E [0,0,0,4]) (.L 8))), (.S 0 4294901758 (.E [4,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [4,0,4,4]) (.S 3 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 3 4294901758 (.E [4,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 3 4294901758 (.E [4,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 3 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.E [0,0,0,0,0,0,0,0,0])) (.L 4)) (.L 4)), (.S 0 4294901758 (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)) (.L 4)), (.S 0 4294901758 (.S 3 4294901758 (.E [4,0,0,0,4,0,0,0,4]) (.L 4)) (.L 4)), (.S 0 4294901758 (.S 3 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.S 3 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.L 4)) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.L 4)) (.L 4)), (.S 0 4294901758 (.S 3 4294901758 (.S 4 4294504504 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.L 4)) (.L 4)), (.S 0 4294901758 (.S 3 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 3 4294901758 (.E [4,0,0,0,4,0,0,0,4]) (.L 4)) (.L 4)), (.S 0 4294901758 (.S 3 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.S 3 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,4,4,0,0,0,0])) (.E [4,4,4,4,4,4,0,0,0])) (.L 4)) (.L 4)), (.S 0 4294901758 (.S 3 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.S 3 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 3 4294901758 (.S 4 4294504504 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 3 4294901758 (.E [0,0,0,0,4,0,0,0,0]) (.E [0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 3 4294901758 (.E [0,0,0,0,4,0,0,0,0]) (.L 4)) (.L 4)), (.S 0 4294901758 (.S 3 4294901758 (.E [0,0,0,0,4,0,0,0,0]) (.E [0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 3 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.S 3 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,4,0,0,0,0])) (.E [0,0,0,0,4,0,0,0,0])) (.E [0,0,0,8])) (.S 3 4294901758 (.E [4,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 3 4294901758 (.E [0,0,0,0,4,0,0,0,0]) (.E [0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,4]) (.E [0,0,0,8])) (.S 3 4294901758 (.E [0,0,0,4]) (.L 8))), (.S 0 4294901758 (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,4]) (.L 4)) (.L 4)), (.S 0 4294901758 (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,4]) (.E [0,0,0,8])) (.S 3 4294901758 (.E [0,0,0,4]) (.L 8))), (.S 0 4294901758 (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,4]) (.E [0,0,0,8])) (.S 3 4294901758 (.E [0,0,0,4]) (.L 8))), (.S 0 4294901758 (.S 3 4294901758 (.S 4 4294504504 (.S 0 1073641500 (.S 3 1073641500 (.S 0 759876 (.S 3 759876 (.S 4 759876 (.S 4 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])) (.S 1 24 (.S 2 484 (.S 4 63 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])) (.S 4 63 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]))) (.S 4 63 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.S 1 4 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]))))) (.S 4 759876 (.S 1 24 (.S 2 484 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.S 4 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 4 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]))) (.S 3 759876 (.S 4 759876 (.S 1 24 (.S 2 484 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.S 4 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 4 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])) (.S 4 759876 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])))) (.S 0 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,4])) (.E [0,0,0,0,0,0,0,0,4]))) (.S 3 1073641500 (.S 3 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,4])) (.E [0,0,0,0,0,0,0,0,4])) (.E [0,0,0,0,0,0,0,0,4]))) (.E [0,0,0,0,0,0,0,0,4])) (.S 4 4294901758 (.S 0 1073641500 (.S 4 1073641500 (.S 0 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,4])) (.E [0,0,0,0,0,0,0,0,0])) (.S 4 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 8))) (.E [0,0,0,0]))) (.S 3 4294901758 (.S 4 4294901758 (.S 3 1073641500 (.S 4 1073641500 (.S 3 759876 (.S 4 759876 (.E [0,0,0,0,0,0,0,0,4]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,4])) (.E [0,0,0,0,0,0,0,0,0])) (.S 4 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 4))) (.E [0,0,0,0])) (.S 4 4294901758 (.E [0,0,0,8]) (.L 0))))] = true := by decide +kernel
theorem partI2_6_ok : checkPartI2Cert [4, 8, 16] [(.S 0 3112206368 (.E [0,0,0,0]) (.L 0)), (.S 0 3112206368 (.E [0,0,0,0]) (.L 4)), (.S 1 3112206368 (.E [0,0,0,0]) (.L 0)), (.S 1 3112206368 (.E [0,0,0,0]) (.L 4)), (.S 0 384 (.L 1) (.L 0)), (.S 0 384 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.S 0 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.S 1 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 0 4294901758 (.S 1 3112206368 (.S 0 778059792 (.S 0 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 24 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0]) (.E [0,0,0,0])))) (.S 0 778059792 (.E [0,0,0,0]) (.E [0,0,0,0]))) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 1 3112206368 (.S 0 778059792 (.S 1 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 0 778059792 (.S 2 24 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 4095 (.L 0) (.S 0 15 (.E [0,0,0,0]) (.E [0,0,0,0])))) (.E [0,0,0,0]))) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 3112206368 (.S 0 778059792 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 24 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1 (.L 0) (.S 0 2611200 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))))) (.S 0 778059792 (.E [0,0,0,0]) (.S 2 24 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])))) (.L 0)), (.S 0 4294901758 (.S 1 3112206368 (.S 0 778059792 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 0 778059792 (.S 2 24 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1 (.L 0) (.S 1 10432512 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])))) (.S 2 24 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])))) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 3112206368 (.S 0 778059792 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.E [0,0,0,0])) (.L 0)), (.S 2 3112206368 (.L 0) (.L 0)), (.S 0 384 (.E [0,0,0,1]) (.S 2 384 (.L 4) (.L 0))), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.S 2 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 2 3112206368 (.E [0,0,0,0]) (.S 0 778059792 (.S 1 24 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 4095 (.L 0) (.S 2 63 (.L 0) (.S 1 4 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))))) (.S 1 24 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 4095 (.L 0) (.S 2 63 (.L 0) (.S 1 4 (.E [0,0,0,0]) (.E [0,0,0,0]))))))) (.S 2 4294901758 (.S 2 778059792 (.L 0) (.L 0)) (.L 0))), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.S 2 759876 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 2 3112206368 (.E [0,0,0,0]) (.S 1 778059792 (.S 0 24 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 4095 (.L 0) (.S 2 63 (.L 0) (.S 0 4 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))))) (.S 0 24 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 4095 (.L 0) (.S 2 63 (.L 0) (.E [0,0,0,0])))))) (.S 2 4294901758 (.S 2 778059792 (.L 0) (.L 0)) (.L 0))), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.S 1 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.S 0 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.L 0)), (.S 0 4294901758 (.S 1 4294504504 (.S 0 1073641500 (.S 0 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 31 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.L 0)) (.E [0,0,0,0])) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 1 4294504504 (.S 0 1073641500 (.S 1 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 31 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.E [0,0,0,0])) (.L 0)) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 1 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 4294504504 (.E [0,0,0,0]) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 4294504504 (.S 0 1073641500 (.S 0 1023 (.S 1 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 31 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 1023 (.S 0 31 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.S 0 31 (.S 1 31 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 1 (.S 1 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0]))))) (.S 1 31 (.S 2 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 1 (.S 1 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))))))))) (.S 2 448 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0]))) (.S 0 1073641500 (.S 2 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.E [0,0,0,0]))) (.S 1 4294901758 (.S 1 1073641500 (.E [0,0,0,0]) (.L 0)) (.L 0))), (.S 2 4294504504 (.S 0 384 (.S 2 1023 (.L 0) (.S 2 31 (.L 0) (.S 2 3 (.L 0) (.E [0,0,0,0,0,0,0,0,1])))) (.S 1 384 (.S 2 1023 (.L 0) (.E [0,0,0,0,0,0,0,0,2])) (.S 2 1023 (.L 0) (.E [0,0,0,0])))) (.L 0)), (.S 0 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0)) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0)) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.S 2 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 31 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))))) (.S 1 448 (.S 2 1023 (.L 0) (.S 2 31 (.L 0) (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.S 2 1 (.L 0) (.L 0)))))) (.S 2 1023 (.E [0,0,0,0]) (.E [0,0,0,0])))) (.E [0,0,0,0])) (.S 2 4294901758 (.S 2 1073641500 (.S 1 384 (.S 2 1023 (.L 0) (.E [0,0,0,0,0,0,0,0,2])) (.S 2 1023 (.L 0) (.E [0,0,0,0]))) (.L 0)) (.L 0))), (.S 1 4294901758 (.S 2 4294504504 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0)) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 2 4294504504 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0)) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 2 4294504504 (.S 1 1073641500 (.S 2 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 31 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))))) (.S 0 448 (.S 2 1023 (.L 0) (.S 2 31 (.L 0) (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.S 2 1 (.L 0) (.L 0)))))) (.S 2 1023 (.E [0,0,0,0]) (.E [0,0,0,0])))) (.E [0,0,0,0])) (.S 2 4294901758 (.S 2 1073641500 (.S 0 384 (.S 2 1023 (.L 0) (.E [0,0,0,0,0,0,0,0,1])) (.S 2 1023 (.L 0) (.E [0,0,0,0]))) (.L 0)) (.L 0))), (.S 0 4294901758 (.S 1 4294901758 (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 65535 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 255 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 15 (.S 1 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 3 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))))))))))) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 1 4294901758 (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 65535 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 255 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 15 (.S 0 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 3 (.S 2 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0]))))) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 3 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))))))))))) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0)), (.S 0 4294901758 (.S 1 4294901758 (.S 2 65535 (.S 2 255 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 255 (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 3 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))))))) (.S 2 15 (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 15 (.S 1 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 3 (.S 0 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])))) (.S 1 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 15 (.S 2 3 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 3 (.S 0 3 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 0 3 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))))))))) (.S 2 3 (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))))))) (.S 2 1 (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 15 (.S 1 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 3 (.S 0 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])))) (.S 1 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 15 (.S 0 3 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 0 3 (.S 1 3 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))))))))) (.E [0,0,0,0,0,0,0,0,4])))))) (.S 2 4294901758 (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)))))) (.L 0))) (.S 1 4294901758 (.S 2 4294901758 (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)))))) (.L 0)) (.S 2 4294901758 (.S 2 32767 (.L 0) (.E [0,0,0,0])) (.L 0))))] = true := by decide +kernel
theorem partI2_163_ok : checkPartI2Cert [1, 2, 28] [(.S 2 24897651072 (.S 2 2 (.L 0) (.S 2 15 (.L 0) (.E [0,0,0,0]))) (.S 0 24 (.S 1 28 (.S 2 66912224 (.S 2 2 (.L 0) (.L 0)) (.S 1 6 (.S 2 16 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 16 (.L 0) (.E [0,0,0,0])))) (.S 2 80 (.L 0) (.S 2 4095 (.L 0) (.L 0)))) (.S 1 24 (.S 0 4 (.S 2 66912224 (.S 2 2 (.L 0) (.L 0)) (.S 2 16 (.L 0) (.E [0,0,0,0]))) (.S 2 80 (.L 0) (.S 2 4095 (.L 0) (.L 0)))) (.S 2 80 (.L 0) (.S 2 4095 (.S 2 63 (.S 2 7 (.L 0) (.S 2 1 (.L 0) (.L 0))) (.L 0)) (.L 0)))))), (.S 0 4294504504 (.S 0 759876 (.S 2 15 (.L 4) (.S 1 16 (.S 2 3 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 3 (.E [0,0,0,0]) (.E [0,0,0,0])))) (.S 1 24 (.S 2 484 (.S 2 3 (.L 4) (.E [0,0,0,0,0,0,0,0,0])) (.L 0)) (.S 2 15 (.L 0) (.S 2 3 (.E [0,0,0,0]) (.E [0,0,0,0]))))) (.S 2 384 (.L 0) (.S 1 24 (.E [0,0,0,0]) (.S 2 7 (.L 0) (.L 0))))), (.S 2 34356036088 (.S 2 6079024 (.S 2 2 (.L 0) (.S 2 15 (.L 0) (.E [0,0,0,0]))) (.S 1 24 (.S 0 484 (.S 2 10 (.L 0) (.E [0,0,0,0,0,0,0,0,1])) (.S 2 10 (.L 0) (.S 2 63 (.E [0,0,0,0]) (.L 0)))) (.S 2 10 (.L 0) (.S 2 63 (.E [0,0,0,1]) (.L 0))))) (.S 0 384 (.E [0,0,0,1]) (.S 1 24 (.S 0 100 (.E [0,0,0,1]) (.S 2 63 (.L 0) (.S 0 8 (.E [0,0,0,1]) (.L 1)))) (.S 2 63 (.L 1) (.S 0 112 (.E [0,0,0,1]) (.S 2 7 (.L 0) (.L 0))))))), (.S 2 34359214078 (.S 2 6224478400 (.S 0 3112206368 (.S 2 2 (.L 0) (.S 2 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 24 (.S 2 2 (.L 0) (.S 2 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 2 (.L 0) (.S 2 15 (.L 0) (.E [0,0,0,0]))))) (.S 0 3112206368 (.S 1 24 (.S 2 40 (.L 0) (.S 2 2047 (.S 2 31 (.S 2 3 (.L 32) (.S 2 1 (.L 4) (.E [0,0,0,0,0,0,0,0,0]))) (.L 32)) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 40 (.L 0) (.S 2 2047 (.S 2 31 (.S 2 3 (.L 32) (.S 2 1 (.L 4) (.E [0,0,0,0]))) (.L 32)) (.E [0,0,0,0])))) (.S 1 24 (.S 2 40 (.L 0) (.S 2 2047 (.S 2 31 (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.L 32)) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 40 (.L 0) (.S 2 2047 (.S 2 31 (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.E [0,0,0,0]))) (.L 32)) (.E [0,0,0,0])))))) (.L 32)), (.S 1 4294504504 (.E [0,0,0,0]) (.S 2 384 (.L 0) (.L 0))), (.S 2 34356036088 (.S 2 6079024 (.S 2 2 (.L 0) (.E [0,0,0,32])) (.S 0 24 (.S 1 484 (.S 2 10 (.L 0) (.L 34)) (.S 2 10 (.L 0) (.L 32))) (.S 2 10 (.L 0) (.L 34)))) (.L 34)), (.S 2 34359214078 (.S 2 6224478400 (.S 1 3112206368 (.S 2 2 (.L 0) (.L 32)) (.S 0 24 (.S 2 2 (.L 0) (.L 32)) (.S 2 2 (.L 0) (.L 32)))) (.S 1 3112206368 (.S 0 24 (.S 2 40 (.L 0) (.L 32)) (.S 2 40 (.L 0) (.L 32))) (.S 0 24 (.S 2 40 (.L 0) (.L 32)) (.S 2 40 (.L 0) (.L 32))))) (.L 32)), (.S 1 4294504504 (.E [0,0,0,32]) (.S 0 384 (.S 2 384 (.L 32) (.L 4)) (.S 2 384 (.L 32) (.L 4)))), (.S 0 4294901758 (.S 1 4294504504 (.E [0,0,0,32]) (.S 0 1073641500 (.S 2 384 (.L 32) (.L 4)) (.S 2 448 (.L 32) (.L 4)))) (.S 1 4294901758 (.S 1 1073641500 (.E [0,0,0,1]) (.E [1,1,1,1])) (.L 2))), (.S 2 34356036088 (.S 0 384 (.S 2 42 (.L 0) (.S 2 1023 (.L 1) (.E [0,0,0,0,0,0,0,0,2]))) (.S 1 384 (.S 2 42 (.L 0) (.S 2 1023 (.L 2) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 42 (.L 0) (.S 2 1023 (.L 2) (.E [0,0,0,0]))))) (.L 3)), (.S 2 34359214078 (.S 2 8589132028 (.S 0 4294504504 (.S 2 42 (.L 0) (.S 2 1023 (.L 32) (.S 2 31 (.L 0) (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.L 4)))))) (.S 1 384 (.S 2 42 (.L 0) (.S 2 1023 (.L 2) (.E [0,0,0,0,0,0,0,0,2]))) (.S 2 42 (.L 0) (.S 2 1023 (.L 32) (.E [0,0,0,0]))))) (.L 32)) (.L 32)), (.S 2 34359214078 (.S 2 8589132028 (.S 1 4294504504 (.S 2 42 (.L 0) (.S 2 1023 (.L 32) (.L 32))) (.S 0 384 (.S 2 42 (.L 0) (.S 2 1023 (.L 1) (.L 32))) (.S 2 42 (.L 0) (.S 2 1023 (.L 32) (.L 32))))) (.L 32)) (.L 32)), (.S 2 34359214078 (.S 0 4294901758 (.S 2 168 (.L 0) (.S 2 32767 (.L 32) (.E [0,0,0,0,0,0,0,0,32]))) (.S 1 4294901758 (.S 2 168 (.L 0) (.S 2 32767 (.L 32) (.E [0,0,0,0,0,0,0,0,32]))) (.S 2 168 (.L 0) (.E [0,0,0,32])))) (.L 32))] = true := by decide +kernel
theorem partI2_110_ok : checkPartI2Cert [1, 2, 8, 16] [(.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,2])) (.S 1 4294901758 (.E [0,0,0,1]) (.L 0))), (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 3 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 3 4294504504 (.E [0,0,0,0]) (.L 0)) (.L 0)), (.S 2 4294901758 (.S 3 4294504504 (.S 2 1073641500 (.S 2 759876 (.S 3 759876 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.L 0)) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 2 4294901758 (.S 3 3112206368 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0))) (.S 2 4294901758 (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0))), (.S 3 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [8,0,0,0]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,8,0,0,0,0]) (.L 8)) (.L 9)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,8]) (.L 10)) (.L 9)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,8,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,8,8]) (.L 9)), (.S 0 4294901758 (.E [0,0,8,8]) (.L 9)), (.S 0 4294901758 (.E [8,8,8,8]) (.L 9)), (.S 0 4294901758 (.S 3 4294504504 (.E [0,0,0,0]) (.L 4)) (.L 4)), (.S 1 4294901758 (.S 3 4294504504 (.E [0,0,0,4]) (.L 5)) (.L 5)), (.S 0 4294901758 (.E [4,0,0,0]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,4,0,0,0,0]) (.L 4)) (.L 5)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [4,4,4,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])) (.E [0,0,0,0,0,0,0,0,4])) (.E [0,0,0,0,0,0,0,0,4])) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,6]) (.L 8))) (.S 1 4294901758 (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,5]) (.L 8)) (.L 6)))] = true := by decide +kernel
theorem partI2_167_ok : checkPartI2Cert [1, 18, 4, 8] [(.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 1)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 1)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.L 1))] = true := by decide +kernel
theorem partI2_29_ok : checkPartI2Cert [2, 28] [(.S 1 24897651072 (.S 1 2 (.L 0) (.S 1 15 (.L 0) (.S 1 3 (.L 0) (.S 1 1 (.L 0) (.L 2))))) (.S 0 24 (.S 1 80 (.L 0) (.S 1 4095 (.E [0,0,0,0]) (.E [0,0,0,0]))) (.S 1 80 (.L 0) (.S 1 4095 (.S 1 63 (.S 1 7 (.L 0) (.S 1 1 (.L 0) (.L 0))) (.L 0)) (.L 0))))), (.S 0 4294504504 (.E [0,0,0,0]) (.S 1 384 (.L 0) (.L 0))), (.S 1 34356036088 (.S 1 42 (.L 0) (.S 1 1023 (.L 32) (.S 1 31 (.L 0) (.S 1 3 (.L 0) (.S 1 1 (.L 0) (.L 2)))))) (.L 33)), (.S 1 34359214078 (.S 1 168 (.L 0) (.S 1 32767 (.L 32) (.E [0,0,0,32]))) (.L 0))] = true := by decide +kernel
theorem partI2_97_ok : checkPartI2Cert [1, 2, 16] [(.S 0 3112206368 (.E [0,0,0,0]) (.L 0)), (.S 0 3112206368 (.E [0,0,0,0]) (.L 4)), (.S 1 3112206368 (.E [0,0,0,0]) (.L 0)), (.S 1 3112206368 (.E [0,0,0,0]) (.L 4)), (.S 0 384 (.L 1) (.L 0)), (.S 0 384 (.E [0,0,0,0]) (.L 0)), (.S 0 384 (.E [0,0,0,1]) (.S 2 384 (.L 4) (.L 0))), (.S 1 384 (.E [0,0,0,2]) (.S 2 384 (.L 4) (.L 0))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 2)) (.L 1))] = true := by decide +kernel
theorem partI2_36_ok : checkPartI2Cert [1, 16] [(.S 1 3112206368 (.E [0,0,0,0]) (.S 0 24 (.E [0,0,0,0]) (.S 1 4095 (.L 0) (.S 1 63 (.L 0) (.S 0 4 (.E [0,0,0,0]) (.L 0)))))), (.S 0 4294504504 (.S 0 1023 (.E [0,0,0,0]) (.E [0,0,0,0])) (.L 0))] = true := by decide +kernel
theorem partI2_11_ok : checkPartI2Cert [2, 24] [(.S 1 24897651072 (.S 1 2 (.L 0) (.E [0,0,0,0])) (.S 0 24 (.S 1 80 (.L 0) (.L 0)) (.S 1 80 (.L 0) (.L 0))))] = true := by decide +kernel
theorem partI2_131_ok : checkPartI2Cert [1, 6, 16] [(.S 0 4294901758 (.E [0,0,0,0]) (.L 0))] = true := by decide +kernel
theorem partI2_61_ok : checkPartI2Cert [17, 4, 8] [(.S 0 4294901758 (.E [0,0,0,0]) (.L 0))] = true := by decide +kernel
theorem partI2_26_ok : checkPartI2Cert [10, 4, 16] [] = true := by decide +kernel
theorem partI2_124_ok : checkPartI2Cert [21, 2, 8] [] = true := by decide +kernel
theorem partI2_155_ok : checkPartI2Cert [1, 10, 4] [] = true := by decide +kernel
theorem partI2_76_ok : checkPartI2Cert [7, 8, 16] [] = true := by decide +kernel
theorem partI2_103_ok : checkPartI2Cert [17, 10] [] = true := by decide +kernel
theorem partI2_43_ok : checkPartI2Cert [13, 16] [] = true := by decide +kernel
theorem partI2_102_ok : checkPartI2Cert [1, 10] [] = true := by decide +kernel
theorem partI2_129_ok : checkPartI2Cert [17, 6] [] = true := by decide +kernel
theorem partI2_10_ok : checkPartI2Cert [18, 8] [] = true := by decide +kernel
theorem partI2_24_ok : checkPartI2Cert [26, 4] [] = true := by decide +kernel
theorem partI2_50_ok : checkPartI2Cert [1, 20] [] = true := by decide +kernel
theorem partI2_74_ok : checkPartI2Cert [23, 8] [] = true := by decide +kernel
theorem partI2_95_ok : checkPartI2Cert [17, 2] [] = true := by decide +kernel
theorem partI2_15_ok : checkPartI2Cert [6, 8] [] = true := by decide +kernel
theorem partI2_73_ok : checkPartI2Cert [7, 8] [] = true := by decide +kernel

end Koala6976.Band2351.RescueTables

end

-- merged module: Band2351_CaseI2_4
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Koala6976.Band2351.RescueTables
open B2351

theorem partI2_64_h15_d0_13_ok : checkPartI2CertRangeD [1, 4, 8, 16] 15 0 13 [(.S 0 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 8)), (.S 0 4294504504 (.E [0,0,0,0]) (.L 8)), (.S 0 4294504504 (.S 1 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,4])) (.L 4)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 8)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.E [0,0,0,0]) (.L 8)), (.S 1 4294504504 (.S 0 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,4])) (.L 4)), (.S 0 4294901758 (.S 1 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)) (.E [8,0,0,0])) (.L 8)), (.S 0 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [4,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 0 4294901758 (.S 1 4294504504 (.E [0,0,0,8]) (.L 8)) (.S 1 4294901758 (.E [0,0,0,8]) (.L 0))), (.S 0 4294901758 (.E [8,0,0,4]) (.L 8)), (.S 0 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 0 4294901758 (.S 1 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)) (.L 8)) (.L 8)), (.S 0 4294901758 (.S 1 4294504504 (.E [0,0,0,8]) (.L 8)) (.L 8)), (.S 0 4294901758 (.S 1 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.L 4)) (.L 8)), (.S 0 4294901758 (.E [8,8,8,8]) (.L 8)), (.S 0 4294901758 (.S 1 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.E [4,0,0,0])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 4294504504 (.E [0,0,0,4]) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,4]) (.L 0))), (.S 0 4294901758 (.E [4,4,4,4]) (.L 4)), (.S 0 4294901758 (.S 1 4294504504 (.S 0 1073641500 (.S 2 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.S 3 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,4])))) (.S 2 448 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,8]))) (.S 0 1073641500 (.S 2 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,8])) (.L 8))) (.S 1 4294901758 (.S 1 1073641500 (.S 2 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,8])) (.L 8)) (.L 8))), (.S 2 4294504504 (.E [0,0,0,0]) (.L 8)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 8)), (.S 2 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294504504 (.S 0 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,2])) (.L 2)), (.S 0 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)) (.E [8,0,0,0])) (.L 8)), (.S 0 4294901758 (.E [2,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 0 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)) (.L 8)) (.L 8)), (.S 0 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 2)) (.L 2)) (.L 8)), (.S 0 4294901758 (.S 2 4294504504 (.E [0,0,0,8]) (.L 8)) (.L 8)), (.S 0 4294901758 (.E [8,8,8,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,0,2]) (.L 8)), (.S 0 4294901758 (.S 2 4294504504 (.E [0,0,0,8]) (.L 8)) (.S 2 4294901758 (.E [0,0,0,8]) (.L 0))), (.S 0 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 0 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.E [2,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.E [2,2,2,2]) (.L 2)), (.S 0 4294901758 (.S 2 4294504504 (.E [0,0,0,2]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.S 1 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2]) (.S 3 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,2]))) (.S 1 448 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,8]))) (.S 0 1073641500 (.S 1 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,8])) (.L 8))) (.S 2 4294901758 (.S 2 1073641500 (.E [0,0,0,2]) (.L 8)) (.L 8))), (.S 1 4294901758 (.S 2 4294504504 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,1]) (.L 1)) (.L 1)) (.L 8)), (.S 1 4294901758 (.S 2 4294504504 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)) (.L 8)) (.L 8)), (.S 1 4294901758 (.S 2 4294504504 (.E [0,0,0,8]) (.L 8)) (.L 8)), (.S 1 4294901758 (.E [8,8,8,8]) (.L 8)), (.S 1 4294901758 (.E [1,0,0,8]) (.L 8)), (.S 1 4294901758 (.S 2 4294504504 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)) (.E [8,0,0,0])) (.L 8)), (.S 1 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 1 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 1 4294901758 (.E [8,0,0,1]) (.L 8)), (.S 1 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 1 4294901758 (.S 2 4294504504 (.E [0,0,0,8]) (.L 8)) (.S 2 4294901758 (.E [0,0,0,8]) (.L 0))), (.S 1 4294901758 (.E [8,0,0,8]) (.L 8)), (.S 1 4294901758 (.E [1,1,1,1]) (.L 1)), (.S 1 4294901758 (.S 2 4294504504 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.E [1,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 1 4294901758 (.S 2 4294504504 (.E [0,0,0,1]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,2]) (.L 0))), (.S 1 4294901758 (.S 2 4294504504 (.S 1 1073641500 (.S 0 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.S 3 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,1])))) (.S 0 448 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,8]))) (.S 1 1073641500 (.S 0 384 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,8])) (.L 8))) (.S 2 4294901758 (.S 2 1073641500 (.E [0,0,0,1]) (.L 8)) (.L 8))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.S 0 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,8,0,0,0,0])) (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [8,0,0,0])) (.S 1 4294901758 (.E [0,0,0,8]) (.L 8))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,8])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294504504 (.E [0,0,0,0,8,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,8])) (.S 1 4294901758 (.E [0,0,0,8]) (.L 8))), (.S 0 4294901758 (.S 1 4294901758 (.E [8,8,8,8,8,8,8,8,8]) (.E [8,0,8,8])) (.S 1 4294901758 (.E [0,0,8,8]) (.L 8))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,8]) (.L 8))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.S 1 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,8])) (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.S 0 1073641500 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,8])) (.S 1 4294901758 (.E [8,0,0,0]) (.L 8))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294504504 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,8])) (.S 1 4294901758 (.E [0,0,0,8]) (.L 8))), (.S 0 4294901758 (.S 1 4294901758 (.E [8,8,8,8,8,8,8,8,8]) (.E [0,0,8,8])) (.S 1 4294901758 (.E [8,0,8,8]) (.L 8))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,8])) (.S 1 4294901758 (.E [0,0,0,8]) (.L 8))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,8])) (.S 1 4294901758 (.E [0,0,0,8]) (.L 8))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.S 2 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,8])) (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,8]) (.L 8))) (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,8]) (.L 8)) (.L 8))), (.S 0 4294901758 (.S 1 4294901758 (.E [8,8,8,8,8,8,8,8,8]) (.E [0,0,8,8])) (.S 1 4294901758 (.E [0,0,8,8]) (.L 8))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.S 1 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0])) (.S 1 1073641500 (.S 3 448 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0]))) (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [2,0,2,2])) (.S 1 4294901758 (.E [0,0,1,1]) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.S 1 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 3 448 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.S 0 1073641500 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,2,2])) (.S 1 4294901758 (.E [1,0,1,1]) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.S 1 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.S 0 1073641500 (.S 1 1073641500 (.S 3 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,2]) (.E [0,0,0,0]))) (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.S 1 1023 (.S 2 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]) (.S 0 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]) (.S 2 31 (.S 0 31 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 0 31 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))))) (.S 2 1023 (.S 0 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]) (.S 1 31 (.S 0 31 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 0 31 (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))))) (.S 0 1023 (.S 1 31 (.S 2 31 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 2 31 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))) (.S 1 31 (.S 2 31 (.S 0 31 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 1 (.S 2 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))) (.S 0 31 (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 1 (.S 0 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 3 (.S 0 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 1 1 (.S 0 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))) (.S 2 31 (.S 0 31 (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 1 (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 1 (.S 2 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 1 (.S 0 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 2 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 1 (.S 0 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))))) (.S 0 31 (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 3 (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 0 1 (.S 1 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 1 (.S 2 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 2 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 3 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 3 (.S 0 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 1 1 (.S 0 3 (.S 2 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 0 1 (.S 2 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))))))) (.S 3 448 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 1023 (.E [0,0,0,0,0,0,0,0,8]) (.S 0 1023 (.E [0,0,0,0,0,0,0,0,8]) (.S 2 31 (.S 0 31 (.E [0,0,0,0,0,0,0,0,8]) (.S 2 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 0 31 (.S 0 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 1 (.S 2 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0]))) (.S 0 3 (.E [0,0,0,0,0,0,0,0,8]) (.S 0 1 (.S 2 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0]))))))))) (.S 1 1073641500 (.S 3 448 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 1023 (.E [0,0,0,0,0,0,0,0,8]) (.S 2 1023 (.E [0,0,0,0,0,0,0,0,8]) (.S 1 31 (.S 2 31 (.E [0,0,0,0,0,0,0,0,8]) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 1 (.S 2 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0])))) (.S 2 31 (.S 1 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 1 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,8]))) (.S 1 3 (.E [0,0,0,0,0,0,0,0,8]) (.S 1 1 (.S 2 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0])))))))) (.E [0,0,0,0,8,8,0,8,8]))) (.S 0 1073641500 (.S 1 1073641500 (.S 3 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 1023 (.E [0,0,0,0,0,0,0,0,8]) (.S 0 1023 (.E [0,0,0,0,0,0,0,0,8]) (.S 1 31 (.S 0 31 (.E [0,0,0,0,0,0,0,0,8]) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 1 (.S 0 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0])))) (.S 0 31 (.S 0 3 (.E [0,0,0,0,0,0,0,0,8]) (.S 0 1 (.S 1 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 1 (.S 0 3 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 1 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0])))))))) (.E [0,0,0,0,8,8,0,8,8])) (.E [8,8,8,8,8,8,8,8,8]))) (.S 2 4294901758 (.S 0 1073641500 (.S 2 1073641500 (.S 3 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 31 (.E [0,0,0,0,0,0,0,0,2]) (.S 0 31 (.E [0,0,0,0,0,0,0,0,8]) (.E [0,0,0,0,0,0,0,0,0])))))) (.E [0,0,0,0,8,8,0,8,8])) (.E [8,8,8,8,8,8,8,8,8])) (.E [8,0,8,8]))) (.S 1 4294901758 (.S 2 4294901758 (.S 1 1073641500 (.S 2 1073641500 (.S 3 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 31 (.E [0,0,0,0,0,0,0,0,1]) (.S 2 31 (.E [0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,0])))))) (.E [0,0,0,0,8,8,0,8,8])) (.E [8,8,8,8,8,8,8,8,8])) (.E [8,0,8,8])) (.S 2 4294901758 (.E [8,8,0,8]) (.L 8)))), (.S 3 4294504504 (.E [0,0,0,0]) (.L 4)), (.S 0 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.L 4)) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [2,2,2,2]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [4,4,4,4]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 0)), (.S 0 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 1 384 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2])) (.S 2 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.E [0,0,0,0])) (.E [0,0,0,4])) (.S 3 4294901758 (.S 3 1073641500 (.E [0,0,0,0]) (.L 0)) (.L 0))), (.S 1 4294901758 (.E [1,1,1,1]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 3 4294504504 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.L 4)) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [4,4,4,4]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,4]) (.L 0)), (.S 1 4294901758 (.S 3 4294504504 (.S 1 1073641500 (.S 0 384 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])) (.S 2 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.E [0,0,0,0])) (.E [0,0,0,4])) (.S 3 4294901758 (.S 3 1073641500 (.E [0,0,0,0]) (.L 0)) (.L 0))), (.S 0 4294901758 (.S 1 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.E [4,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.E [4,0,0,0,0,0,0,0,0]) (.L 4)) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.E [0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,4,0,0,0,0]) (.L 4)) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.L 2)) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 4))), (.S 0 4294901758 (.S 1 4294901758 (.S 3 4294504504 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.S 1 4294901758 (.E [0,0,0,0]) (.L 0))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,4]) (.L 4)) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.S 3 31 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 3 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))) (.S 2 448 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 1 1073641500 (.S 2 448 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,4]))) (.E [0,0,0,0,0,0,0,0,4])) (.S 3 4294901758 (.S 0 1073641500 (.S 3 1073641500 (.S 2 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.L 4)) (.S 3 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 0))) (.L 4))) (.S 1 4294901758 (.S 3 4294901758 (.S 1 1073641500 (.S 3 1073641500 (.S 2 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.L 4)) (.S 3 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 0))) (.L 4)) (.S 3 4294901758 (.S 3 1073641500 (.E [0,0,0,0]) (.L 0)) (.L 0)))), (.S 2 4294901758 (.E [1,1,1,1]) (.L 0)), (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 2 4294901758 (.E [2,2,2,2]) (.L 0)), (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 2 4294901758 (.S 3 4294504504 (.S 2 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.L 2)) (.L 2)) (.L 0)), (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 2 4294901758 (.E [0,0,0,2]) (.L 0)), (.S 2 4294901758 (.S 3 4294504504 (.S 2 1073641500 (.S 0 384 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])) (.S 1 384 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2]) (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.E [0,0,0,0])) (.E [0,0,0,2])) (.S 3 4294901758 (.S 3 1073641500 (.E [0,0,0,0]) (.L 0)) (.L 0)))] = true := by decide +kernel
theorem partI2_149_ok : checkPartI2Cert [1, 2, 4, 16] [(.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,2])) (.S 1 4294901758 (.E [0,0,0,1]) (.L 0))), (.S 2 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 3 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 3 4294504504 (.E [0,0,0,0]) (.L 0)) (.L 0)), (.S 2 4294901758 (.S 3 4294504504 (.S 2 1073641500 (.S 2 759876 (.S 3 759876 (.E [0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,1])) (.E [0,0,0,0])) (.L 1)) (.S 3 4294901758 (.E [0,0,0,4]) (.L 0))), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.S 2 4294901758 (.S 3 3112206368 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0))) (.S 2 4294901758 (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0))), (.S 3 4294504504 (.E [0,0,0,0]) (.L 0)), (.S 2 4294901758 (.S 3 4294504504 (.E [0,0,0,2]) (.L 2)) (.L 2)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.L 2)), (.S 0 4294901758 (.E [8,0,0,0]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,8,0,0,0,0]) (.L 8)) (.L 9)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,8]) (.L 10)) (.L 9)), (.S 0 4294901758 (.E [0,0,0,8]) (.L 8)), (.S 0 4294901758 (.E [8,0,8,8]) (.L 8)), (.S 0 4294901758 (.E [0,0,8,8]) (.L 9)), (.S 0 4294901758 (.E [0,0,8,8]) (.L 9)), (.S 0 4294901758 (.S 1 4294901758 (.E [8,8,8,8,8,8,8,8,8]) (.L 10)) (.L 9)), (.S 0 4294901758 (.S 3 4294504504 (.E [0,0,0,0]) (.L 4)) (.L 4)), (.S 1 4294901758 (.S 3 4294504504 (.E [0,0,0,4]) (.L 5)) (.L 5)), (.S 0 4294901758 (.E [4,0,0,0]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,4,0,0,0,0]) (.L 4)) (.L 5)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [4,4,4,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,4,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.E [0,0,0,4]) (.L 4)), (.S 0 4294901758 (.S 1 4294901758 (.S 3 4294504504 (.S 0 1073641500 (.S 1 1073641500 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])) (.E [0,0,0,0,0,0,0,0,4])) (.E [0,0,0,0,0,0,0,0,4])) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,6]) (.L 8))) (.S 1 4294901758 (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,5]) (.L 8)) (.L 6))), (.S 2 4294901758 (.S 3 4294504504 (.E [0,0,0,0]) (.L 2)) (.L 2)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,2]) (.L 2)), (.S 0 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.E [0,0,0,0,0,0,0,0,2]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,2])) (.S 2 4294901758 (.E [0,0,0,2]) (.L 4))), (.S 1 4294901758 (.E [1,1,1,1]) (.L 2)), (.S 1 4294901758 (.E [0,0,1,1]) (.L 2)), (.S 1 4294901758 (.E [0,0,1,1]) (.L 2)), (.S 1 4294901758 (.E [0,0,1,1]) (.L 2)), (.S 1 4294901758 (.E [0,0,0,1]) (.L 1)), (.S 1 4294901758 (.E [1,0,0,0]) (.L 2)), (.S 1 4294901758 (.E [0,0,0,1]) (.L 1)), (.S 1 4294901758 (.E [0,0,0,1]) (.L 1)), (.S 1 4294901758 (.E [0,0,0,1]) (.L 2)), (.S 1 4294901758 (.E [0,0,0,1]) (.L 2)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,1,0,0,0,0]) (.L 4)) (.L 3)), (.S 1 4294901758 (.E [0,0,0,1]) (.L 2)), (.S 1 4294901758 (.E [0,0,0,1]) (.L 1)), (.S 1 4294901758 (.E [0,0,0,1]) (.L 2)), (.S 1 4294901758 (.E [0,0,0,1]) (.L 1)), (.S 1 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 1 1073641500 (.S 2 1073641500 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])) (.E [0,0,0,0,0,0,0,0,1])) (.E [0,0,0,0,0,0,0,0,1])) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,5]) (.L 8))) (.S 2 4294901758 (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,3]) (.L 8)) (.L 5))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,1]) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,1]) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,1]) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0])) (.S 1 4294901758 (.E [0,0,0,1]) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,2])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.S 3 65535 (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,2])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,2])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,2])) (.S 1 4294901758 (.E [0,0,0,0]) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,2])) (.S 1 4294901758 (.E [0,0,0,1]) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,2])) (.S 1 4294901758 (.E [0,0,0,1]) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4))) (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 4)) (.L 3))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,2])) (.S 1 4294901758 (.E [0,0,0,1]) (.L 3))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,2])) (.S 1 4294901758 (.E [0,0,0,1]) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,2])) (.S 1 4294901758 (.E [0,0,0,1]) (.L 2))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,2])) (.S 1 4294901758 (.E [0,0,0,1]) (.L 3))), (.S 0 4294901758 (.S 1 4294901758 (.S 2 4294901758 (.S 3 65535 (.S 3 255 (.S 2 32767 (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 0 32767 (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 1 32767 (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))))))))) (.S 3 255 (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 2 15 (.S 0 127 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 15 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))))) (.S 3 15 (.S 2 32767 (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.S 0 32767 (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))) (.S 3 3 (.S 2 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.S 1 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])))) (.S 3 1 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8])))))) (.S 3 4294901758 (.S 3 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 4294901758 (.S 3 4294901758 (.S 3 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2])) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)))) (.S 1 4294901758 (.S 2 4294901758 (.S 3 4294901758 (.S 3 32767 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])) (.E [0,0,0,0,0,0,0,0,0])) (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 8))) (.S 2 4294901758 (.S 3 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 8)) (.L 6))))] = true := by decide +kernel
theorem partI2_63_ok : checkPartI2Cert [1, 4, 24] [(.S 2 24897651072 (.S 2 2 (.L 0) (.E [0,0,0,0])) (.S 0 24 (.S 1 28 (.S 2 66912224 (.S 2 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 1 6 (.S 2 16 (.L 0) (.L 0)) (.S 2 16 (.L 0) (.L 0)))) (.S 2 80 (.L 0) (.E [0,0,0,0]))) (.S 1 24 (.S 0 4 (.S 2 66912224 (.S 2 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 16 (.L 0) (.L 0))) (.S 2 80 (.L 0) (.E [0,0,0,0]))) (.S 2 80 (.L 0) (.S 2 4095 (.L 0) (.S 2 63 (.L 0) (.L 0))))))), (.S 2 34356036088 (.S 2 6079024 (.S 2 2 (.L 0) (.E [0,0,0,0])) (.S 1 24 (.S 0 484 (.S 2 10 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 10 (.L 0) (.E [0,0,0,0]))) (.S 2 10 (.L 0) (.E [0,0,0,0])))) (.L 0)), (.S 2 34359214078 (.S 2 6224478400 (.S 0 3112206368 (.S 2 2 (.L 0) (.S 2 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 1 24 (.S 2 2 (.L 0) (.S 2 15 (.L 0) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 2 (.L 0) (.S 2 15 (.L 0) (.E [0,0,0,0]))))) (.S 0 3112206368 (.S 1 24 (.S 2 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 40 (.L 0) (.S 2 2047 (.L 0) (.S 2 31 (.L 0) (.E [0,0,0,0]))))) (.S 1 24 (.S 2 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 40 (.L 0) (.E [0,0,0,0]))))) (.L 0)), (.S 1 384 (.E [0,0,0,0]) (.L 0)), (.S 1 4294504504 (.S 1 759876 (.S 2 15 (.E [0,0,0,0]) (.S 0 16 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 3 (.L 0) (.S 0 8 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1 (.L 0) (.E [0,0,0,4])))))) (.S 0 24 (.S 2 484 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.S 2 15 (.L 0) (.S 2 3 (.L 0) (.E [0,0,0,0]))))) (.L 0)), (.S 2 34356036088 (.S 2 6079024 (.S 2 2 (.L 0) (.S 2 15 (.L 0) (.E [0,0,0,0]))) (.S 0 24 (.S 1 484 (.S 2 10 (.L 0) (.S 2 63 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 10 (.L 0) (.E [0,0,0,0]))) (.S 2 10 (.L 0) (.S 2 63 (.E [0,0,0,0]) (.S 0 4 (.E [0,0,0,0]) (.E [0,0,0,0])))))) (.L 0)), (.S 2 34359214078 (.S 2 6224478400 (.S 1 3112206368 (.S 2 2 (.L 0) (.S 2 15 (.L 0) (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.L 4))))) (.S 0 24 (.S 2 2 (.L 0) (.S 2 15 (.L 0) (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.L 4))))) (.S 2 2 (.L 0) (.S 2 15 (.L 0) (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.L 4))))))) (.S 1 3112206368 (.S 0 24 (.S 2 40 (.L 0) (.S 2 2047 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 31 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 7 (.L 0) (.S 2 1 (.L 0) (.L 0)))))) (.S 2 40 (.L 0) (.S 2 2047 (.E [0,0,0,0]) (.S 2 31 (.E [0,0,0,0]) (.S 0 4 (.S 2 7 (.L 0) (.S 2 1 (.L 0) (.L 0))) (.S 2 7 (.L 0) (.S 2 1 (.L 0) (.L 0)))))))) (.S 0 24 (.S 2 40 (.L 0) (.S 2 2047 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 31 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 2 40 (.L 0) (.S 2 2047 (.E [0,0,0,0]) (.S 2 31 (.E [0,0,0,0]) (.S 0 4 (.E [0,0,0,0]) (.S 2 7 (.L 0) (.S 2 1 (.L 0) (.L 0)))))))))) (.L 0)), (.S 0 4294504504 (.S 1 384 (.E [0,0,0,0,0,0,0,0,2]) (.S 2 384 (.L 4) (.E [0,0,0,2]))) (.S 1 384 (.L 2) (.S 2 384 (.L 4) (.L 2)))), (.S 1 4294504504 (.S 0 384 (.E [0,0,0,0,0,0,0,0,1]) (.S 2 384 (.L 4) (.E [0,0,0,1]))) (.S 0 384 (.L 1) (.S 2 384 (.L 4) (.L 1)))), (.S 0 4294901758 (.S 1 4294504504 (.S 0 1073641500 (.S 2 15 (.S 1 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 31 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])))) (.S 2 3 (.S 1 1023 (.S 0 1023 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 0 1023 (.S 1 31 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,4])))) (.S 2 448 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 1023 (.E [0,0,0,0]) (.S 1 31 (.E [0,0,0,0]) (.S 1 3 (.E [0,0,0,0]) (.S 1 1 (.E [0,0,0,0]) (.E [0,0,0,0]))))))) (.S 0 1073641500 (.S 2 384 (.L 4) (.S 0 1023 (.E [0,0,0,0]) (.S 0 31 (.E [0,0,0,0]) (.S 0 3 (.E [0,0,0,0]) (.S 0 1 (.E [0,0,0,0]) (.E [0,0,0,0])))))) (.S 2 448 (.L 4) (.E [0,0,0,0])))) (.S 1 4294901758 (.S 1 1073641500 (.S 2 384 (.L 4) (.E [0,0,0,1])) (.S 2 448 (.L 4) (.L 1))) (.S 2 384 (.L 0) (.L 0)))), (.S 2 34356036088 (.S 0 384 (.S 2 42 (.L 0) (.S 2 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 31 (.L 0) (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.S 2 1 (.L 0) (.L 0))))))) (.S 1 384 (.S 2 42 (.L 0) (.S 2 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 31 (.L 0) (.E [0,0,0,0,0,0,0,0,2])))) (.S 2 42 (.L 0) (.S 2 1023 (.E [0,0,0,0]) (.S 2 31 (.L 0) (.E [0,0,0,0])))))) (.L 2)), (.S 2 34359214078 (.S 2 8589132028 (.S 0 4294504504 (.S 2 42 (.L 0) (.S 2 1023 (.S 2 31 (.E [0,0,0,0,0,0,0,0,2]) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 31 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.S 2 1 (.L 0) (.L 4))))))) (.S 1 384 (.S 2 42 (.L 0) (.S 2 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 31 (.L 0) (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.E [0,0,0,0,0,0,0,0,6])))))) (.S 2 42 (.L 0) (.S 2 1023 (.E [0,0,0,0]) (.S 2 31 (.L 0) (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.E [0,0,0,4])))))))) (.E [0,0,0,2])) (.L 2)), (.S 2 34359214078 (.S 2 8589132028 (.S 1 4294504504 (.S 2 42 (.L 0) (.S 2 1023 (.S 2 31 (.E [0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 31 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.S 2 1 (.L 0) (.L 4))))))) (.S 0 384 (.S 2 42 (.L 0) (.S 2 1023 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 31 (.L 0) (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.E [0,0,0,0,0,0,0,0,5])))))) (.S 2 42 (.L 0) (.S 2 1023 (.E [0,0,0,0]) (.S 2 31 (.L 0) (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.E [0,0,0,4])))))))) (.E [0,0,0,1])) (.L 1)), (.S 2 34359214078 (.S 0 4294901758 (.S 2 168 (.L 0) (.S 2 32767 (.S 2 127 (.S 2 7 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 3 (.S 2 1 (.E [0,0,0,0,0,0,0,0,4]) (.L 0)) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 15 (.S 1 65535 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))) (.S 2 3 (.S 2 1 (.E [0,0,0,0,0,0,0,0,4]) (.L 0)) (.L 0)))) (.S 2 127 (.S 2 7 (.S 2 1 (.E [0,0,0,0,0,0,0,0,0]) (.S 1 65535 (.E [0,0,0,0,0,0,0,0,0]) (.S 0 32767 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 1 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0]))))) (.L 0)) (.S 2 15 (.S 2 3 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.L 4))))))) (.S 1 4294901758 (.S 2 168 (.L 0) (.S 2 32767 (.E [0,0,0,0,0,0,0,0,1]) (.S 2 127 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 15 (.E [0,0,0,0,0,0,0,0,0]) (.S 2 3 (.L 0) (.S 2 1 (.L 0) (.L 4))))))) (.S 2 168 (.L 0) (.S 2 32767 (.E [0,0,0,0]) (.S 2 127 (.L 0) (.E [0,0,0,0])))))) (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 2)) (.L 1)))] = true := by decide +kernel
theorem partI2_58_ok : checkPartI2Cert [1, 28] [(.S 1 15 (.L 0) (.S 0 16 (.E [0,0,0,0]) (.S 1 3 (.L 0) (.S 0 8 (.E [0,0,0,0]) (.S 1 1 (.L 0) (.L 0)))))), (.S 1 24897651072 (.S 1 2 (.L 0) (.S 1 15 (.L 0) (.S 1 3 (.L 0) (.S 1 1 (.L 0) (.L 2))))) (.S 0 24 (.S 1 80 (.L 0) (.S 1 4095 (.E [0,0,0,0]) (.E [0,0,0,0]))) (.S 1 80 (.L 0) (.S 1 4095 (.S 1 63 (.S 1 7 (.L 0) (.S 1 1 (.L 0) (.L 0))) (.L 0)) (.S 1 63 (.L 0) (.L 0)))))), (.S 0 384 (.L 1) (.S 1 384 (.L 0) (.L 1))), (.S 0 4294504504 (.S 1 15 (.E [0,0,0,0]) (.S 1 3 (.S 0 1023 (.E [0,0,0,0]) (.S 0 31 (.E [0,0,0,0]) (.S 0 3 (.E [0,0,0,0]) (.S 0 1 (.E [0,0,0,0]) (.E [0,0,0,0]))))) (.S 1 1 (.E [0,0,0,0]) (.S 1 1 (.L 2) (.L 0))))) (.S 1 384 (.L 0) (.S 1 7 (.L 0) (.S 0 3840 (.E [0,0,0,0]) (.L 0))))), (.S 1 34356036088 (.S 1 42 (.L 0) (.S 1 1023 (.E [0,0,0,1]) (.S 1 31 (.L 0) (.S 1 3 (.L 0) (.S 1 1 (.L 0) (.E [0,0,0,2])))))) (.S 0 384 (.L 1) (.S 1 63 (.L 0) (.S 0 112 (.E [0,0,0,1]) (.L 1))))), (.S 1 34359214078 (.S 1 168 (.L 0) (.S 1 32767 (.S 1 127 (.S 1 7 (.E [0,0,0,0]) (.S 1 3 (.L 0) (.L 0))) (.S 1 15 (.E [0,0,0,0]) (.L 0))) (.S 1 127 (.E [0,0,0,0]) (.S 1 15 (.L 0) (.S 1 3 (.L 0) (.S 1 1 (.L 0) (.L 2))))))) (.S 0 4294901758 (.S 1 1 (.L 0) (.E [0,0,0,0])) (.L 0)))] = true := by decide +kernel
theorem partI2_109_ok : checkPartI2Cert [1, 2, 24] [(.S 2 24897651072 (.S 2 2 (.L 0) (.L 0)) (.S 0 24 (.S 1 28 (.S 2 66912224 (.S 2 2 (.L 0) (.L 0)) (.S 1 6 (.S 2 16 (.L 0) (.L 0)) (.S 2 16 (.L 0) (.L 0)))) (.S 2 80 (.L 0) (.L 0))) (.S 1 24 (.S 0 4 (.S 2 66912224 (.S 2 2 (.L 0) (.L 0)) (.S 2 16 (.L 0) (.L 0))) (.S 2 80 (.L 0) (.L 0))) (.S 2 80 (.L 0) (.L 0))))), (.S 2 34356036088 (.S 2 6079024 (.S 2 2 (.L 0) (.E [0,0,0,0])) (.S 1 24 (.S 0 484 (.S 2 10 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 10 (.L 0) (.E [0,0,0,0]))) (.S 2 10 (.L 0) (.E [0,0,0,0])))) (.L 0)), (.S 2 34359214078 (.S 2 6224478400 (.S 0 3112206368 (.S 2 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 1 24 (.S 2 2 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 2 (.L 0) (.E [0,0,0,0])))) (.S 0 3112206368 (.S 1 24 (.S 2 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 40 (.L 0) (.S 2 2047 (.L 0) (.E [0,0,0,0])))) (.S 1 24 (.S 2 40 (.L 0) (.E [0,0,0,0,0,0,0,0,0])) (.S 2 40 (.L 0) (.E [0,0,0,0]))))) (.L 0)), (.S 0 4294901758 (.S 1 4294504504 (.S 0 1073641500 (.E [0,0,0,0,0,0,0,0,0]) (.E [0,0,0,0])) (.S 0 1073641500 (.E [0,0,0,0]) (.L 0))) (.L 1))] = true := by decide +kernel
theorem partI2_154_ok : checkPartI2Cert [9, 2, 4, 16] [(.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 2)), (.S 1 4294901758 (.E [0,0,0,1]) (.L 2)), (.S 1 4294901758 (.S 2 4294901758 (.S 3 4294504504 (.S 1 1073641500 (.S 2 1073641500 (.S 3 1023 (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) (.E [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])) (.E [0,0,0,0,0,0,0,0,1])) (.E [0,0,0,0,0,0,0,0,1])) (.E [0,0,0,0,0,0,0,0,0])) (.E [0,0,0,5])) (.S 2 4294901758 (.E [0,0,0,3]) (.L 6))), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 2)) (.L 1))] = true := by decide +kernel
theorem partI2_22_ok : checkPartI2Cert [2, 4, 16] [(.S 0 3112206368 (.E [0,0,0,0]) (.L 0)), (.S 0 3112206368 (.E [0,0,0,0]) (.L 4)), (.S 1 3112206368 (.E [0,0,0,0]) (.L 0)), (.S 1 3112206368 (.E [0,0,0,0]) (.L 4)), (.S 0 384 (.L 1) (.L 0)), (.S 0 384 (.E [0,0,0,0]) (.L 0)), (.S 0 384 (.E [0,0,0,1]) (.S 2 384 (.L 4) (.L 0))), (.S 1 384 (.E [0,0,0,2]) (.S 2 384 (.L 4) (.L 0))), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0))] = true := by decide +kernel
theorem partI2_127_ok : checkPartI2Cert [5, 2, 8, 16] [(.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 2)) (.L 1)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0)), (.S 1 4294901758 (.S 2 4294901758 (.E [0,0,0,0,0,0,0,0,32]) (.L 36)) (.L 34)), (.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 2)) (.L 1))] = true := by decide +kernel
theorem partI2_164_ok : checkPartI2Cert [1, 2, 12, 16] [(.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 2)) (.L 1)), (.S 0 4294901758 (.E [0,0,0,0]) (.L 0))] = true := by decide +kernel
theorem partI2_62_ok : checkPartI2Cert [1, 20, 8] [(.S 0 4294901758 (.S 1 4294901758 (.E [0,0,0,0,0,0,0,0,0]) (.L 0)) (.L 0))] = true := by decide +kernel
theorem partI2_122_ok : checkPartI2Cert [5, 10, 16] [] = true := by decide +kernel
theorem partI2_161_ok : checkPartI2Cert [17, 2, 12] [] = true := by decide +kernel
theorem partI2_107_ok : checkPartI2Cert [17, 2, 8] [] = true := by decide +kernel
theorem partI2_152_ok : checkPartI2Cert [9, 18, 4] [] = true := by decide +kernel
theorem partI2_33_ok : checkPartI2Cert [2, 20, 8] [] = true := by decide +kernel
theorem partI2_150_ok : checkPartI2Cert [9, 2, 4] [] = true := by decide +kernel
theorem partI2_25_ok : checkPartI2Cert [10, 20] [] = true := by decide +kernel
theorem partI2_86_ok : checkPartI2Cert [19, 12] [] = true := by decide +kernel
theorem partI2_119_ok : checkPartI2Cert [5, 10] [] = true := by decide +kernel
theorem partI2_2_ok : checkPartI2Cert [12, 16] [] = true := by decide +kernel
theorem partI2_21_ok : checkPartI2Cert [2, 20] [] = true := by decide +kernel
theorem partI2_45_ok : checkPartI2Cert [21, 8] [] = true := by decide +kernel
theorem partI2_69_ok : checkPartI2Cert [3, 24] [] = true := by decide +kernel
theorem partI2_82_ok : checkPartI2Cert [27, 4] [] = true := by decide +kernel
theorem partI2_132_ok : checkPartI2Cert [9, 6] [] = true := by decide +kernel
theorem partI2_52_ok : checkPartI2Cert [9, 4] [] = true := by decide +kernel

end Koala6976.Band2351.RescueTables

end

-- merged module: Band2351_CaseI2
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

namespace Koala6976.Band2351.RescueTables
open B2351

theorem caseI2_all_ok (part : List ℕ) (hpart : part ∈ allPartitions)
    (hmask dmask w4f d4f : ℕ)
    (hhm : hmask < 1 <<< part.length) (hdm : dmask < 1 <<< part.length)
    (hsub : (dmask &&& hmask) = dmask)
    (hw4 : w4f < part.length) (hd4 : d4f < part.length) :
    ComboI2CertOk part
      ((prunedProfs (nonaffMask part) (slotsMaskOf part hmask) (slotsMaskOf part dmask)).map
        (mkFastProf (nonaffMask part)))
      hmask dmask w4f d4f := by
  unfold allPartitions at hpart
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_0_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_1_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_2_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_3_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_4_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_5_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_6_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_7_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_8_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_9_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_10_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_11_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_12_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_13_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_14_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_15_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_16_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_17_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_18_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_19_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_20_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_21_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_22_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_23_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_24_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_25_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_26_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_27_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_28_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_29_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_30_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_31_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_32_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_33_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_34_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_35_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_36_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_37_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_38_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_39_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_40_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_41_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_42_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_43_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_44_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_45_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_46_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_47_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_48_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_49_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_50_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_51_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_52_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_53_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_54_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_55_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_56_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_57_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_58_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_59_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_60_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_61_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_62_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_63_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · by_cases hhm_0 : hmask < 15
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_64_h0_15_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · have hhmeq : hmask = 15 := by simp at hhm hdm hw4 hd4; omega
      subst hhmeq
      by_cases hdm_0 : dmask < 13
      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h15_d0_13_ok (by omega) hdm_0 hsub hw4 hd4
      · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_64_h15_d13_16_ok (by omega) hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_65_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_66_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_67_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_68_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_69_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_70_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_71_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_72_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_73_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_74_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_75_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_76_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_77_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_78_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_79_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_80_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_81_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_82_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_83_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_84_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_85_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_86_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_87_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_88_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_89_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_90_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_91_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_92_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_93_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_94_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_95_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_96_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_97_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_98_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_99_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_100_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_101_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_102_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_103_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_104_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_105_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_106_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_107_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_108_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_109_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_110_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_111_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_112_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_113_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_114_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_115_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_116_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_117_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_118_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_119_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_120_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_121_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_122_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_123_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_124_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_125_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_126_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_127_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_128_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_129_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_130_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_131_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_132_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_133_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_134_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_135_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_136_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_137_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_138_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_139_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_140_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_141_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_142_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_143_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_144_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_145_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_146_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_147_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_148_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_149_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_150_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_151_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_152_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_153_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_154_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_155_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_156_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_157_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_158_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_159_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_160_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_161_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_162_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_163_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_164_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_165_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_166_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_167_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_168_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · exact comboI2CertOk_of_checkPartI2Cert partI2_169_ok hhm hdm hsub hw4 hd4
  rcases List.mem_cons.mp hpart with rfl | hpart
  · by_cases hhm_0 : hmask < 23
    · exact comboI2CertOk_of_checkPartI2CertRange partI2_170_h0_23_ok (by omega) hhm_0 hdm hsub hw4 hd4
    · by_cases hhm_1 : hmask < 24
      · have hhmeq : hmask = 23 := by simp at hhm hdm hw4 hd4; omega
        subst hhmeq
        by_cases hdm_0 : dmask < 23
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h23_d0_23_ok (by omega) hdm_0 hsub hw4 hd4
        · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h23_d23_32_ok (by omega) hdm hsub hw4 hd4
      · by_cases hhm_2 : hmask < 29
        · exact comboI2CertOk_of_checkPartI2CertRange partI2_170_h24_29_ok (by omega) hhm_2 hdm hsub hw4 hd4
        · by_cases hhm_3 : hmask < 30
          · have hhmeq : hmask = 29 := by simp at hhm hdm hw4 hd4; omega
            subst hhmeq
            by_cases hdm_0 : dmask < 26
            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d0_26_ok (by omega) hdm_0 hsub hw4 hd4
            · exact comboI2CertOk_of_checkPartI2CertRangeD partI2_170_h29_d26_32_ok (by omega) hdm hsub hw4 hd4
          · exact comboI2CertOk_of_checkPartI2CertRange partI2_170_h30_32_ok (by omega) hhm hdm hsub hw4 hd4
  cases hpart

end Koala6976.Band2351.RescueTables

end

-- merged module: Band2351_NearModel
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

/-!
# Complete Near-Model Closure on `[2351, 2428]` (`Band2351_NearModel`)

Assembles all 5 helper classifications, canonical RGS partition, Branch 1 (`m = 0`),
Case II (`m = 1, part = [31]`), `H1'` Subcase 2 (`buildRows_h1p_k0_dp` & `buildRows_h1p_two`),
Case I-1 (`m = 1, part = [smask], smask ≤ 30`), and Case I-2 (`2 ≤ m`, ALL 171 partitions
via certified `caseI2_all_ok`) into the unconditional theorem:
```lean
theorem Koala6976.Band2351.NearModel.count ... : Γ.card ≤ 274800650880719608
```
-/

namespace Koala6976.Band2351.NearModel
open B2351
noncomputable section

open Finset Polynomial
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL poleProduct)
open K1_14_2 (UsesSeed toJet eval_toJet)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open B2351.Lower6960.Far6969RescueGeometry (Model Family word)
open PrefixRows (Common)
open Koala6976.Band2351.Helper5
  (helperBank helperCutoff helperReserve)
open Koala6976.Band2351.HelperForbid (forbidCutoff affineCap)
open Koala6976.Band2351.HelperForbid2 (IsHeavy IsDeep auxBank1 aux1Cutoff aux1Reserve)
open Koala6976.Band2351.NormalMerge (NormalPiece)
open Koala6976.Band2351.RescueSpecs (fitsAnyBook)
open Koala6976.Band2351.RescuePlans (StageId stageOfId)
open Koala6976.Band2351.RescueTables
  (ProfId profParams profNaMask profHvyMask profDpMask profKillMask profIsH1p
   fastFitsAnyBook fitsAnyBook_of_fast fitsAnyBook_mono
   Box ChoiceRec boxSummary pickChoices affineFeeK affFeeForMask sumBoxesMask
   profClosesConcrete exists_of_coversChoices coversChoices
   max5 isRGS smaskForPrime partOfRGS nonaffMask slotsMaskOf smaxMask heavyMinOf isDeepOf
   pairEdge5B lightPerA light_base_nonempty heavyIvls upgradeIvl upgradeIvl_spec
   branch1_ok CaseIIRec caseIIEntries caseIIOneOk caseII_all_ok caseII_covers_all
   checkCaseI1One caseI1_all_ok choiceFitsProf pairFitsProf
   h1pS2_deep_ok h1pS2_hvy_caseA_ok h1pS2_hvy_caseB_ok
   prunedProfs prunedProfs_allowed profAllowedFor
   partSetsExp upFnForPart allPartitions rgs_mem_allPartitions
   mkFastProf ComboI2CertOk exists_prof_of_comboI2CertOk caseI2_all_ok)
open Koala6976.Band2351.ProfBridge (profOf count_of_fitsAnyBook_pid)
open Koala6976.Band2351.Slots
  (HelperKind classifyHelper common_of_associated isRelPrime_of_not_associated
   avoids_helper_of_not_associated exists_atMostOne_fail
   SlotData buildRows_general buildRows_h1p_k0_dp buildRows_h1p_two)
open Koala6976.Band2351.PieceBridge
  (zeroSet avoids_stageAllowedTight piece_of_entryOk
   heavyMinOf_le_of_isHeavy isDeepOf_eq_true_iff
   piece_of_light_mem choiceRec_of_light piece_of_heavy_upgraded choiceRec_of_heavy)
open scoped Classical BigOperators

/-! ### 1. Pure Combinatorial & Kernel Helper Lemmas -/

private def hkEx {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L} {k : Fin 5} :
    HelperKind Crt word k → Jet
  | .unit _ => 1
  | .aff G .. => G
  | .nonaff G .. => G

private theorem zeroSet_one_empty {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ) :
    zeroSet F 1 = ∅ := by
  ext γ
  simp only [zeroSet, mem_filter, notMem_empty, iff_false, not_and]
  intro _
  rw [← eval_toJet, map_one, map_one]
  exact one_ne_zero

private theorem usesSeed_of_sd1 {G : Jet} (sd1 : 1 ≤ seedDegree G) : UsesSeed G := by
  by_contra hno
  have h0 : seedDegree G = 0 :=
    Nat.le_zero.mp ((K1_14_2_2_2_1.seedDegree_le G 0).2 fun j' i' => by
      by_contra hpos; exact hno ⟨j', i', by omega⟩)
  omega

private theorem testBit_eq_true_iff_bit1 (x i : ℕ) :
    x.testBit i = true ↔ ((x >>> i) &&& 1) = 1 := by
  rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (x >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
  constructor
  · intro h; simp only [bne_iff_ne] at h; omega
  · intro h; simp [h]

private theorem smaxMask_of_forbid {smask a s : ℕ} (hs56 : s ≤ 56)
    (hforb : ∀ k : Fin 5, ((smask >>> k.val) &&& 1) = 1 → s < forbidCutoff k a) :
    s ≤ smaxMask smask a := by
  unfold smaxMask
  have hb (k : Fin 5) :
      s ≤ (if (smask &&& (1 <<< k.val)) != 0 then forbidCutoff k a - 1 else 56) := by
    split_ifs with h
    · have h1 : ((smask >>> k.val) &&& 1) = 1 := by
        have hne : smask &&& (1 <<< k.val) ≠ 0 := by simpa using h
        rw [← testBit_eq_true_iff_bit1]
        by_contra hnt
        have htest : smask.testBit k.val = false := by cases h' : smask.testBit k.val <;> simp_all
        apply hne
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft]
        by_cases heq : i = k.val
        · subst heq; simp [htest]
        · by_cases hge : k.val ≤ i
          · rcases Nat.exists_eq_succ_of_ne_zero (by omega : i - k.val ≠ 0) with ⟨d, hd⟩
            simp [hge, hd, Nat.testBit_succ]
          · simp [hge]
      have := hforb k h1
      omega
    · omega
  have h0 : s ≤ (if (smask &&& 1) != 0 then forbidCutoff 0 a - 1 else 56) := hb 0
  have h1 : s ≤ (if (smask &&& 2) != 0 then forbidCutoff 1 a - 1 else 56) := hb 1
  have h2 : s ≤ (if (smask &&& 4) != 0 then forbidCutoff 2 a - 1 else 56) := hb 2
  have h3 : s ≤ (if (smask &&& 8) != 0 then forbidCutoff 3 a - 1 else 56) := hb 3
  have h4 : s ≤ (if (smask &&& 16) != 0 then forbidCutoff 4 a - 1 else 56) := hb 4
  exact le_min h0 (le_min h1 (le_min h2 (le_min h3 h4)))

private theorem bit_of_sub {a b : ℕ} (hsub : (a &&& b) = a) (k : Fin 5)
    (hka : ((a >>> k.val) &&& 1) = 1) : ((b >>> k.val) &&& 1) = 1 := by
  have hta : a.testBit k.val = true := (testBit_eq_true_iff_bit1 a k.val).mpr hka
  have htb : b.testBit k.val = true := by
    have := congrArg (fun n => n.testBit k.val) hsub
    rw [Nat.testBit_and, hta, Bool.true_and] at this
    exact this
  exact (testBit_eq_true_iff_bit1 b k.val).mp htb

private theorem affineFeeOf_cap (k : Fin 5) :
    Band2351.Wide.affineFeeOf (affineCap k) ≤ affineFeeK k.val := by
  fin_cases k <;> decide

private theorem affineCap_bounds (k : Fin 5) : 1 ≤ affineCap k ∧ affineCap k ≤ 56 := by
  fin_cases k <;> decide

private theorem pairEdge5_of_pairEdge5B {a1 s1 a2 s2 : ℕ}
    (h : pairEdge5B a1 s1 a2 s2 = true) : PairBanks.PairEdge5 a1 s1 a2 s2 := by
  unfold pairEdge5B at h
  unfold PairBanks.PairEdge5
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ((((h1 | h2) | h3) | h4) | h5) | h6
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))

private theorem pairEdge5_mono {a1 s1 s1' a2 s2 s2' : ℕ}
    (h1 : s1 ≤ s1') (h2 : s2 ≤ s2')
    (he : PairBanks.PairEdge5 a1 s1 a2 s2) : PairBanks.PairEdge5 a1 s1' a2 s2' := by
  rcases he with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩
  · exact Or.inl ⟨ha, by omega⟩
  · exact Or.inr (Or.inl ⟨ha, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, by omega⟩))))

private theorem mkBitmask (m : ℕ) (P : ∀ i, i < m → Prop) :
    ∃ mask < 1 <<< m, ∀ i (hi : i < m), (((mask >>> i) &&& 1) == 1) = true ↔ P i hi := by
  let step : ℕ → ℕ → ℕ := fun acc i =>
    if hi : i < m then if P i hi then acc + 2 ^ i else acc else acc
  have hgen : ∀ n (hn : n ≤ m),
      let v := (List.range n).foldl step 0
      v < 2 ^ n ∧
      (∀ i (hi_n : i < n), (((v >>> i) &&& 1) == 1) = true ↔ P i (by omega)) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by norm_num, fun i hi => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨hlt_n, hiff_n⟩ := ih (by omega)
      set prev := (List.range n).foldl step 0
      have hstep : (List.range (n + 1)).foldl step 0 =
          if P n (by omega) then prev + 2 ^ n else prev := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [prev, step, show n < m by omega, ↓reduceDIte]
      dsimp only
      rw [hstep]
      split_ifs with hPn
      · refine ⟨by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
        rw [beq_iff_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
        by_cases hin : i = n
        · subst hin
          have hq : (prev + 2 ^ i) / 2 ^ i = 1 := by
            rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt_n]
          simp [hq, hPn]
        · have hilt : i < n := by omega
          have h2p : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hilt)]
          have heven : 2 ∣ 2 ^ (n - i) := dvd_pow_self 2 (by omega)
          have hdiv : (prev + 2 ^ n) / 2 ^ i = prev / 2 ^ i + 2 ^ (n - i) := by
            rw [h2p, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
          have hmod : (prev + 2 ^ n) / 2 ^ i % 2 = prev / 2 ^ i % 2 := by
            rw [hdiv, Nat.add_mod, Nat.mod_eq_zero_of_dvd heven, Nat.add_zero, Nat.mod_mod]
          rw [hmod, ← Nat.and_one_is_mod, ← Nat.shiftRight_eq_div_pow, ← beq_iff_eq]
          exact hiff_n i hilt
      · refine ⟨by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
        by_cases hin : i = n
        · subst hin
          rw [beq_iff_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.div_eq_of_lt hlt_n]
          simp [hPn]
        · exact hiff_n i (by omega)
  obtain ⟨hlt, hiff⟩ := hgen m le_rfl
  exact ⟨(List.range m).foldl step 0, by simpa [Nat.shiftLeft_eq] using hlt, hiff⟩

private theorem mask_and_eq_of_imp {m a b : ℕ} (ha : a < 1 <<< m)
    (himp : ∀ i < m, ((a >>> i) &&& 1) = 1 → ((b >>> i) &&& 1) = 1) :
    (a &&& b) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hta : a.testBit i = true
  · have hilt : i < m := by
      by_contra hge
      have hle : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have ha_lt : a < 2 ^ i := by
        have : a < 2 ^ m := by simpa [Nat.shiftLeft_eq] using ha
        omega
      have hdiv0 : a / 2 ^ i = 0 := Nat.div_eq_of_lt ha_lt
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0] at hta
      simp at hta
    have hb1 := himp i hilt ((testBit_eq_true_iff_bit1 a i).mp hta)
    have htb := (testBit_eq_true_iff_bit1 b i).mpr hb1
    simp [hta, htb]
  · have hf : a.testBit i = false := Bool.eq_false_iff.mpr hta
    simp [hf]

private theorem allPartitions_sm_bounds :
    allPartitions.all (fun part => part.all (fun sm => decide (1 ≤ sm ∧ sm ≤ 30))) = true := by
  decide +kernel

/-- Companion check to `h1pS2_hvy_caseB_ok` for the case where `G0` avoids `H1` as well (`am0 = 30`). -/
private theorem h1pS2_hvy_caseB_am30_ok :
    [0, 1].all (fun w4f =>
      [0, 1].all (fun d4f =>
        let wi := if w4f == 0 then 0 else 1
        let di := if d4f == 0 then 0 else 1
        let w0 := if w4f == 1 then 0 else 1
        let d0 := if d4f == 1 then 0 else 1
        !(heavyIvls 3 wi di false false).isEmpty &&
        !(lightPerA 30 w0 d0).isEmpty &&
        !(heavyIvls 30 w0 d0 false false).isEmpty &&
        !(heavyIvls 30 w0 d0 false true).isEmpty &&
        (heavyIvls 3 wi di false false).all (fun xi =>
          (lightPerA 30 w0 d0).all (pairFitsProf .h1p_na_hvy xi) &&
          (heavyIvls 30 w0 d0 false false).all (pairFitsProf .h1p_hvy_hvy xi) &&
          (heavyIvls 30 w0 d0 false true).all (pairFitsProf .h1p_dp_hvy xi)))) = true := by
  decide +kernel

/-! ### 2. Canonical RGS Partition & Class-Representative Bundle (`RGSData`) -/

private structure RGSData {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) where
  hk : ∀ k : Fin 5, HelperKind Crt word k
  r : Fin 5 → Fin 6
  hrgs : isRGS (r 0) (r 1) (r 2) (r 3) (r 4) = true
  hr0 : ∀ k : Fin 5, (r k).val = 0 ↔ ¬ (hk k).isNonaff
  hassoc : ∀ k₁ k₂ : Fin 5, (hk k₁).isNonaff → (hk k₂).isNonaff →
    (r k₁ = r k₂ ↔ Associated (hkEx (hk k₁)) (hkEx (hk k₂)))

private theorem mkRGS5 (na : Fin 5 → Prop) (eqv : Fin 5 → Fin 5 → Prop)
    (hrefl : ∀ i, eqv i i) (hsym : ∀ i j, eqv i j → eqv j i)
    (htrans : ∀ i j k, eqv i j → eqv j k → eqv i k) :
    ∃ r : Fin 5 → Fin 6,
      isRGS (r 0) (r 1) (r 2) (r 3) (r 4) = true ∧
      (∀ k : Fin 5, (r k).val = 0 ↔ ¬ na k) ∧
      (∀ k₁ k₂ : Fin 5, na k₁ → na k₂ → (r k₁ = r k₂ ↔ eqv k₁ k₂)) := by
  let r0 : Fin 6 := if na 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  have hr0_le : r0.val ≤ 1 := by dsimp [r0]; split_ifs <;> simp
  let r1 : Fin 6 :=
    if ¬ na 1 then ⟨0, by decide⟩
    else if na 0 ∧ eqv 0 1 then r0
    else ⟨r0.val + 1, by omega⟩
  have hr1_le : r1.val ≤ 2 := by dsimp [r1]; split_ifs <;> (try simp) <;> omega
  let m1 : ℕ := max r0.val r1.val
  have hm1_le : m1 ≤ 2 := by dsimp [m1]; omega
  let r2 : Fin 6 :=
    if ¬ na 2 then ⟨0, by decide⟩
    else if na 0 ∧ eqv 0 2 then r0
    else if na 1 ∧ eqv 1 2 then r1
    else ⟨m1 + 1, by omega⟩
  have hr2_le : r2.val ≤ 3 := by dsimp [r2]; split_ifs <;> (try simp) <;> omega
  let m2 : ℕ := max r0.val (max r1.val r2.val)
  have hm2_le : m2 ≤ 3 := by dsimp [m2]; omega
  let r3 : Fin 6 :=
    if ¬ na 3 then ⟨0, by decide⟩
    else if na 0 ∧ eqv 0 3 then r0
    else if na 1 ∧ eqv 1 3 then r1
    else if na 2 ∧ eqv 2 3 then r2
    else ⟨m2 + 1, by omega⟩
  have hr3_le : r3.val ≤ 4 := by dsimp [r3]; split_ifs <;> (try simp) <;> omega
  let m3 : ℕ := max r0.val (max r1.val (max r2.val r3.val))
  have hm3_le : m3 ≤ 4 := by dsimp [m3]; omega
  let r4 : Fin 6 :=
    if ¬ na 4 then ⟨0, by decide⟩
    else if na 0 ∧ eqv 0 4 then r0
    else if na 1 ∧ eqv 1 4 then r1
    else if na 2 ∧ eqv 2 4 then r2
    else if na 3 ∧ eqv 3 4 then r3
    else ⟨m3 + 1, by omega⟩
  let r : Fin 5 → Fin 6 := fun k => match k.val with | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | _ => r4
  have hrgs : isRGS r0 r1 r2 r3 r4 = true := by
    unfold isRGS
    simp only [Bool.and_eq_true, Nat.ble_eq]
    have h1 : r1.val ≤ r0.val + 1 := by dsimp [r1]; split_ifs <;> simp
    have h2 : r2.val ≤ max r0.val r1.val + 1 := by dsimp [r2, m1]; split_ifs <;> (try simp) <;> omega
    have h3 : r3.val ≤ max r0.val (max r1.val r2.val) + 1 := by dsimp [r3, m2]; split_ifs <;> (try simp) <;> omega
    have h4 : r4.val ≤ max r0.val (max r1.val (max r2.val r3.val)) + 1 := by dsimp [r4, m3]; split_ifs <;> (try simp) <;> omega
    exact ⟨⟨⟨⟨hr0_le, h1⟩, h2⟩, h3⟩, h4⟩
  have h0_pos : na 0 → 1 ≤ r0.val := fun h => by simp [r0, h]
  have h1_pos : na 1 → 1 ≤ r1.val := fun h => by
    dsimp [r1]; rw [ite_eq_right (not_not.mpr h)]; split_ifs with h2
    · exact h0_pos h2.1
    · simp
  have h2_pos : na 2 → 1 ≤ r2.val := fun h => by
    dsimp [r2]; rw [ite_eq_right (not_not.mpr h)]; split_ifs with h2 h3
    · exact h0_pos h2.1
    · exact h1_pos h3.1
    · simp
  have h3_pos : na 3 → 1 ≤ r3.val := fun h => by
    dsimp [r3]; rw [ite_eq_right (not_not.mpr h)]; split_ifs with h2 h3 h4
    · exact h0_pos h2.1
    · exact h1_pos h3.1
    · exact h2_pos h4.1
    · simp
  have h4_pos : na 4 → 1 ≤ r4.val := fun h => by
    dsimp [r4]; rw [ite_eq_right (not_not.mpr h)]; split_ifs with h2 h3 h4 h5
    · exact h0_pos h2.1
    · exact h1_pos h3.1
    · exact h2_pos h4.1
    · exact h3_pos h5.1
    · simp
  have hr0 : ∀ k : Fin 5, (r k).val = 0 ↔ ¬ na k := by
    intro ⟨k, hk_lt⟩
    interval_cases k
    · exact ⟨fun hz hna => by have := h0_pos hna; change r0.val = 0 at hz; omega, fun hna => by change ¬ na 0 at hna; change r0.val = 0; dsimp [r0]; rw [ite_eq_right hna]; rfl⟩
    · exact ⟨fun hz hna => by have := h1_pos hna; change r1.val = 0 at hz; omega, fun hna => by change ¬ na 1 at hna; change r1.val = 0; dsimp [r1]; rw [ite_eq_left hna]; rfl⟩
    · exact ⟨fun hz hna => by have := h2_pos hna; change r2.val = 0 at hz; omega, fun hna => by change ¬ na 2 at hna; change r2.val = 0; dsimp [r2]; rw [ite_eq_left hna]; rfl⟩
    · exact ⟨fun hz hna => by have := h3_pos hna; change r3.val = 0 at hz; omega, fun hna => by change ¬ na 3 at hna; change r3.val = 0; dsimp [r3]; rw [ite_eq_left hna]; rfl⟩
    · exact ⟨fun hz hna => by have := h4_pos hna; change r4.val = 0 at hz; omega, fun hna => by change ¬ na 4 at hna; change r4.val = 0; dsimp [r4]; rw [ite_eq_left hna]; rfl⟩
  have h01 : na 0 → na 1 → (r0 = r1 ↔ eqv 0 1) := by
    intro h0 h1; dsimp [r1]; rw [ite_eq_right (not_not.mpr h1)]; split_ifs with ha
    · exact ⟨fun _ => ha.2, fun _ => rfl⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; simp at this, fun has => (ha ⟨h0, has⟩).elim⟩
  have h02 : na 0 → na 2 → (r0 = r2 ↔ eqv 0 2) := by
    intro h0 h2; dsimp [r2]; rw [ite_eq_right (not_not.mpr h2)]; split_ifs with ha0 ha1
    · exact ⟨fun _ => ha0.2, fun _ => rfl⟩
    · exact ⟨fun heq => htrans 0 1 2 ((h01 h0 ha1.1).mp heq) ha1.2, fun has => (ha0 ⟨h0, has⟩).elim⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m1] at this; omega, fun has => (ha0 ⟨h0, has⟩).elim⟩
  have h12 : na 1 → na 2 → (r1 = r2 ↔ eqv 1 2) := by
    intro h1 h2; dsimp [r2]; rw [ite_eq_right (not_not.mpr h2)]; split_ifs with ha0 ha1
    · exact ⟨fun heq => htrans 1 0 2 (hsym 0 1 ((h01 ha0.1 h1).mp heq.symm)) ha0.2,
             fun has => ((h01 ha0.1 h1).mpr (htrans 0 2 1 ha0.2 (hsym 1 2 has))).symm⟩
    · exact ⟨fun _ => ha1.2, fun _ => rfl⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m1] at this; omega, fun has => (ha1 ⟨h1, has⟩).elim⟩
  have h03 : na 0 → na 3 → (r0 = r3 ↔ eqv 0 3) := by
    intro h0 h3; dsimp [r3]; rw [ite_eq_right (not_not.mpr h3)]; split_ifs with ha0 ha1 ha2
    · exact ⟨fun _ => ha0.2, fun _ => rfl⟩
    · exact ⟨fun heq => htrans 0 1 3 ((h01 h0 ha1.1).mp heq) ha1.2, fun has => (ha0 ⟨h0, has⟩).elim⟩
    · exact ⟨fun heq => htrans 0 2 3 ((h02 h0 ha2.1).mp heq) ha2.2, fun has => (ha0 ⟨h0, has⟩).elim⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m2] at this; omega, fun has => (ha0 ⟨h0, has⟩).elim⟩
  have h13 : na 1 → na 3 → (r1 = r3 ↔ eqv 1 3) := by
    intro h1 h3; dsimp [r3]; rw [ite_eq_right (not_not.mpr h3)]; split_ifs with ha0 ha1 ha2
    · exact ⟨fun heq => htrans 1 0 3 (hsym 0 1 ((h01 ha0.1 h1).mp heq.symm)) ha0.2,
             fun has => ((h01 ha0.1 h1).mpr (htrans 0 3 1 ha0.2 (hsym 1 3 has))).symm⟩
    · exact ⟨fun _ => ha1.2, fun _ => rfl⟩
    · exact ⟨fun heq => htrans 1 2 3 ((h12 h1 ha2.1).mp heq) ha2.2, fun has => (ha1 ⟨h1, has⟩).elim⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m2] at this; omega, fun has => (ha1 ⟨h1, has⟩).elim⟩
  have h23 : na 2 → na 3 → (r2 = r3 ↔ eqv 2 3) := by
    intro h2 h3; dsimp [r3]; rw [ite_eq_right (not_not.mpr h3)]; split_ifs with ha0 ha1 ha2
    · exact ⟨fun heq => htrans 2 0 3 (hsym 0 2 ((h02 ha0.1 h2).mp heq.symm)) ha0.2,
             fun has => ((h02 ha0.1 h2).mpr (htrans 0 3 2 ha0.2 (hsym 2 3 has))).symm⟩
    · exact ⟨fun heq => htrans 2 1 3 (hsym 1 2 ((h12 ha1.1 h2).mp heq.symm)) ha1.2,
             fun has => ((h12 ha1.1 h2).mpr (htrans 1 3 2 ha1.2 (hsym 2 3 has))).symm⟩
    · exact ⟨fun _ => ha2.2, fun _ => rfl⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m2] at this; omega, fun has => (ha2 ⟨h2, has⟩).elim⟩
  have h04 : na 0 → na 4 → (r0 = r4 ↔ eqv 0 4) := by
    intro h0 h4; dsimp [r4]; rw [ite_eq_right (not_not.mpr h4)]; split_ifs with ha0 ha1 ha2 ha3
    · exact ⟨fun _ => ha0.2, fun _ => rfl⟩
    · exact ⟨fun heq => htrans 0 1 4 ((h01 h0 ha1.1).mp heq) ha1.2, fun has => (ha0 ⟨h0, has⟩).elim⟩
    · exact ⟨fun heq => htrans 0 2 4 ((h02 h0 ha2.1).mp heq) ha2.2, fun has => (ha0 ⟨h0, has⟩).elim⟩
    · exact ⟨fun heq => htrans 0 3 4 ((h03 h0 ha3.1).mp heq) ha3.2, fun has => (ha0 ⟨h0, has⟩).elim⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m3] at this; omega, fun has => (ha0 ⟨h0, has⟩).elim⟩
  have h14 : na 1 → na 4 → (r1 = r4 ↔ eqv 1 4) := by
    intro h1 h4; dsimp [r4]; rw [ite_eq_right (not_not.mpr h4)]; split_ifs with ha0 ha1 ha2 ha3
    · exact ⟨fun heq => htrans 1 0 4 (hsym 0 1 ((h01 ha0.1 h1).mp heq.symm)) ha0.2,
             fun has => ((h01 ha0.1 h1).mpr (htrans 0 4 1 ha0.2 (hsym 1 4 has))).symm⟩
    · exact ⟨fun _ => ha1.2, fun _ => rfl⟩
    · exact ⟨fun heq => htrans 1 2 4 ((h12 h1 ha2.1).mp heq) ha2.2, fun has => (ha1 ⟨h1, has⟩).elim⟩
    · exact ⟨fun heq => htrans 1 3 4 ((h13 h1 ha3.1).mp heq) ha3.2, fun has => (ha1 ⟨h1, has⟩).elim⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m3] at this; omega, fun has => (ha1 ⟨h1, has⟩).elim⟩
  have h24 : na 2 → na 4 → (r2 = r4 ↔ eqv 2 4) := by
    intro h2 h4; dsimp [r4]; rw [ite_eq_right (not_not.mpr h4)]; split_ifs with ha0 ha1 ha2 ha3
    · exact ⟨fun heq => htrans 2 0 4 (hsym 0 2 ((h02 ha0.1 h2).mp heq.symm)) ha0.2,
             fun has => ((h02 ha0.1 h2).mpr (htrans 0 4 2 ha0.2 (hsym 2 4 has))).symm⟩
    · exact ⟨fun heq => htrans 2 1 4 (hsym 1 2 ((h12 ha1.1 h2).mp heq.symm)) ha1.2,
             fun has => ((h12 ha1.1 h2).mpr (htrans 1 4 2 ha1.2 (hsym 2 4 has))).symm⟩
    · exact ⟨fun _ => ha2.2, fun _ => rfl⟩
    · exact ⟨fun heq => htrans 2 3 4 ((h23 h2 ha3.1).mp heq) ha3.2, fun has => (ha2 ⟨h2, has⟩).elim⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m3] at this; omega, fun has => (ha2 ⟨h2, has⟩).elim⟩
  have h34 : na 3 → na 4 → (r3 = r4 ↔ eqv 3 4) := by
    intro h3 h4; dsimp [r4]; rw [ite_eq_right (not_not.mpr h4)]; split_ifs with ha0 ha1 ha2 ha3
    · exact ⟨fun heq => htrans 3 0 4 (hsym 0 3 ((h03 ha0.1 h3).mp heq.symm)) ha0.2,
             fun has => ((h03 ha0.1 h3).mpr (htrans 0 4 3 ha0.2 (hsym 3 4 has))).symm⟩
    · exact ⟨fun heq => htrans 3 1 4 (hsym 1 3 ((h13 ha1.1 h3).mp heq.symm)) ha1.2,
             fun has => ((h13 ha1.1 h3).mpr (htrans 1 4 3 ha1.2 (hsym 3 4 has))).symm⟩
    · exact ⟨fun heq => htrans 3 2 4 (hsym 2 3 ((h23 ha2.1 h3).mp heq.symm)) ha2.2,
             fun has => ((h23 ha2.1 h3).mpr (htrans 2 4 3 ha2.2 (hsym 3 4 has))).symm⟩
    · exact ⟨fun _ => ha3.2, fun _ => rfl⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m3] at this; omega, fun has => (ha3 ⟨h3, has⟩).elim⟩
  refine ⟨r, hrgs, hr0, fun ⟨i, hi⟩ ⟨j, hj⟩ hni hnj => ?_⟩
  have rev {x y : Fin 6} {a b : Fin 5} (h : x = y ↔ eqv a b) : y = x ↔ eqv b a :=
    ⟨fun he => hsym a b (h.mp he.symm), fun he => (h.mpr (hsym b a he)).symm⟩
  interval_cases i <;> interval_cases j
  · exact ⟨fun _ => hrefl 0, fun _ => rfl⟩
  · exact h01 hni hnj
  · exact h02 hni hnj
  · exact h03 hni hnj
  · exact h04 hni hnj
  · exact rev (h01 hnj hni)
  · exact ⟨fun _ => hrefl 1, fun _ => rfl⟩
  · exact h12 hni hnj
  · exact h13 hni hnj
  · exact h14 hni hnj
  · exact rev (h02 hnj hni)
  · exact rev (h12 hnj hni)
  · exact ⟨fun _ => hrefl 2, fun _ => rfl⟩
  · exact h23 hni hnj
  · exact h24 hni hnj
  · exact rev (h03 hnj hni)
  · exact rev (h13 hnj hni)
  · exact rev (h23 hnj hni)
  · exact ⟨fun _ => hrefl 3, fun _ => rfl⟩
  · exact h34 hni hnj
  · exact rev (h04 hnj hni)
  · exact rev (h14 hnj hni)
  · exact rev (h24 hnj hni)
  · exact rev (h34 hnj hni)
  · exact ⟨fun _ => hrefl 4, fun _ => rfl⟩

private noncomputable def buildRGS {h : ℕ} (lo : 2351 ≤ h) (hi : h ≤ 2428) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) : RGSData Crt word :=
  let hk : ∀ k : Fin 5, HelperKind Crt word k := fun k => classifyHelper lo hi Crt word k
  have hex := mkRGS5 (fun k => (hk k).isNonaff) (fun i j => Associated (hkEx (hk i)) (hkEx (hk j)))
    (fun _ => Associated.refl _) (fun _ _ h => h.symm) (fun _ _ _ h1 h2 => h1.trans h2)
  ⟨hk, Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1,
    (Classical.choose_spec hex).2.2⟩

private theorem rgs_props_check :
    (List.finRange 6).all (fun a0 =>
    (List.finRange 6).all (fun a1 =>
    (List.finRange 6).all (fun a2 =>
    (List.finRange 6).all (fun a3 =>
    (List.finRange 6).all (fun a4 =>
      if !isRGS a0 a1 a2 a3 a4 then true
      else
        let r : Fin 5 → Fin 6 := ![a0, a1, a2, a3, a4]
        let m := max5 a0 a1 a2 a3 a4
        let part := partOfRGS a0 a1 a2 a3 a4
        let na := nonaffMask part
        ((List.range m).all (fun i => (List.finRange 5).any (fun k => (r k).val == i + 1))) &&
        ((List.range m).all (fun i =>
          (List.finRange 5).all (fun k =>
            (((part.getD i 0 >>> k.val) &&& 1) == 1) == ((r k).val == i + 1)))) &&
        ((List.range m).all (fun i =>
          (List.finRange 5).all (fun k =>
            ((((31 - part.getD i 0) >>> k.val) &&& 1) == 1) == ((r k).val != i + 1)))) &&
        ((List.finRange 5).all (fun k =>
          (((na >>> k.val) &&& 1) == 1) == ((r k).val != 0))) &&
        ((List.range (1 <<< m)).all (fun hm =>
          let hs := slotsMaskOf part hm
          (List.finRange 5).all (fun k =>
            (((hs >>> k.val) &&& 1) == 1) == ((r k).val != 0 && (((hm >>> ((r k).val - 1)) &&& 1) == 1)))))))))) = true := by
  decide +kernel

private theorem rgs_props (a0 a1 a2 a3 a4 : Fin 6) (hrgs : isRGS a0 a1 a2 a3 a4 = true) :
    let r : Fin 5 → Fin 6 := ![a0, a1, a2, a3, a4]
    let m := max5 a0 a1 a2 a3 a4
    let part := partOfRGS a0 a1 a2 a3 a4
    let na := nonaffMask part
    (∀ i < m, ∃ k : Fin 5, (r k).val = i + 1) ∧
    (∀ i (hi : i < m) (k : Fin 5), (((part[i]'(by simp [part, partOfRGS]; exact hi) >>> k.val) &&& 1) == 1) = ((r k).val == i + 1)) ∧
    (∀ i (hi : i < m) (k : Fin 5), ((((31 - part[i]'(by simp [part, partOfRGS]; exact hi)) >>> k.val) &&& 1) == 1) = ((r k).val != i + 1)) ∧
    (∀ k : Fin 5, (((na >>> k.val) &&& 1) == 1) = ((r k).val != 0)) ∧
    (∀ hm < 1 <<< m, ∀ k : Fin 5,
      (((slotsMaskOf part hm >>> k.val) &&& 1) == 1) = ((r k).val != 0 && (((hm >>> ((r k).val - 1)) &&& 1) == 1))) := by
  have h := List.all_eq_true.mp rgs_props_check a0 (List.mem_finRange a0)
  have h := List.all_eq_true.mp h a1 (List.mem_finRange a1)
  have h := List.all_eq_true.mp h a2 (List.mem_finRange a2)
  have h := List.all_eq_true.mp h a3 (List.mem_finRange a3)
  have h := List.all_eq_true.mp h a4 (List.mem_finRange a4)
  simp only [hrgs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp (List.all_eq_true.mp h1 i (List.mem_range.mpr hi))
    exact ⟨k, beq_iff_eq.mp hk⟩
  · intro i hi k
    have hi' := List.all_eq_true.mp (List.all_eq_true.mp h2 i (List.mem_range.mpr hi)) k (List.mem_finRange k)
    have hlt : i < (partOfRGS a0 a1 a2 a3 a4).length := by simp [partOfRGS, hi]
    rw [List.getD_eq_getElem _ _ hlt] at hi'
    exact beq_iff_eq.mp hi'
  · intro i hi k
    have hi' := List.all_eq_true.mp (List.all_eq_true.mp h3 i (List.mem_range.mpr hi)) k (List.mem_finRange k)
    have hlt : i < (partOfRGS a0 a1 a2 a3 a4).length := by simp [partOfRGS, hi]
    rw [List.getD_eq_getElem _ _ hlt] at hi'
    exact beq_iff_eq.mp hi'
  · intro k; exact beq_iff_eq.mp (List.all_eq_true.mp h4 k (List.mem_finRange k))
  · intro hm hhm k
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h5 hm (List.mem_range.mpr hhm)) k (List.mem_finRange k))

/-! ### 3. Unified `NormalPiece` Combiner & `close_from_profCloses` -/

private theorem slot_affine_piece {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hi : M.overhead.toNat ≤ 2428)
    (k : Fin 5) (hk : HelperKind Crt (word M) k) (hnna : ¬ hk.isNonaff) :
    Nonempty (NormalPiece F Crt (zeroSet F (hkEx hk)) (affineFeeK k.val) 0 0) := by
  cases hk with
  | unit _ =>
    simp only [hkEx, zeroSet_one_empty]
    exact ⟨(NormalPiece.empty F Crt).mono Subset.rfl (Nat.zero_le _) le_rfl le_rfl⟩
  | aff G _ prime slope jd1 sdCap =>
    simp only [hkEx]
    have hbd := affineCap_bounds k
    have hcard := Band2351.Wide.affine_roots_of F (filter_subset _ Γ) hi
      prime slope jd1 (affineCap k) hbd.1 hbd.2 sdCap (fun γ hγ => (mem_filter.mp hγ).2)
    exact ⟨NormalPiece.ofCard F Crt (hcard.trans (affineFeeOf_cap k))⟩
  | nonaff _ _ _ _ _ _ _ _ _ _ => exact (hnna trivial).elim

private theorem bit_or_zero_iff (naSlots km : ℕ) (k : Fin 5) :
    (((naSlots ||| km) &&& (1 <<< k.val)) == 0) = true ↔
      (((naSlots >>> k.val) &&& 1) = 0 ∧ ((km >>> k.val) &&& 1) = 0) := by
  have h1 : (((naSlots ||| km) &&& (1 <<< k.val)) == 0) = true ↔ (naSlots ||| km).testBit k.val = false := by
    rw [beq_iff_eq]
    constructor
    · intro hz
      have := congrArg (fun n => n.testBit k.val) hz
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft] at this
      simpa using this
    · intro hf
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft]
      by_cases heq : i = k.val
      · subst heq; simp [hf]
      · by_cases hge : k.val ≤ i
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : i - k.val ≠ 0) with ⟨d, hd⟩
          simp [hge, hd, Nat.testBit_succ]
        · simp [hge]
  rw [h1, Nat.testBit_or, Bool.or_eq_false_iff]
  have hna : naSlots.testBit k.val = false ↔ ((naSlots >>> k.val) &&& 1) = 0 := by
    have hlt : ((naSlots >>> k.val) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
    have hiff := testBit_eq_true_iff_bit1 naSlots k.val
    cases ht : naSlots.testBit k.val <;> simp_all <;> omega
  have hkm : km.testBit k.val = false ↔ ((km >>> k.val) &&& 1) = 0 := by
    have hlt : ((km >>> k.val) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
    have hiff := testBit_eq_true_iff_bit1 km k.val
    cases ht : km.testBit k.val <;> simp_all <;> omega
  rw [hna, hkm]

private theorem sm_and_sub_zero_imp (sm km : ℕ) (hkm : km ≤ 31) (j : Fin 5)
    (hsm : ((sm >>> j.val) &&& 1) = 1) (hzero : (sm &&& (31 - km)) = 0) :
    ((km >>> j.val) &&& 1) = 1 := by
  have hts : sm.testBit j.val = true := (testBit_eq_true_iff_bit1 sm j.val).mpr hsm
  have htc : (31 - km).testBit j.val = false := by
    have := congrArg (fun n => n.testBit j.val) hzero
    rw [Nat.testBit_and, Nat.zero_testBit, hts, Bool.true_and] at this
    exact this
  have hflip : ∀ x ≤ 31, ∀ i < 5, (31 - x).testBit i = !(x.testBit i) := by
    decide
  have hkj := hflip km hkm j.val j.isLt
  rw [htc] at hkj
  have htk : km.testBit j.val = true := by
    cases h : km.testBit j.val
    · rw [h] at hkj; cases hkj
    · rfl
  exact (testBit_eq_true_iff_bit1 km j.val).mp htk

private theorem union_slot_pieces {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hi : M.overhead.toNat ≤ 2428)
    (hk : ∀ k : Fin 5, HelperKind Crt (word M) k)
    (r : Fin 5 → Fin 6)
    (hr0 : ∀ k : Fin 5, (r k).val = 0 ↔ ¬ (hk k).isNonaff)
    (part : List ℕ) (m : ℕ) (hpart_len : part.length = m)
    (hbit : ∀ i (hi : i < m) (k : Fin 5), (((part[i]'(by omega) >>> k.val) &&& 1) == 1) = ((r k).val == i + 1))
    (hnaBit : ∀ k : Fin 5, (((nonaffMask part >>> k.val) &&& 1) == 1) = ((r k).val != 0))
    (hrm : ∀ k : Fin 5, (r k).val ≤ m)
    (clsG : ∀ i, i < m → Jet)
    (canon : Fin 5 → Jet)
    (hcanon0 : ∀ k : Fin 5, (r k).val = 0 → canon k = hkEx (hk k))
    (hcanonP : ∀ k : Fin 5, ∀ hpos : 0 < (r k).val, canon k = clsG ((r k).val - 1) (by have := hrm k; omega))
    (pid : ProfId) (hkm31 : profKillMask pid ≤ 31)
    (R : WideShrink.Rows (profOf pid) F Crt)
    (hR : ∀ k : Fin 5, ∃ j : Fin 5,
      ((profKillMask pid >>> j.val) &&& 1) = 0 ∧ (R.slot k).out.exception = canon j)
    (boxes : List Box) (hblen : boxes.length = m)
    (hPcls : ∀ i (hi : i < m),
      Nonempty (NormalPiece F Crt (zeroSet F (clsG i hi)) (boxes[i]'(by omega)).f (boxes[i]'(by omega)).e (boxes[i]'(by omega)).v)) :
    let tot := sumBoxesMask (nonaffMask part) (profKillMask pid) (part.zip boxes)
    Nonempty (NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0))
      tot.f tot.e tot.v) := by
  set na := nonaffMask part
  set km := profKillMask pid
  have hAffOne (k : Fin 5) :
      Nonempty (NormalPiece F Crt
        (Γ.filter (fun γ => (r k).val = 0 ∧ ((km >>> k.val) &&& 1) = 0 ∧
          jetAt (canon k) (M.label γ) (F.scalar γ) = 0))
        (if ((na ||| km) &&& (1 <<< k.val)) == 0 then affineFeeK k.val else 0) 0 0) := by
    by_cases hcond : (r k).val = 0 ∧ ((km >>> k.val) &&& 1) = 0
    · have hna0 : ((na >>> k.val) &&& 1) = 0 := by
        have hb := hnaBit k
        rw [hcond.1] at hb; simp only [bne_self_eq_false, beq_eq_false_iff_ne] at hb
        change ((na >>> k.val) &&& 1) ≠ 1 at hb
        have hlt : ((na >>> k.val) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
        omega
      have hite : (((na ||| km) &&& (1 <<< k.val)) == 0) = true :=
        (bit_or_zero_iff na km k).mpr ⟨hna0, hcond.2⟩
      rw [if_pos hite]
      obtain ⟨Pk⟩ := slot_affine_piece F Crt hi k (hk k) ((hr0 k).mp hcond.1)
      refine ⟨Pk.mono ?_ le_rfl le_rfl le_rfl⟩
      intro γ hγ
      simp only [zeroSet, mem_filter] at hγ ⊢
      exact ⟨hγ.1, by rw [← hcanon0 k hcond.1]; exact hγ.2.2.2⟩
    · refine ⟨(NormalPiece.empty F Crt).mono ?_ (Nat.zero_le _) le_rfl le_rfl⟩
      intro γ hγ
      simp only [mem_filter] at hγ
      exact (hcond ⟨hγ.2.1, hγ.2.2.1⟩).elim
  obtain ⟨Pa0⟩ := hAffOne 0
  obtain ⟨Pa1⟩ := hAffOne 1
  obtain ⟨Pa2⟩ := hAffOne 2
  obtain ⟨Pa3⟩ := hAffOne 3
  obtain ⟨Pa4⟩ := hAffOne 4
  have Paff : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ j : Fin 5, (r j).val = 0 ∧ ((km >>> j.val) &&& 1) = 0 ∧
        jetAt (canon j) (M.label γ) (F.scalar γ) = 0))
      (affFeeForMask na km) 0 0 := by
    refine (((((Pa0.union Pa1).union Pa2).union Pa3).union Pa4).mono ?_ ?_ (by simp) (by simp))
    · intro γ hγ
      simp only [mem_filter] at hγ
      obtain ⟨hγΓ, j, hj0, hjk, hzj⟩ := hγ
      fin_cases j
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hγΓ, hj0, hjk, hzj⟩))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hγΓ, hj0, hjk, hzj⟩))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hγΓ, hj0, hjk, hzj⟩)))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hγΓ, hj0, hjk, hzj⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hγΓ, hj0, hjk, hzj⟩)
    · change (if ((na ||| km) &&& 1) == 0 then affineFeeK 0 else 0) +
          (if ((na ||| km) &&& 2) == 0 then affineFeeK 1 else 0) +
          (if ((na ||| km) &&& 4) == 0 then affineFeeK 2 else 0) +
          (if ((na ||| km) &&& 8) == 0 then affineFeeK 3 else 0) +
          (if ((na ||| km) &&& 16) == 0 then affineFeeK 4 else 0) ≤ affFeeForMask na km
      unfold affFeeForMask; omega
  have hFold : ∀ (t : ℕ) (ht : t ≤ m),
      let rest := (part.zip boxes).drop (m - t)
      let acc := sumBoxesMask na km rest
      Nonempty (NormalPiece F Crt
        (Γ.filter (fun γ => ∃ j : Fin 5, ((km >>> j.val) &&& 1) = 0 ∧
          ((r j).val = 0 ∨ m - t < (r j).val) ∧
          jetAt (canon j) (M.label γ) (F.scalar γ) = 0))
        acc.f acc.e acc.v) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hdrop : (part.zip boxes).drop (m - 0) = [] :=
        List.drop_eq_nil_of_le (by simp [hpart_len, hblen])
      dsimp only
      rw [hdrop]; simp only [sumBoxesMask]
      refine ⟨Paff.mono ?_ le_rfl le_rfl le_rfl⟩
      intro γ hγ
      simp only [mem_filter] at hγ ⊢
      obtain ⟨hγΓ, j, hjk, hcond, hzj⟩ := hγ
      have hj0 : (r j).val = 0 := by have := hrm j; omega
      exact ⟨hγΓ, j, hj0, hjk, hzj⟩
    | succ t ih =>
      intro ht
      obtain ⟨Pprev⟩ := ih (by omega)
      set idx := m - (t + 1)
      have hidx_lt : idx < (part.zip boxes).length := by simp [hpart_len, hblen]; omega
      have hdrop_succ : (part.zip boxes).drop idx =
          (part[idx]'(by omega), boxes[idx]'(by omega)) :: (part.zip boxes).drop (m - t) := by
        have h1 : m - t = idx + 1 := by omega
        rw [h1, List.drop_eq_getElem_cons hidx_lt]
        simp [List.getElem_zip]
      dsimp only
      rw [hdrop_succ]; simp only [sumBoxesMask]
      by_cases hkill_cls : ((part[idx]'(by omega) &&& (31 - km)) == 0) = true
      · simp only [hkill_cls, ↓reduceIte]
        refine ⟨Pprev.mono ?_ le_rfl le_rfl le_rfl⟩
        intro γ hγ
        simp only [mem_filter] at hγ ⊢
        obtain ⟨hγΓ, j, hjk, hcond, hzj⟩ := hγ
        by_cases heq : (r j).val = idx + 1
        · have hbit1 : ((part[idx]'(by omega) >>> j.val) &&& 1) = 1 := by
            have := hbit idx (by omega) j
            rw [heq, beq_self_eq_true] at this
            exact beq_iff_eq.mp this
          have hkm1 := sm_and_sub_zero_imp (part[idx]'(by omega)) km hkm31 j hbit1 (beq_iff_eq.mp hkill_cls)
          omega
        · exact ⟨hγΓ, j, hjk, by omega, hzj⟩
      · simp only [hkill_cls, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨Pt⟩ := hPcls idx (by omega)
        refine ⟨(Pprev.union Pt).mono ?_ le_rfl le_rfl le_rfl⟩
        intro γ hγ
        simp only [mem_filter] at hγ
        obtain ⟨hγΓ, j, hjk, hcond, hzj⟩ := hγ
        by_cases heq : (r j).val = idx + 1
        · rw [hcanonP j (by omega)] at hzj
          have hidx_eq : (r j).val - 1 = idx := by omega
          have hzj' : jetAt (clsG idx (by omega)) (M.label γ) (F.scalar γ) = 0 := by
            simpa [hidx_eq] using hzj
          exact mem_union_right _ (mem_filter.mpr ⟨hγΓ, hzj'⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hγΓ, j, hjk, by omega, hzj⟩)
  obtain ⟨Pfinal⟩ := hFold m le_rfl
  simp only [Nat.sub_self, List.drop_zero] at Pfinal
  refine ⟨Pfinal.mono ?_ le_rfl le_rfl le_rfl⟩
  intro γ hγ
  simp only [mem_filter] at hγ ⊢
  obtain ⟨hγΓ, k, hzk⟩ := hγ
  obtain ⟨j, hjk, hslot⟩ := hR k
  rw [hslot] at hzk
  exact ⟨hγΓ, j, hjk, by omega, hzk⟩

private theorem close_from_profCloses {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (rg : RGSData Crt (word M))
    (m : ℕ) (hm_eq : m = max5 (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4))
    (part : List ℕ) (hpart_eq : part = partOfRGS (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4))
    (hmask dmask : ℕ) (hhm : hmask < 1 <<< m) (hdm : dmask < 1 <<< m)
    (clsG : ∀ i, i < m → Jet)
    (sd : SlotData Crt (word M))
    (hcanon0 : ∀ k : Fin 5, (rg.r k).val = 0 → sd.canon k = hkEx (rg.hk k))
    (hcanonP : ∀ k : Fin 5, ∀ hpos : 0 < (rg.r k).val, sd.canon k = clsG ((rg.r k).val - 1) (by
      have : (rg.r k).val ≤ max5 (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4) := by
        fin_cases k <;> simp [max5]
      omega))
    (hsd_hk : sd.hk = rg.hk)
    (hHvyCls : ∀ i (hi : i < m), (((hmask >>> i) &&& 1) == 1) = true ↔ IsHeavy (clsG i hi))
    (hDpCls : ∀ i (hi : i < m), (((dmask >>> i) &&& 1) == 1) = true ↔ IsDeep (clsG i hi))
    (xs : List Box) (hxlen : xs.length = m)
    (hPcls : ∀ i (hi : i < m),
      Nonempty (NormalPiece F Crt (zeroSet F (clsG i hi)) (xs[i]'(by omega)).f (xs[i]'(by omega)).e (xs[i]'(by omega)).v))
    (pid : ProfId)
    (hallow : profAllowedFor (nonaffMask part) (slotsMaskOf part hmask) (slotsMaskOf part dmask) pid = true)
    (hclose : profClosesConcrete (nonaffMask part) part xs pid = true) :
    Γ.card ≤ 274800650880719608 := by
  have hrm : ∀ k : Fin 5, (rg.r k).val ≤ m := fun k => by
    rw [hm_eq]; fin_cases k <;> simp [max5]
  have hprops := rgs_props (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4) rg.hrgs
  have hr_vec : ![rg.r 0, rg.r 1, rg.r 2, rg.r 3, rg.r 4] = rg.r := by ext k; fin_cases k <;> rfl
  simp only [hr_vec, ← hm_eq, ← hpart_eq] at hprops
  obtain ⟨_, hbit, _, hnaBit, hslotBit⟩ := hprops
  have hpart_len : part.length = m := by rw [hpart_eq]; simp [partOfRGS, hm_eq]
  unfold profAllowedFor at hallow
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hallow
  obtain ⟨⟨⟨hgen, hNaSub⟩, hHvSub⟩, hDpSub⟩ := hallow
  have hNa : ∀ k : Fin 5, ((profNaMask pid >>> k.val) &&& 1) = 1 → (sd.hk k).isNonaff := by
    intro k hk
    have hb := bit_of_sub hNaSub k hk
    have hne : ((rg.r k).val != 0) = true := by rw [← hnaBit k]; exact beq_iff_eq.mpr hb
    have hnz : (rg.r k).val ≠ 0 := by simpa using hne
    rw [hsd_hk]; by_contra hno; exact hnz ((rg.hr0 k).mpr hno)
  have hHv : ∀ k : Fin 5, ((profHvyMask pid >>> k.val) &&& 1) = 1 →
      (sd.hk k).isNonaff ∧ IsHeavy (sd.canon k) := by
    intro k hk
    have hb := bit_of_sub hHvSub k hk
    have htrue : (((rg.r k).val != 0) && (((hmask >>> ((rg.r k).val - 1)) &&& 1) == 1)) = true := by
      rw [← hslotBit hmask hhm k]; exact beq_iff_eq.mpr hb
    simp only [Bool.and_eq_true, bne_iff_ne] at htrue
    have hpos : 0 < (rg.r k).val := by omega
    have hna : (sd.hk k).isNonaff := by rw [hsd_hk]; by_contra hno; exact htrue.1 ((rg.hr0 k).mpr hno)
    refine ⟨hna, ?_⟩
    rw [hcanonP k hpos]
    exact (hHvyCls ((rg.r k).val - 1) (by have := hrm k; omega)).mp htrue.2
  have hDp : ∀ k : Fin 5, ((profDpMask pid >>> k.val) &&& 1) = 1 →
      (sd.hk k).isNonaff ∧ IsDeep (sd.canon k) := by
    intro k hk
    have hb := bit_of_sub hDpSub k hk
    have htrue : (((rg.r k).val != 0) && (((dmask >>> ((rg.r k).val - 1)) &&& 1) == 1)) = true := by
      rw [← hslotBit dmask hdm k]; exact beq_iff_eq.mpr hb
    simp only [Bool.and_eq_true, bne_iff_ne] at htrue
    have hpos : 0 < (rg.r k).val := by omega
    have hna : (sd.hk k).isNonaff := by rw [hsd_hk]; by_contra hno; exact htrue.1 ((rg.hr0 k).mpr hno)
    refine ⟨hna, ?_⟩
    rw [hcanonP k hpos]
    exact (hDpCls ((rg.r k).val - 1) (by have := hrm k; omega)).mp htrue.2
  obtain ⟨R, hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd pid hgen hNa hHv hDp
  have hkm31 : profKillMask pid ≤ 31 := by
    rcases Slots.general_km_le_one pid hgen with h0 | h1 <;> omega
  obtain ⟨P⟩ := union_slot_pieces F Crt hi rg.hk rg.r rg.hr0 part m hpart_len hbit hnaBit hrm
    clsG sd.canon hcanon0 hcanonP pid hkm31 R hR xs hxlen hPcls
  unfold profClosesConcrete at hclose
  exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues P hclose

/-! ### 4. `H1'` Subcase 2 Handler (`sm_i = 28 ∧ IsHeavy G_i ∧ G_i ∣ auxBank1`) -/

private theorem close_from_choiceFitsProf {pid : ProfId} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : WideShrink.Rows (profOf pid) F Crt)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {extraF : ℕ} {G : Jet} {iv : ChoiceRec}
    (hfit : choiceFitsProf pid extraF iv = true)
    (hP : ∀ c : Bool, (c = true → iv.has2 = true) →
      Nonempty (NormalPiece F Crt
        (Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0))
        (extraF + (iv.pick c).f) (iv.pick c).e (iv.pick c).v)) :
    Γ.card ≤ 274800650880719608 := by
  unfold choiceFitsProf at hfit
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hfit
  rcases hfit with h1 | ⟨h2, hf2⟩
  · obtain ⟨P⟩ := hP false (by simp)
    exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues P (fitsAnyBook_of_fast h1)
  · obtain ⟨P⟩ := hP true (fun _ => h2)
    exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues P (fitsAnyBook_of_fast hf2)

private theorem close_from_pairFitsProf {pid : ProfId} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : WideShrink.Rows (profOf pid) F Crt)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G G0 : Jet} {iv1 iv2 : ChoiceRec}
    (hR0 : (R.slot 0).out.exception = G0)
    (hRk : ∀ k : Fin 5, k ≠ 0 → (R.slot k).out.exception = G)
    (hfit : pairFitsProf pid iv1 iv2 = true)
    (hP1 : ∀ c : Bool, (c = true → iv1.has2 = true) →
      Nonempty (NormalPiece F Crt (zeroSet F G) (iv1.pick c).f (iv1.pick c).e (iv1.pick c).v))
    (hP2 : ∀ c : Bool, (c = true → iv2.has2 = true) →
      Nonempty (NormalPiece F Crt (zeroSet F G0) (iv2.pick c).f (iv2.pick c).e (iv2.pick c).v)) :
    Γ.card ≤ 274800650880719608 := by
  have combine : ∀ (c1 c2 : Bool), (c1 = true → iv1.has2 = true) → (c2 = true → iv2.has2 = true) →
      Nonempty (NormalPiece F Crt
        (Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0))
        ((iv1.pick c1).f + (iv2.pick c2).f) ((iv1.pick c1).e + (iv2.pick c2).e) ((iv1.pick c1).v + (iv2.pick c2).v)) := by
    intro c1 c2 hc1 hc2
    obtain ⟨P1⟩ := hP1 c1 hc1
    obtain ⟨P2⟩ := hP2 c2 hc2
    refine ⟨(P1.union P2).mono ?_ le_rfl le_rfl le_rfl⟩
    intro γ hγ
    simp only [mem_filter] at hγ
    obtain ⟨hγΓ, k, hzk⟩ := hγ
    by_cases hk0 : k = 0
    · subst hk0; rw [hR0] at hzk
      exact mem_union_right _ (mem_filter.mpr ⟨hγΓ, hzk⟩)
    · rw [hRk k hk0] at hzk
      exact mem_union_left _ (mem_filter.mpr ⟨hγΓ, hzk⟩)
  unfold pairFitsProf at hfit
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hfit
  rcases hfit with ((h00 | ⟨h1, h10⟩) | ⟨h2, h01⟩) | ⟨⟨h1, h2⟩, h11⟩
  · obtain ⟨P⟩ := combine false false (by simp) (by simp)
    exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues P (fitsAnyBook_of_fast h00)
  · obtain ⟨P⟩ := combine true false (fun _ => h1) (by simp)
    exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues P (fitsAnyBook_of_fast h10)
  · obtain ⟨P⟩ := combine false true (by simp) (fun _ => h2)
    exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues P (fitsAnyBook_of_fast h01)
  · obtain ⟨P⟩ := combine true true (fun _ => h1) (fun _ => h2)
    exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues P (fitsAnyBook_of_fast h11)

private theorem handleH1pSubcase2 {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (rg : RGSData Crt (word M)) (sd : SlotData Crt (word M))
    (hsd_hk : sd.hk = rg.hk)
    (hcanon0 : ∀ k : Fin 5, (rg.r k).val = 0 → sd.canon k = hkEx (rg.hk k))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128643 - 1 ≤
      RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hHvy : IsHeavy G)
    (comAux1 : Common (evaluated Crt (word M) auxBank1.shape (aux1Cutoff M.overhead.toNat)) G)
    (com2 : Common (evaluated Crt (word M) (helperBank 2).shape (helperCutoff 2 M.overhead.toNat)) G)
    (com3 : Common (evaluated Crt (word M) (helperBank 3).shape (helperCutoff 3 M.overhead.toNat)) G)
    (com4 : Common (evaluated Crt (word M) (helperBank 4).shape (helperCutoff 4 M.overhead.toNat)) G)
    (hsmax28 : seedDegree G ≤ smaxMask 28 (jetDegree G))
    (hAv3 : ∀ k : Fin 5, ((3 >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q)
    (hnotAssoc0 : (rg.hk 0).isNonaff → ¬ Associated G (sd.canon 0))
    (hsmax0_28 : (rg.hk 0).isNonaff → rg.r 1 = rg.r 0 →
      seedDegree (sd.canon 0) ≤ smaxMask 3 (jetDegree (sd.canon 0)))
    (hsmax0_30 : (rg.hk 0).isNonaff → rg.r 1 ≠ rg.r 0 →
      seedDegree (sd.canon 0) ≤ smaxMask 1 (jetDegree (sd.canon 0)))
    (hAv0_28 : (rg.hk 0).isNonaff → ∀ k : Fin 5, ((28 >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ sd.canon 0 ∣ Q)
    (hAv0_30 : (rg.hk 0).isNonaff → rg.r 1 ≠ rg.r 0 → ∀ k : Fin 5, ((30 >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ sd.canon 0 ∣ Q) :
    Γ.card ≤ 274800650880719608 := by
  by_cases hDpG : IsDeep G
  · -- Sub-branch 1: `G` is deep → unconditional `h1p_k0_dp`
    have hidp : isDeepOf (jetDegree G) (seedDegree G) = true :=
      (isDeepOf_eq_true_iff jd2 jd7).mpr hDpG
    have hok := h1pS2_deep_ok
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨iv, hiv, _, _, _, hPiv⟩ := choiceRec_of_heavy F Crt lo hi noPoleBlock residues
      phys prime slope jd2 jd7 sd1 wtConst hHvy (amask := 3) (wm := 0) (dm := 0) (hh1p := false)
      (by decide) (by decide) (by decide) (by decide) (by rw [hidp]; exact hok.1)
      (by simpa using hsmax28) hAv3 (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [hidp] at hiv
    obtain ⟨R, hR⟩ := buildRows_h1p_k0_dp F Crt lo hi noPoleBlock residues phys slope
      comAux1 com2 com3 com4 hDpG
    exact close_from_choiceFitsProf R lo hi noPoleBlock noPoleProd residues
      (extraF := 0) (G := G) (List.all_eq_true.mp hok.2 iv hiv) (fun c hc => by
        obtain ⟨P⟩ := hPiv c hc
        refine ⟨P.mono (fun γ hγ => ?_) (by simp) le_rfl le_rfl⟩
        simp only [zeroSet, mem_filter] at hγ ⊢
        obtain ⟨hγΓ, k, hzk⟩ := hγ
        rw [hR k] at hzk; exact ⟨hγΓ, hzk⟩)
  · -- Sub-branch 2: `IsHeavy G ∧ ¬ IsDeep G`
    have hidp : isDeepOf (jetDegree G) (seedDegree G) = false := by
      cases h : isDeepOf (jetDegree G) (seedDegree G)
      · rfl
      · exact (hDpG ((isDeepOf_eq_true_iff jd2 jd7).mp h)).elim
    by_cases h0na : (rg.hk 0).isNonaff
    · -- Case B: `H0` is non-affine (`G0 := sd.canon 0`), use pair banks `W4`/`D4` on `(G, G0)`
      have h0na_sd : (sd.hk 0).isNonaff := by rwa [hsd_hk]
      obtain ⟨phys0, p0, sl0, jd2_0, jd7_0, sd1_0, wt0⟩ := sd.nonaffPhys 0 h0na_sd
      have hcop := isRelPrime_of_not_associated prime p0 (hnotAssoc0 h0na)
      have hwt_sum : 514570 ≤
          RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw +
          RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys0.raw := by
        have h1 := Nat.mul_le_mul_right 128643 jd2
        have h2 := Nat.mul_le_mul_right 128643 jd2_0
        omega
      have hW4_pair := PairBanks.avoiding_W4 lo hi Crt (word M) phys phys0 prime.irreducible p0.irreducible hcop
        (by omega) (by omega) (usesSeed_of_sd1 sd1) (usesSeed_of_sd1 sd1_0) (by omega) hwt_sum (by omega)
      have hD4_pair := PairBanks.avoiding_D4 lo hi Crt (word M) phys phys0 prime.irreducible p0.irreducible hcop
        (by omega) (by omega) (usesSeed_of_sd1 sd1) (usesSeed_of_sd1 sd1_0) (by omega) hwt_sum (by omega)
      have hW4_ex : ∃ w4f ∈ ([0, 1] : List ℕ),
          ((if w4f == 0 then 0 else 1) = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
            (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179672 M.overhead.toNat 375 - 1), ¬ G ∣ Q) ∧
          ((if w4f == 1 then 0 else 1) = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
            (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179672 M.overhead.toNat 375 - 1), ¬ sd.canon 0 ∣ Q) := by
        rcases hW4_pair with hG | hG0
        · exact ⟨1, by simp, fun _ => hG, fun h => by simp at h⟩
        · exact ⟨0, by simp, fun h => by simp at h, fun _ => hG0⟩
      have hD4_ex : ∃ d4f ∈ ([0, 1] : List ℕ),
          ((if d4f == 0 then 0 else 1) = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
            (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179672 M.overhead.toNat 521 - 1), ¬ G ∣ Q) ∧
          ((if d4f == 1 then 0 else 1) = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
            (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179672 M.overhead.toNat 521 - 1), ¬ sd.canon 0 ∣ Q) := by
        rcases hD4_pair with hG | hG0
        · exact ⟨1, by simp, fun _ => hG, fun h => by simp at h⟩
        · exact ⟨0, by simp, fun h => by simp at h, fun _ => hG0⟩
      obtain ⟨w4f, hw4m, hW4G, hW40⟩ := hW4_ex
      obtain ⟨d4f, hd4m, hD4G, hD40⟩ := hD4_ex
      set wi : ℕ := if w4f == 0 then 0 else 1
      set di : ℕ := if d4f == 0 then 0 else 1
      set w0 : ℕ := if w4f == 1 then 0 else 1
      set d0 : ℕ := if d4f == 1 then 0 else 1
      have hwi_le : wi ≤ 2 := by dsimp [wi]; split_ifs <;> decide
      have hdi_le : di ≤ 2 := by dsimp [di]; split_ifs <;> decide
      have hw0_le : w0 ≤ 2 := by dsimp [w0]; split_ifs <;> decide
      have hd0_le : d0 ≤ 2 := by dsimp [d0]; split_ifs <;> decide
      -- Uniform closure given `am0 ∈ {28, 30}`
      have closeCaseB : ∀ (am0 : ℕ) (ham1 : 1 ≤ am0) (ham30 : am0 ≤ 30)
          (hsmax0 : seedDegree (sd.canon 0) ≤ smaxMask (31 - am0) (jetDegree (sd.canon 0)))
          (hAv0 : ∀ k : Fin 5, ((am0 >>> k.val) &&& 1) = 1 →
            ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ sd.canon 0 ∣ Q)
          (hokB :
            (!(heavyIvls 3 wi di false false).isEmpty &&
             !(lightPerA am0 w0 d0).isEmpty &&
             !(heavyIvls am0 w0 d0 false false).isEmpty &&
             !(heavyIvls am0 w0 d0 false true).isEmpty &&
             (heavyIvls 3 wi di false false).all (fun xi =>
               (lightPerA am0 w0 d0).all (pairFitsProf .h1p_na_hvy xi) &&
               (heavyIvls am0 w0 d0 false false).all (pairFitsProf .h1p_hvy_hvy xi) &&
               (heavyIvls am0 w0 d0 false true).all (pairFitsProf .h1p_dp_hvy xi))) = true),
          Γ.card ≤ 274800650880719608 := by
        intro am0 ham1 ham30 hsmax0 hAv0 hokB
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hokB
        obtain ⟨⟨⟨⟨hneG, hneL0⟩, hneH0⟩, hneD0⟩, hallG⟩ := hokB
        obtain ⟨xi, hxi_mem, _, _, _, hPxi⟩ := choiceRec_of_heavy F Crt lo hi noPoleBlock residues
          phys prime slope jd2 jd7 sd1 wtConst hHvy (amask := 3) (wm := wi) (dm := di) (hh1p := false)
          (by decide) (by decide) hwi_le hdi_le (by rw [hidp]; exact hneG)
          (by simpa using hsmax28) hAv3 (by simp) hW4G hD4G
          (fun h => by dsimp [wi] at h; split_ifs at h <;> omega)
          (fun h => by dsimp [di] at h; split_ifs at h <;> omega)
        rw [hidp] at hxi_mem
        have hxi_ok := hallG xi hxi_mem
        obtain ⟨⟨hL0_ok, hH0_ok⟩, hD0_ok⟩ := hxi_ok
        by_cases hHvy0 : IsHeavy (sd.canon 0)
        · by_cases hDp0 : IsDeep (sd.canon 0)
          · have hidp0 : isDeepOf (jetDegree (sd.canon 0)) (seedDegree (sd.canon 0)) = true :=
              (isDeepOf_eq_true_iff jd2_0 jd7_0).mpr hDp0
            obtain ⟨x0, hx0_mem, _, _, _, hPx0⟩ := choiceRec_of_heavy F Crt lo hi noPoleBlock residues
              phys0 p0 sl0 jd2_0 jd7_0 sd1_0 wt0 hHvy0 (amask := am0) (wm := w0) (dm := d0) (hh1p := false)
              ham1 ham30 hw0_le hd0_le (by rw [hidp0]; exact hneD0) hsmax0 hAv0 (by simp) hW40 hD40
              (fun h => by dsimp [w0] at h; split_ifs at h <;> omega)
              (fun h => by dsimp [d0] at h; split_ifs at h <;> omega)
            rw [hidp0] at hx0_mem
            obtain ⟨R, hR0, hRk⟩ := buildRows_h1p_two F Crt lo hi noPoleBlock residues sd phys slope hHvy
              comAux1 com2 com3 com4 ⟨3, by decide⟩ (fun _ => h0na_sd) (fun _ => hHvy0) (fun _ => hDp0)
            exact close_from_pairFitsProf R lo hi noPoleBlock noPoleProd residues hR0 hRk
              (hD0_ok x0 hx0_mem) hPxi hPx0
          · have hidp0 : isDeepOf (jetDegree (sd.canon 0)) (seedDegree (sd.canon 0)) = false := by
              cases h : isDeepOf (jetDegree (sd.canon 0)) (seedDegree (sd.canon 0))
              · rfl
              · exact (hDp0 ((isDeepOf_eq_true_iff jd2_0 jd7_0).mp h)).elim
            obtain ⟨x0, hx0_mem, _, _, _, hPx0⟩ := choiceRec_of_heavy F Crt lo hi noPoleBlock residues
              phys0 p0 sl0 jd2_0 jd7_0 sd1_0 wt0 hHvy0 (amask := am0) (wm := w0) (dm := d0) (hh1p := false)
              ham1 ham30 hw0_le hd0_le (by rw [hidp0]; exact hneH0) hsmax0 hAv0 (by simp) hW40 hD40
              (fun h => by dsimp [w0] at h; split_ifs at h <;> omega)
              (fun h => by dsimp [d0] at h; split_ifs at h <;> omega)
            rw [hidp0] at hx0_mem
            obtain ⟨R, hR0, hRk⟩ := buildRows_h1p_two F Crt lo hi noPoleBlock residues sd phys slope hHvy
              comAux1 com2 com3 com4 ⟨2, by decide⟩ (fun _ => h0na_sd) (fun _ => hHvy0) (fun h => by simp at h)
            exact close_from_pairFitsProf R lo hi noPoleBlock noPoleProd residues hR0 hRk
              (hH0_ok x0 hx0_mem) hPxi hPx0
        · obtain ⟨x0, hx0_mem, _, _, _, _, hPx0⟩ := choiceRec_of_light F Crt lo hi noPoleBlock residues
            phys0 p0 sl0 jd2_0 jd7_0 sd1_0 wt0 hHvy0 (amask := am0) (wm := w0) (dm := d0)
            ham1 ham30 hw0_le hd0_le hneL0 hsmax0 hAv0 hW40 hD40
            (fun h => by dsimp [w0] at h; split_ifs at h <;> omega)
            (fun h => by dsimp [d0] at h; split_ifs at h <;> omega)
          obtain ⟨R, hR0, hRk⟩ := buildRows_h1p_two F Crt lo hi noPoleBlock residues sd phys slope hHvy
            comAux1 com2 com3 com4 ⟨1, by decide⟩ (fun _ => h0na_sd) (fun h => by simp at h) (fun h => by simp at h)
          exact close_from_pairFitsProf R lo hi noPoleBlock noPoleProd residues hR0 hRk
            (hL0_ok x0 hx0_mem) hPxi hPx0
      by_cases hr10 : rg.r 1 = rg.r 0
      · have hok := List.all_eq_true.mp (List.all_eq_true.mp h1pS2_hvy_caseB_ok w4f hw4m) d4f hd4m
        exact closeCaseB 28 (by decide) (by decide) (hsmax0_28 h0na hr10) (hAv0_28 h0na) hok
      · have hok := List.all_eq_true.mp (List.all_eq_true.mp h1pS2_hvy_caseB_am30_ok w4f hw4m) d4f hd4m
        exact closeCaseB 30 (by decide) (by decide) (hsmax0_30 h0na hr10) (hAv0_30 h0na hr10) hok
    · -- Case A: `H0` is unit or affine → `h1p_raw_hvy`
      have hok := h1pS2_hvy_caseA_ok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      obtain ⟨iv, hiv, _, _, _, hPiv⟩ := choiceRec_of_heavy F Crt lo hi noPoleBlock residues
        phys prime slope jd2 jd7 sd1 wtConst hHvy (amask := 3) (wm := 0) (dm := 0) (hh1p := false)
        (by decide) (by decide) (by decide) (by decide) (by rw [hidp]; exact hok.1)
        (by simpa using hsmax28) hAv3 (by simp) (by simp) (by simp) (by simp) (by simp)
      rw [hidp] at hiv
      obtain ⟨R, hR0, hRk⟩ := buildRows_h1p_two F Crt lo hi noPoleBlock residues sd phys slope hHvy
        comAux1 com2 com3 com4 ⟨0, by decide⟩ (fun h => by simp at h) (fun h => by simp at h) (fun h => by simp at h)
      have hr00 : (rg.r 0).val = 0 := (rg.hr0 0).mpr h0na
      obtain ⟨Paff0⟩ := slot_affine_piece F Crt hi 0 (rg.hk 0) h0na
      exact close_from_choiceFitsProf R lo hi noPoleBlock noPoleProd residues
        (extraF := affineFeeK 0) (G := G) (List.all_eq_true.mp hok.2 iv hiv) (fun c hc => by
          obtain ⟨PG⟩ := hPiv c hc
          refine ⟨(Paff0.union PG).mono ?_ le_rfl (by simp) (by simp)⟩
          intro γ hγ
          simp only [mem_filter] at hγ
          obtain ⟨hγΓ, k, hzk⟩ := hγ
          by_cases hk0 : k = 0
          · subst hk0; rw [hR0, hcanon0 0 hr00] at hzk
            exact mem_union_left _ (mem_filter.mpr ⟨hγΓ, hzk⟩)
          · rw [hRk k hk0] at hzk
            exact mem_union_right _ (mem_filter.mpr ⟨hγΓ, hzk⟩))

private def caseII_a2_49_54 : RescuePlans.NormalEntry :=
  ⟨[.solo 0, .solo 1, .solo 2, .solo 3, .solo 4, .solo 8], 2, 56,
    24548841556474254, 24168941922252057, 156609661920, 89, 1331, 4, 10, 0, 1⟩

private theorem caseII_a2_49_54_ok : caseII_a2_49_54.toSpec.ok = true := by decide +kernel

private theorem caseII_a2_49_54_fit :
    let (pc, dc, wc, oC, sC) := profParams .p_31_31_31_0_0
    fastFitsAnyBook pc dc wc oC sC 24548841556474254 89 1331 = true := by decide +kernel

private theorem caseII_a2_49_54_lw :
    let (pc, dc, wc, oC, sC) := profParams .p_31_31_31_0_0
    fastFitsAnyBook pc dc wc oC sC _root_.B2351.Lower6960.Prefix6969Early.lowFee 0 0 = true := by decide +kernel

/-! ### 5. Unconditional Near-Model Count Theorem on `[2351, 2428]` -/

theorem count {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    Γ.card ≤ 274800650880719608 := by
  let rg := buildRGS lo hi Crt (word M)
  let m := max5 (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4)
  let part := partOfRGS (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4)
  have hrm : ∀ k : Fin 5, (rg.r k).val ≤ m := fun k => by fin_cases k <;> simp [m, max5]
  have hprops := rgs_props (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4) rg.hrgs
  have hr_vec : ![rg.r 0, rg.r 1, rg.r 2, rg.r 3, rg.r 4] = rg.r := by ext k; fin_cases k <;> rfl
  simp only [hr_vec] at hprops
  obtain ⟨hnonempty, hbit, hcompBit, hnaBit, hslotBit⟩ := hprops
  have hpart_len : part.length = m := by simp [part, partOfRGS, m]
  -- Canonical representative slot `clsRep i` and prime `clsG i` for each class `i < m`
  have hclsExist : ∀ i (hi_m : i < m), ∃ k : Fin 5, (rg.r k).val = i + 1 := hnonempty
  let clsRep : ∀ i, i < m → Fin 5 := fun i hi_m => Classical.choose (hclsExist i hi_m)
  have hclsRep : ∀ i (hi_m : i < m), (rg.r (clsRep i hi_m)).val = i + 1 :=
    fun i hi_m => Classical.choose_spec (hclsExist i hi_m)
  let clsG : ∀ i, i < m → Jet := fun i hi_m => hkEx (rg.hk (clsRep i hi_m))
  have clsNonaff : ∀ i (hi_m : i < m), (rg.hk (clsRep i hi_m)).isNonaff := fun i hi_m => by
    by_contra hno; have := (rg.hr0 (clsRep i hi_m)).mpr hno; have := hclsRep i hi_m; omega
  have clsPhysEx : ∀ i (hi_m : i < m),
      ∃ phys : HelperPhysicalModel.Model Crt (clsG i hi_m),
        Prime (clsG i hi_m) ∧ (clsG i hi_m).natDegree = 1 ∧
        2 ≤ jetDegree (clsG i hi_m) ∧ jetDegree (clsG i hi_m) ≤ 7 ∧
        1 ≤ seedDegree (clsG i hi_m) ∧ seedDegree (clsG i hi_m) ≤ 56 ∧
        jetDegree (clsG i hi_m) * 128643 - 1 ≤
          RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
    intro i hi_m
    have hna := clsNonaff i hi_m
    dsimp only [clsG]
    cases h : rg.hk (clsRep i hi_m) with
    | unit _ => rw [h] at hna; exact hna.elim
    | aff _ _ _ _ _ _ => rw [h] at hna; exact hna.elim
    | nonaff G phys _ pr sl j2 j7 s1 sLt wC =>
      have hs56 : seedDegree G ≤ 56 := by
        have hfc : forbidCutoff (clsRep i hi_m) (jetDegree G) ≤ 57 := by
          unfold forbidCutoff; split <;> omega
        omega
      exact ⟨phys, pr, sl, j2, j7, s1, hs56, wC⟩
  let clsPhys : ∀ i (hi_m : i < m), HelperPhysicalModel.Model Crt (clsG i hi_m) :=
    fun i hi_m => Classical.choose (clsPhysEx i hi_m)
  have clsSpec : ∀ i (hi_m : i < m),
      Prime (clsG i hi_m) ∧ (clsG i hi_m).natDegree = 1 ∧
      2 ≤ jetDegree (clsG i hi_m) ∧ jetDegree (clsG i hi_m) ≤ 7 ∧
      1 ≤ seedDegree (clsG i hi_m) ∧ seedDegree (clsG i hi_m) ≤ 56 ∧
      jetDegree (clsG i hi_m) * 128643 - 1 ≤
        RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys i hi_m).raw :=
    fun i hi_m => Classical.choose_spec (clsPhysEx i hi_m)
  have clsCommon : ∀ i (hi_m : i < m) (k : Fin 5), (rg.r k).val = i + 1 →
      Common (evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)) (clsG i hi_m) := by
    intro i hi_m k hrk
    have hna_k : (rg.hk k).isNonaff := by by_contra hno; have := (rg.hr0 k).mpr hno; omega
    have hna_r := clsNonaff i hi_m
    have heq_r : rg.r k = rg.r (clsRep i hi_m) := Fin.ext (by rw [hrk, hclsRep i hi_m])
    have hass : Associated (hkEx (rg.hk k)) (clsG i hi_m) := (rg.hassoc k (clsRep i hi_m) hna_k hna_r).mp heq_r
    cases h : rg.hk k with
    | unit _ => rw [h] at hna_k; exact hna_k.elim
    | aff _ _ _ _ _ _ => rw [h] at hna_k; exact hna_k.elim
    | nonaff G' _ com' _ _ _ _ _ _ _ => rw [h] at hass; exact common_of_associated hass com'
  have clsSmax : ∀ i (hi_m : i < m),
      seedDegree (clsG i hi_m) ≤ smaxMask (part[i]'(by omega)) (jetDegree (clsG i hi_m)) := by
    intro i hi_m
    have hsp := clsSpec i hi_m
    apply smaxMask_of_forbid hsp.2.2.2.2.2.1
    intro k hbk
    have hrk : (rg.r k).val = i + 1 := by
      have := hbit i hi_m k
      rw [beq_iff_eq.mpr hbk] at this
      exact beq_iff_eq.mp this.symm
    exact HelperForbid.forbid_helper lo hi Crt (word M) (clsPhys i hi_m) k (clsCommon i hi_m k hrk)
      hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.2.2
  have clsAvoidsH : ∀ i (hi_m : i < m) (k : Fin 5),
      (((31 - part[i]'(by omega)) >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ clsG i hi_m ∣ Q := by
    intro i hi_m k hbk
    have hne_rk : (rg.r k).val ≠ i + 1 := by
      have := hcompBit i hi_m k
      rw [beq_iff_eq.mpr hbk] at this
      exact bne_iff_ne.mp this.symm
    have hsp := clsSpec i hi_m
    exact avoids_helper_of_not_associated lo hi Crt (word M) k (rg.hk k) hsp.1 (by omega)
      (usesSeed_of_sd1 hsp.2.2.2.2.1) hsp.2.2.1 (fun G' phys com p' sl' j2 j7 s1 sL wC hkk hass => by
        have hna_k : (rg.hk k).isNonaff := by rw [hkk]; trivial
        have hna_r := clsNonaff i hi_m
        have heq_r : rg.r (clsRep i hi_m) = rg.r k :=
          (rg.hassoc (clsRep i hi_m) k hna_r hna_k).mpr (by rw [hkk]; exact hass)
        have := congrArg Fin.val heq_r
        rw [hclsRep i hi_m] at this
        exact hne_rk this.symm)
  have clsNotAssoc : ∀ i₁ (h₁ : i₁ < m) i₂ (h₂ : i₂ < m), i₁ ≠ i₂ → ¬ Associated (clsG i₁ h₁) (clsG i₂ h₂) := by
    intro i₁ h₁ i₂ h₂ hne ha
    have heq := (rg.hassoc (clsRep i₁ h₁) (clsRep i₂ h₂) (clsNonaff i₁ h₁) (clsNonaff i₂ h₂)).mpr ha
    have := congrArg Fin.val heq
    rw [hclsRep i₁ h₁, hclsRep i₂ h₂] at this
    omega
  -- Build unified `SlotData`
  let canon : Fin 5 → Jet := fun k =>
    if hpos : 0 < (rg.r k).val then clsG ((rg.r k).val - 1) (by have := hrm k; omega) else hkEx (rg.hk k)
  have hcanon0 : ∀ k : Fin 5, (rg.r k).val = 0 → canon k = hkEx (rg.hk k) := fun k hz => by
    dsimp only [canon]; rw [dif_neg (by omega)]
  have hcanonP : ∀ k : Fin 5, ∀ hpos : 0 < (rg.r k).val,
      canon k = clsG ((rg.r k).val - 1) (by have := hrm k; omega) := fun k hpos => by
    dsimp only [canon]; rw [dif_pos hpos]
  let sd : SlotData Crt (word M) := {
    hk := rg.hk
    canon := canon
    hcanon := fun k => by
      by_cases hpos : 0 < (rg.r k).val
      · rw [hcanonP k hpos]
        have hna : (rg.hk k).isNonaff := by by_contra hno; have := (rg.hr0 k).mpr hno; omega
        have hcom := clsCommon ((rg.r k).val - 1) (by have := hrm k; omega) k (by omega)
        cases h : rg.hk k with
        | unit _ => rw [h] at hna; exact hna.elim
        | aff _ _ _ _ _ _ => rw [h] at hna; exact hna.elim
        | nonaff _ _ _ _ _ _ _ _ _ _ => exact hcom
      · have hz : (rg.r k).val = 0 := by omega
        rw [hcanon0 k hz]
        have hnna := (rg.hr0 k).mp hz
        cases h : rg.hk k with
        | unit _ => rfl
        | aff _ _ _ _ _ _ => rfl
        | nonaff _ _ _ _ _ _ _ _ _ _ => rw [h] at hnna; exact (hnna trivial).elim
    nonaffPhys := fun k hna => by
      have hpos : 0 < (rg.r k).val := by
        have : (rg.r k).val ≠ 0 := fun hz => ((rg.hr0 k).mp hz) hna
        omega
      rw [hcanonP k hpos]
      have hsp := clsSpec ((rg.r k).val - 1) (by have := hrm k; omega)
      exact ⟨clsPhys ((rg.r k).val - 1) (by have := hrm k; omega),
        hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.2⟩
  }
  -- Helper: dispatch `H1'` Subcase 2 whenever some class `i < m` has `part[i] = 28 ∧ IsHeavy (clsG i)` and divides `auxBank1`
  have dispatchH1pS2 : ∀ i (hi_m : i < m),
      part[i]'(by omega) = 28 → IsHeavy (clsG i hi_m) →
      (¬ ∃ Q ∈ evaluated Crt (word M) auxBank1.shape (aux1Cutoff M.overhead.toNat), ¬ clsG i hi_m ∣ Q) →
      Γ.card ≤ 274800650880719608 := by
    intro i hi_m hp28 hHvy hnoAv
    have hsp := clsSpec i hi_m
    have hallAux : ∀ Q ∈ evaluated Crt (word M) auxBank1.shape (aux1Cutoff M.overhead.toNat), clsG i hi_m ∣ Q := by
      intro Q hQ; by_contra hnd; exact hnoAv ⟨Q, hQ, hnd⟩
    have comAux1 : Common (evaluated Crt (word M) auxBank1.shape (aux1Cutoff M.overhead.toNat)) (clsG i hi_m) :=
      ⟨hsp.1.irreducible, by omega, usesSeed_of_sd1 hsp.2.2.2.2.1, hallAux⟩
    have hrk_of_bit : ∀ k : Fin 5, ((28 >>> k.val) &&& 1) = 1 → (rg.r k).val = i + 1 := by
      intro k hk
      have hb := hbit i hi_m k
      rw [hp28, beq_iff_eq.mpr hk] at hb
      exact beq_iff_eq.mp hb.symm
    have hcom2 := clsCommon i hi_m 2 (hrk_of_bit 2 (by decide))
    have hcom3 := clsCommon i hi_m 3 (hrk_of_bit 3 (by decide))
    have hcom4 := clsCommon i hi_m 4 (hrk_of_bit 4 (by decide))
    have hsmax28 : seedDegree (clsG i hi_m) ≤ smaxMask 28 (jetDegree (clsG i hi_m)) := by
      have := clsSmax i hi_m; rwa [hp28] at this
    have hAv3 : ∀ k : Fin 5, ((3 >>> k.val) &&& 1) = 1 →
        ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ clsG i hi_m ∣ Q := by
      intro k hk; exact clsAvoidsH i hi_m k (by rw [hp28]; exact hk)
    have hr0_ne : (rg.r 0).val ≠ i + 1 := by
      have hb := hbit i hi_m 0; rw [hp28] at hb; simp at hb; exact hb
    have hnotAssoc0 : (rg.hk 0).isNonaff → ¬ Associated (clsG i hi_m) (sd.canon 0) := by
      intro h0na
      have hpos0 : 0 < (rg.r 0).val := by
        have : (rg.r 0).val ≠ 0 := fun hz => ((rg.hr0 0).mp hz) h0na
        omega
      rw [show sd.canon 0 = clsG ((rg.r 0).val - 1) (by have := hrm 0; omega) from hcanonP 0 hpos0]
      exact clsNotAssoc i hi_m ((rg.r 0).val - 1) (by have := hrm 0; omega) (by omega)
    have h0_smax_k : ∀ (h0na : (rg.hk 0).isNonaff) (k : Fin 5), rg.r k = rg.r 0 →
        seedDegree (sd.canon 0) < forbidCutoff k (jetDegree (sd.canon 0)) := by
      intro h0na k hrk
      have hpos0 : 0 < (rg.r 0).val := by
        have : (rg.r 0).val ≠ 0 := fun hz => ((rg.hr0 0).mp hz) h0na
        omega
      set i0 := (rg.r 0).val - 1
      have hi0 : i0 < m := by have := hrm 0; omega
      have hc0 : sd.canon 0 = clsG i0 hi0 := hcanonP 0 hpos0
      rw [hc0]
      have hsp0 := clsSpec i0 hi0
      exact HelperForbid.forbid_helper lo hi Crt (word M) (clsPhys i0 hi0) k
        (clsCommon i0 hi0 k (by rw [hrk]; omega)) hsp0.2.2.1 hsp0.2.2.2.1 hsp0.2.2.2.2.2.2
    have h0_sd56 : (rg.hk 0).isNonaff → seedDegree (sd.canon 0) ≤ 56 := by
      intro h0na
      have hpos0 : 0 < (rg.r 0).val := by
        have : (rg.r 0).val ≠ 0 := fun hz => ((rg.hr0 0).mp hz) h0na
        omega
      rw [show sd.canon 0 = clsG ((rg.r 0).val - 1) (by have := hrm 0; omega) from hcanonP 0 hpos0]
      exact (clsSpec ((rg.r 0).val - 1) (by have := hrm 0; omega)).2.2.2.2.2.1
    have hsmax0_28 : (rg.hk 0).isNonaff → rg.r 1 = rg.r 0 →
        seedDegree (sd.canon 0) ≤ smaxMask 3 (jetDegree (sd.canon 0)) := by
      intro h0na hr10
      apply smaxMask_of_forbid (h0_sd56 h0na)
      intro k hk
      fin_cases k
      · exact h0_smax_k h0na 0 rfl
      · exact h0_smax_k h0na 1 hr10
      · simp at hk
      · simp at hk
      · simp at hk
    have hsmax0_30 : (rg.hk 0).isNonaff → rg.r 1 ≠ rg.r 0 →
        seedDegree (sd.canon 0) ≤ smaxMask 1 (jetDegree (sd.canon 0)) := by
      intro h0na _
      apply smaxMask_of_forbid (h0_sd56 h0na)
      intro k hk
      fin_cases k
      · exact h0_smax_k h0na 0 rfl
      · simp at hk
      · simp at hk
      · simp at hk
      · simp at hk
    have h0_av_ne : ∀ (h0na : (rg.hk 0).isNonaff) (k : Fin 5), rg.r k ≠ rg.r 0 →
        ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ sd.canon 0 ∣ Q := by
      intro h0na k hne
      have hpos0 : 0 < (rg.r 0).val := by
        have : (rg.r 0).val ≠ 0 := fun hz => ((rg.hr0 0).mp hz) h0na
        omega
      set i0 := (rg.r 0).val - 1
      have hi0 : i0 < m := by have := hrm 0; omega
      have hc0 : sd.canon 0 = clsG i0 hi0 := hcanonP 0 hpos0
      rw [hc0]
      have hne_val : (rg.r k).val ≠ i0 + 1 := by intro h; exact hne (Fin.ext (by omega))
      have hkb : (((31 - part[i0]'(by omega)) >>> k.val) &&& 1) = 1 := by
        have hb := hcompBit i0 hi0 k
        have hbn : ((rg.r k).val != i0 + 1) = true := bne_iff_ne.mpr hne_val
        rw [hbn] at hb; exact beq_iff_eq.mp hb
      exact clsAvoidsH i0 hi0 k hkb
    have hAv0_28 : (rg.hk 0).isNonaff → ∀ k : Fin 5, ((28 >>> k.val) &&& 1) = 1 →
        ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ sd.canon 0 ∣ Q := by
      intro h0na k hk
      apply h0_av_ne h0na k
      intro heq
      have h1 := congrArg Fin.val heq
      rw [hrk_of_bit k hk] at h1
      exact hr0_ne h1.symm
    have hAv0_30 : (rg.hk 0).isNonaff → rg.r 1 ≠ rg.r 0 → ∀ k : Fin 5, ((30 >>> k.val) &&& 1) = 1 →
        ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ sd.canon 0 ∣ Q := by
      intro h0na hr10 k hk
      fin_cases k
      · simp at hk
      · exact h0_av_ne h0na 1 hr10
      · exact hAv0_28 h0na 2 (by decide)
      · exact hAv0_28 h0na 3 (by decide)
      · exact hAv0_28 h0na 4 (by decide)
    exact handleH1pSubcase2 F Crt lo hi noPoleBlock noPoleProd residues rg sd rfl hcanon0
      (clsPhys i hi_m) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
      hHvy comAux1 hcom2 hcom3 hcom4 hsmax28 hAv3 hnotAssoc0 hsmax0_28 hsmax0_30 hAv0_28 hAv0_30
  -- Branch on `m = 0`, `m = 1` (Case II / Case I-1), or `2 ≤ m` (Case I-2)!
  by_cases hm0 : m = 0
  · -- **BRANCH 1 (`m = 0`): all 5 helpers are unit or affine (`p_0_0_0_0_0`)**
    have hpnil : part = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hna0 : nonaffMask part = 0 := by simp [hpnil, nonaffMask]
    have hclose0 : profClosesConcrete (nonaffMask part) part [] .p_0_0_0_0_0 = true := by
      unfold profClosesConcrete
      simp only [hpnil, List.zip_nil_right, sumBoxesMask, hna0, profKillMask]
      exact branch1_ok
    exact close_from_profCloses F Crt lo hi noPoleBlock noPoleProd residues rg m rfl part rfl
      0 0 (by simp [hm0]) (by simp [hm0]) clsG sd hcanon0 hcanonP rfl
      (fun i hi => by omega) (fun i hi => by omega) [] (by simp [hm0])
      (fun i hi => by omega) .p_0_0_0_0_0
      (by simp [profAllowedFor, hna0, slotsMaskOf, hpnil, profIsH1p, profNaMask, profHvyMask, profDpMask])
      hclose0
  · by_cases hm1 : m = 1
    · have h0m : 0 < m := by omega
      have hp_eq : part = [part[0]'(by omega)] :=
        List.ext_getElem (by simp [hpart_len, hm1]) (fun i h1 h2 => by
          have hi0 : i = 0 := by simp at h2; omega
          subst hi0; rfl)
      have hsm_le : part[0]'(by omega) ≤ 31 := by
        have hp0 : part[0]'(by omega) = smaskForPrime (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4) 1 := by
          simp [part, partOfRGS]
        rw [hp0]; unfold smaskForPrime; split_ifs <;> omega
      have hsm_pos : 1 ≤ part[0]'(by omega) := by
        obtain ⟨k, hk⟩ := hnonempty 0 h0m
        have hb := hbit 0 h0m k
        rw [hk, beq_self_eq_true] at hb
        have h1 : ((part[0]'(by omega) >>> k.val) &&& 1) = 1 := beq_iff_eq.mp hb
        by_contra h0; have : part[0]'(by omega) = 0 := by omega
        rw [this] at h1; simp at h1
      by_cases h31 : part[0]'(by omega) = 31
      · -- **CASE II (`part = [31]`): ALL 5 HELPERS SHARE `G := clsG 0 h0m`!**
        set G := clsG 0 h0m
        set phys := clsPhys 0 h0m
        have hsp := clsSpec 0 h0m
        change Prime G ∧ G.natDegree = 1 ∧ 2 ≤ jetDegree G ∧ jetDegree G ≤ 7 ∧
          1 ≤ seedDegree G ∧ seedDegree G ≤ 56 ∧
          jetDegree G * 128643 - 1 ≤
            RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw at hsp
        have hsmax31 : seedDegree G ≤ smaxMask 31 (jetDegree G) := by
          have := clsSmax 0 h0m; rwa [h31] at this
        have ha_mem : jetDegree G ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) := by
          have := hsp.2.2.1; have := hsp.2.2.2.1; simp; omega
        have hcov := List.all_eq_true.mp (List.all_eq_true.mp caseII_covers_all (jetDegree G) ha_mem)
          (seedDegree G - 1) (List.mem_range.mpr (by have := hsp.2.2.2.2.1; omega))
        have hs_eq : seedDegree G - 1 + 1 = seedDegree G := by have := hsp.2.2.2.2.1; omega
        simp only [hs_eq] at hcov
        obtain ⟨r, hr_mem, hmatch⟩ := List.any_eq_true.mp hcov
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hmatch
        obtain ⟨⟨⟨⟨hra, hrlo⟩, hrhi⟩, hhv_eq⟩, hdp_eq⟩ := hmatch
        have hrok := List.all_eq_true.mp caseII_all_ok r hr_mem
        unfold caseIIOneOk at hrok
        simp only [Bool.and_eq_true, beq_iff_eq] at hrok
        obtain ⟨⟨⟨⟨hkm0, hallow_r⟩, hentry⟩, hfit_r⟩, hlw_r⟩ := hrok
        have hna31 : nonaffMask part = 31 := by rw [hp_eq, h31]; rfl
        let hmask : ℕ := if IsHeavy G then 1 else 0
        let dmask : ℕ := if IsDeep G then 1 else 0
        have hhm_lt : hmask < 1 <<< m := by dsimp [hmask]; rw [hm1]; split_ifs <;> decide
        have hdm_lt : dmask < 1 <<< m := by dsimp [dmask]; rw [hm1]; split_ifs <;> decide
        have hHvyCls : ∀ i (hi_m : i < m), (((hmask >>> i) &&& 1) == 1) = true ↔ IsHeavy (clsG i hi_m) := by
          intro i hi_m; have hi0 : i = 0 := by omega
          subst hi0; dsimp only [hmask, G]; split_ifs with h <;> simp [h]
        have hDpCls : ∀ i (hi_m : i < m), (((dmask >>> i) &&& 1) == 1) = true ↔ IsDeep (clsG i hi_m) := by
          intro i hi_m; have hi0 : i = 0 := by omega
          subst hi0; dsimp only [dmask, G]; split_ifs with h <;> simp [h]
        have hhv_iff : Nat.ble (heavyMinOf r.a) r.slo = true ↔ IsHeavy G := by
          rw [hra, hhv_eq, Nat.ble_eq]
          constructor
          · intro hge
            have := PieceBridge.seed_lt_heavyMin_of_not_isHeavy hsp.2.2.1 hsp.2.2.2.1
            by_contra hnh; have := this hnh; omega
          · exact heavyMinOf_le_of_isHeavy hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1
        have hdp_iff : isDeepOf r.a r.slo = true ↔ IsDeep G := by
          rw [hra, hdp_eq]; exact isDeepOf_eq_true_iff hsp.2.2.1 hsp.2.2.2.1
        have hsl_hv : slotsMaskOf part hmask = (if Nat.ble (heavyMinOf r.a) r.slo then 31 else 0) := by
          rw [hp_eq, h31]; dsimp [hmask, slotsMaskOf]
          by_cases hH : IsHeavy G
          · rw [if_pos hH, if_pos (hhv_iff.mpr hH)]; rfl
          · rw [if_neg hH, if_neg (fun h => hH (hhv_iff.mp h))]; rfl
        have hsl_dp : slotsMaskOf part dmask = (if isDeepOf r.a r.slo then 31 else 0) := by
          rw [hp_eq, h31]; dsimp [dmask, slotsMaskOf]
          by_cases hD : IsDeep G
          · rw [if_pos hD, if_pos (hdp_iff.mpr hD)]; rfl
          · rw [if_neg hD, if_neg (fun h => hD (hdp_iff.mp h))]; rfl
        have hallow_p : profAllowedFor (nonaffMask part) (slotsMaskOf part hmask) (slotsMaskOf part dmask) r.pid = true := by
          rwa [hna31, hsl_hv, hsl_dp]
        -- Helper to close Case II with any `NormalPiece` of `(f, e, v)` fitting `r.pid`
        have closeCII : ∀ {f e v : ℕ},
            Nonempty (NormalPiece F Crt (zeroSet F G) f e v) →
            (let (pc, dc, wc, oC, sC) := profParams r.pid; fastFitsAnyBook pc dc wc oC sC f e v = true) →
            Γ.card ≤ 274800650880719608 := by
          intro f e v hPG hfitB
          have hcl : profClosesConcrete (nonaffMask part) part [⟨f, e, v⟩] r.pid = true := by
            unfold profClosesConcrete
            rw [hna31, hp_eq, h31, hkm0]
            have hsum : sumBoxesMask 31 0 (([31] : List ℕ).zip [⟨f, e, v⟩]) = ⟨f, e, v⟩ := by
              simp [sumBoxesMask, affFeeForMask]
            rw [hsum]
            exact fitsAnyBook_of_fast hfitB
          exact close_from_profCloses F Crt lo hi noPoleBlock noPoleProd residues rg m rfl part rfl
            hmask dmask hhm_lt hdm_lt clsG sd hcanon0 hcanonP rfl hHvyCls hDpCls
            [⟨f, e, v⟩] (by simp [hm1])
            (fun i hi_m => by
              have hi0 : i = 0 := by omega
              subst hi0; exact hPG)
            r.pid hallow_p hcl
        -- Handle `r.a = 2, r.slo = 42, 49 ≤ seedDegree G` directly via `solo 0..4, 8` (`threshold 55 = 298785`)!
        by_cases h49 : r.a = 2 ∧ r.slo = 42 ∧ 49 ≤ seedDegree G
        · have ha2 : jetDegree G = 2 := by omega
          have hshi54 : seedDegree G ≤ 56 := by
            have : ∀ x ∈ caseIIEntries, x.a = 2 → x.slo = 42 → x.shi ≤ 56 := by decide
            have h54 := this r hr_mem h49.1 h49.2.1
            omega
          have hpid31 : r.pid = .p_31_31_31_0_0 := by
            have : ∀ x ∈ caseIIEntries, x.a = 2 → x.slo = 42 → x.pid = .p_31_31_31_0_0 := by decide
            exact this r hr_mem h49.1 h49.2.1
          by_cases hlt53 : RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw <
              _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨55, by decide⟩
          · have hcardLW : (zeroSet F G).card ≤ _root_.B2351.Lower6960.Prefix6969Early.lowFee :=
              LowWeight.low_count F (filter_subset _ Γ) lo hi noPoleBlock
                (fun γ hγ => residues γ (mem_filter.mp hγ).1) phys hsp.1 hsp.2.1 ha2 ⟨55, by decide⟩
                (by change seedDegree G ≤ 56; exact hshi54) hlt53 (fun γ hγ => (mem_filter.mp hγ).2)
            exact closeCII ⟨NormalPiece.ofCard F Crt hcardLW⟩ (hpid31 ▸ caseII_a2_49_54_lw)
          · have hwt299 : 298785 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
              have ht : _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨55, by decide⟩ = 298785 := by decide
              omega
            have hPG49 : Nonempty (NormalPiece F Crt (zeroSet F G) 24548841556474254 89 1331) := by
              apply RescueSpecsCore.normal_piece_of_spec F Crt caseII_a2_49_54.toSpec caseII_a2_49_54_ok
                lo hi noPoleBlock residues hsp.1 hsp.2.1 (by dsimp [caseII_a2_49_54, RescuePlans.NormalEntry.toSpec]; omega)
                (by dsimp [caseII_a2_49_54, RescuePlans.NormalEntry.toSpec]; omega)
              intro st hst
              simp only [caseII_a2_49_54, RescuePlans.NormalEntry.toSpec, List.map, List.mem_cons,
                List.not_mem_nil, or_false] at hst
              have hus : K1_14_2.UsesSeed G := (clsCommon 0 h0m (clsRep 0 h0m) (hclsRep 0 h0m)).2.2.1
              rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
              · exact RescueSrc.av_solo_0 lo hi Crt (word M) phys hsp.1.irreducible (by omega) hus (by omega) hwt299 (by omega)
              · exact RescueSrc.av_solo_1 lo hi Crt (word M) phys hsp.1.irreducible (by omega) hus (by omega) hwt299 (by omega)
              · exact RescueSrc.av_solo_2 lo hi Crt (word M) phys hsp.1.irreducible (by omega) hus (by omega) hwt299 (by omega)
              · exact RescueSrc.av_solo_3 lo hi Crt (word M) phys hsp.1.irreducible (by omega) hus (by omega) hwt299 (by omega)
              · exact RescueSrc.av_solo_4 lo hi Crt (word M) phys hsp.1.irreducible (by omega) hus (by omega) hwt299 (by omega)
              · exact RescueSrc.av_solo_8 lo hi Crt (word M) phys hsp.1.irreducible (by omega) hus (by omega) hwt299 (by omega)
            exact closeCII hPG49 (hpid31 ▸ caseII_a2_49_54_fit)
        · -- Split on low-weight threshold whenever `allowS2 = true` (`a = 2, slo ∈ {31, 36, 42, 49}`)
          set allowS2 := (r.a == 2 && (r.slo == 31 || r.slo == 36 || r.slo == 42 || r.slo == 49))
          by_cases hlow : allowS2 = true ∧
              ((r.slo = 31 ∧ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw <
                  _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨34, by decide⟩) ∨
               (r.slo = 36 ∧ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw <
                  _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨40, by decide⟩) ∨
               (r.slo = 42 ∧ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw <
                  _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨47, by decide⟩) ∨
               (r.slo = 49 ∧ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw <
                  _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨55, by decide⟩))
          · have ha2 : jetDegree G = 2 := by
              have := hlow.1; simp only [allowS2, Bool.and_eq_true, beq_iff_eq] at this; omega
            have hfitLW : let (pc, dc, wc, oC, sC) := profParams r.pid
                fastFitsAnyBook pc dc wc oC sC _root_.B2351.Lower6960.Prefix6969Early.lowFee 0 0 = true := by
              simp only [hlow.1, Bool.not_true, Bool.false_eq_true, Bool.false_or] at hlw_r
              exact hlw_r
            have hcardLW : (zeroSet F G).card ≤ _root_.B2351.Lower6960.Prefix6969Early.lowFee := by
              rcases hlow.2 with ⟨h31s, hlt⟩ | ⟨h36s, hlt⟩ | ⟨h42s, hlt⟩ | ⟨h49s, hlt⟩
              · have hshi35 : seedDegree G ≤ 35 := by
                  have h35 : r.shi ≤ 35 := by
                    have : ∀ x ∈ caseIIEntries, x.a = 2 → x.slo = 31 → x.shi ≤ 35 := by decide
                    exact this r hr_mem (by omega) h31s
                  omega
                exact LowWeight.low_count F (filter_subset _ Γ) lo hi noPoleBlock
                  (fun γ hγ => residues γ (mem_filter.mp hγ).1) phys hsp.1 hsp.2.1 ha2 ⟨34, by decide⟩
                  (by change seedDegree G ≤ 35; exact hshi35) hlt (fun γ hγ => (mem_filter.mp hγ).2)
              · have hshi41 : seedDegree G ≤ 41 := by
                  have h41 : r.shi ≤ 41 := by
                    have : ∀ x ∈ caseIIEntries, x.a = 2 → x.slo = 36 → x.shi ≤ 41 := by decide
                    exact this r hr_mem (by omega) h36s
                  omega
                exact LowWeight.low_count F (filter_subset _ Γ) lo hi noPoleBlock
                  (fun γ hγ => residues γ (mem_filter.mp hγ).1) phys hsp.1 hsp.2.1 ha2 ⟨40, by decide⟩
                  (by change seedDegree G ≤ 41; exact hshi41) hlt (fun γ hγ => (mem_filter.mp hγ).2)
              · have hshi48 : seedDegree G ≤ 48 := by omega
                exact LowWeight.low_count F (filter_subset _ Γ) lo hi noPoleBlock
                  (fun γ hγ => residues γ (mem_filter.mp hγ).1) phys hsp.1 hsp.2.1 ha2 ⟨47, by decide⟩
                  (by change seedDegree G ≤ 48; exact hshi48) hlt (fun γ hγ => (mem_filter.mp hγ).2)
              · have hshi54 : seedDegree G ≤ 56 := by
                  have h54 : r.shi ≤ 56 := by
                    have : ∀ x ∈ caseIIEntries, x.a = 2 → x.slo = 49 → x.shi ≤ 56 := by decide
                    exact this r hr_mem (by omega) h49s
                  omega
                exact LowWeight.low_count F (filter_subset _ Γ) lo hi noPoleBlock
                  (fun γ hγ => residues γ (mem_filter.mp hγ).1) phys hsp.1 hsp.2.1 ha2 ⟨55, by decide⟩
                  (by change seedDegree G ≤ 56; exact hshi54) hlt (fun γ hγ => (mem_filter.mp hγ).2)
            exact closeCII ⟨NormalPiece.ofCard F Crt hcardLW⟩ hfitLW
          · -- High weight (or `allowS2 = false`): build piece directly via `piece_of_entryOk`!
            have hS2_31 : allowS2 = true → r.a = 2 → r.slo = 31 →
                304443 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
              intro hS _ h31s
              have hge : ¬ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw <
                  _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨34, by decide⟩ := fun hlt => hlow ⟨hS, Or.inl ⟨h31s, hlt⟩⟩
              have ht : _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨34, by decide⟩ = 304443 := by decide
              omega
            have hS2_36 : allowS2 = true → r.a = 2 → r.slo = 36 →
                303093 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
              intro hS _ h36s
              have hge : ¬ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw <
                  _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨40, by decide⟩ := fun hlt => hlow ⟨hS, Or.inr (Or.inl ⟨h36s, hlt⟩)⟩
              have ht : _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨40, by decide⟩ = 303093 := by decide
              omega
            have hS2_42 : allowS2 = true → r.a = 2 → r.slo = 42 →
                301248 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
              intro hS _ h42s
              have hge : ¬ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw <
                  _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨47, by decide⟩ := fun hlt => hlow ⟨hS, Or.inr (Or.inr (Or.inl ⟨h42s, hlt⟩))⟩
              have ht : _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨47, by decide⟩ = 301248 := by decide
              omega
            have hS2_49 : allowS2 = true → r.a = 2 → r.slo = 49 →
                298785 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
              intro hS _ h49s
              have hge : ¬ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw <
                  _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨55, by decide⟩ := fun hlt => hlow ⟨hS, Or.inr (Or.inr (Or.inr ⟨h49s, hlt⟩))⟩
              have ht : _root_.B2351.Lower6960.Prefix6969Early.threshold ⟨55, by decide⟩ = 298785 := by decide
              omega
            have hav := fun (sid : StageId) hsid =>
              avoids_stageAllowedTight lo hi Crt (word M) phys hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1
                hsp.2.2.2.2.1 hsp.2.2.2.2.2.2 0 0 0 false allowS2 r.a r.slo hra.symm hrlo
                (fun k hk => by fin_cases k <;> simp at hk) (by simp) (by simp) (by simp) (by simp) (by simp)
                hS2_31 hS2_36 hS2_42 hS2_49 (sid := sid) hsid
            have hPG := piece_of_entryOk F Crt lo hi noPoleBlock residues hsp.1 hsp.2.1 hsp.2.2.1
              hentry hra.symm hrhi hav
            exact closeCII hPG hfit_r
      · -- **CASE I-1 (`m = 1, 1 ≤ smask ≤ 30`)**
        set smask := part[0]'(by omega)
        have hsm30 : smask ≤ 30 := by omega
        have ham1 : 1 ≤ 31 - smask := by omega
        have ham30 : 31 - smask ≤ 30 := by omega
        have hsp := clsSpec 0 h0m
        by_cases hS2 : smask = 28 ∧ IsHeavy (clsG 0 h0m) ∧
            ¬ ∃ Q ∈ evaluated Crt (word M) auxBank1.shape (aux1Cutoff M.overhead.toNat), ¬ clsG 0 h0m ∣ Q
        · exact dispatchH1pS2 0 h0m hS2.1 hS2.2.1 hS2.2.2
        · have hsm_mem : smask ∈ (List.range 30).map (· + 1) :=
            List.mem_map.mpr ⟨smask - 1, List.mem_range.mpr (by omega), by omega⟩
          have hI1 := List.all_eq_true.mp caseI1_all_ok smask hsm_mem
          unfold checkCaseI1One at hI1
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hI1
          obtain ⟨⟨hokL, ⟨hneH, hokH⟩⟩, ⟨hneD, hokD⟩⟩ := hI1
          let hmask : ℕ := if IsHeavy (clsG 0 h0m) then 1 else 0
          let dmask : ℕ := if IsDeep (clsG 0 h0m) then 1 else 0
          have hhm_lt : hmask < 1 <<< m := by dsimp [hmask]; rw [hm1]; split_ifs <;> decide
          have hdm_lt : dmask < 1 <<< m := by dsimp [dmask]; rw [hm1]; split_ifs <;> decide
          have hHvyCls : ∀ i (hi_m : i < m), (((hmask >>> i) &&& 1) == 1) = true ↔ IsHeavy (clsG i hi_m) := by
            intro i hi_m; have hi0 : i = 0 := by omega
            subst hi0; dsimp [hmask]; split_ifs with h <;> simp [h]
          have hDpCls : ∀ i (hi_m : i < m), (((dmask >>> i) &&& 1) == 1) = true ↔ IsDeep (clsG i hi_m) := by
            intro i hi_m; have hi0 : i = 0 := by omega
            subst hi0; dsimp [dmask]; split_ifs with h <;> simp [h]
          have hna_sm : nonaffMask part = smask := by rw [hp_eq]; simp [nonaffMask]
          have hsl_hv : slotsMaskOf part hmask = (if IsHeavy (clsG 0 h0m) then smask else 0) := by
            rw [hp_eq]; dsimp only [hmask, slotsMaskOf]; split_ifs <;> simp [List.range_one]
          have hsl_dp : slotsMaskOf part dmask = (if IsDeep (clsG 0 h0m) then smask else 0) := by
            rw [hp_eq]; dsimp only [dmask, slotsMaskOf]; split_ifs <;> simp [List.range_one]
          have hsmax_am : seedDegree (clsG 0 h0m) ≤ smaxMask (31 - (31 - smask)) (jetDegree (clsG 0 h0m)) := by
            have h31 : 31 - (31 - smask) = smask := by omega
            rw [h31]; exact clsSmax 0 h0m
          -- Uniform close from `(iv, bprofs)` covering `clsG 0 h0m`
          have closeI1 : ∀ (hvS dpS : ℕ) (hhv_eq : slotsMaskOf part hmask = hvS)
              (hdp_eq : slotsMaskOf part dmask = dpS) (iv : ChoiceRec)
              (hcov : coversChoices (prunedProfs smask hvS dpS) smask [smask] [boxSummary [iv]] = true)
              (hPiv : ∀ c : Bool, (c = true → iv.has2 = true) →
                Nonempty (NormalPiece F Crt (zeroSet F (clsG 0 h0m)) (iv.pick c).f (iv.pick c).e (iv.pick c).v)),
              Γ.card ≤ 274800650880719608 := by
            intro hvS dpS hhv_eq hdp_eq iv hcov hPiv
            have hcov' : coversChoices (prunedProfs smask hvS dpS) smask [smask] ([[iv]].map boxSummary) = true := hcov
            obtain ⟨pid, hpid, cs, hclen, hcok, hclose⟩ :=
              exists_of_coversChoices (xs := [iv]) rfl
                (fun i h1 _ => by
                  have hi0 : i = 0 := by simp at h1; omega
                  subst hi0; exact List.mem_singleton_self _)
                hcov'
            have hallow : profAllowedFor (nonaffMask part) (slotsMaskOf part hmask) (slotsMaskOf part dmask) pid = true := by
              rw [hna_sm, hhv_eq, hdp_eq]; exact prunedProfs_allowed _ _ _ hpid
            have hcl_part : profClosesConcrete (nonaffMask part) part (pickChoices [iv] cs) pid = true := by
              rw [hna_sm, hp_eq]; exact hclose
            have hpl : (pickChoices [iv] cs).length = m := by simp [pickChoices, hclen, hm1]
            obtain ⟨c0, rest, rfl⟩ : ∃ c0 rest, cs = c0 :: rest := by
              cases cs with
              | nil => simp at hclen
              | cons c0 r => exact ⟨c0, r, rfl⟩
            exact close_from_profCloses F Crt lo hi noPoleBlock noPoleProd residues rg m rfl part rfl
              hmask dmask hhm_lt hdm_lt clsG sd hcanon0 hcanonP rfl hHvyCls hDpCls
              (pickChoices [iv] (c0 :: rest)) hpl
              (fun i hi_m => by
                have hi0 : i = 0 := by omega
                subst hi0
                have hc0 : c0 = true → iv.has2 = true := fun hc => by
                  have := hcok 0 (by simp) (by simp)
                  simp [hc] at this; exact this
                simpa [pickChoices] using hPiv c0 hc0)
              pid hallow hcl_part
          by_cases hHvy : IsHeavy (clsG 0 h0m)
          · have hH1p : ((31 - smask == 3) = true) →
                ∃ Q ∈ evaluated Crt (word M) auxBank1.shape (aux1Cutoff M.overhead.toNat), ¬ clsG 0 h0m ∣ Q := by
              intro h3
              have h28 : smask = 28 := by simp at h3; omega
              by_contra hno; exact hS2 ⟨h28, hHvy, hno⟩
            by_cases hDp : IsDeep (clsG 0 h0m)
            · have hidp : isDeepOf (jetDegree (clsG 0 h0m)) (seedDegree (clsG 0 h0m)) = true :=
                (isDeepOf_eq_true_iff hsp.2.2.1 hsp.2.2.2.1).mpr hDp
              obtain ⟨iv, hiv, _, _, _, hPiv⟩ := choiceRec_of_heavy F Crt lo hi noPoleBlock residues
                (clsPhys 0 h0m) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
                hHvy (amask := 31 - smask) (wm := 0) (dm := 0) (hh1p := (31 - smask == 3))
                ham1 ham30 (by decide) (by decide) (by rw [hidp]; exact hneD) hsmax_am
                (clsAvoidsH 0 h0m) hH1p (by simp) (by simp) (by simp) (by simp)
              rw [hidp] at hiv
              exact closeI1 smask smask (by rw [hsl_hv, if_pos hHvy]) (by rw [hsl_dp, if_pos hDp])
                iv (hokD iv hiv) hPiv
            · have hidp : isDeepOf (jetDegree (clsG 0 h0m)) (seedDegree (clsG 0 h0m)) = false := by
                cases h : isDeepOf (jetDegree (clsG 0 h0m)) (seedDegree (clsG 0 h0m))
                · rfl
                · exact (hDp ((isDeepOf_eq_true_iff hsp.2.2.1 hsp.2.2.2.1).mp h)).elim
              obtain ⟨iv, hiv, _, _, _, hPiv⟩ := choiceRec_of_heavy F Crt lo hi noPoleBlock residues
                (clsPhys 0 h0m) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
                hHvy (amask := 31 - smask) (wm := 0) (dm := 0) (hh1p := (31 - smask == 3))
                ham1 ham30 (by decide) (by decide) (by rw [hidp]; exact hneH) hsmax_am
                (clsAvoidsH 0 h0m) hH1p (by simp) (by simp) (by simp) (by simp)
              rw [hidp] at hiv
              exact closeI1 smask 0 (by rw [hsl_hv, if_pos hHvy]) (by rw [hsl_dp, if_neg hDp])
                iv (hokH iv hiv) hPiv
          · have hndp : ¬ IsDeep (clsG 0 h0m) := fun hd => hHvy hd.isHeavy
            have hneL : (lightPerA (31 - smask) 0 0).isEmpty = false := by
              have ham_m : 31 - smask ∈ (List.range 30).map (· + 1) :=
                List.mem_map.mpr ⟨31 - smask - 1, List.mem_range.mpr (by omega), by omega⟩
              have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp light_base_nonempty _ ham_m) 0 (by simp)) 0 (by simp)
              simpa using h
            obtain ⟨iv, hiv, _, _, _, _, hPiv⟩ := choiceRec_of_light F Crt lo hi noPoleBlock residues
              (clsPhys 0 h0m) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
              hHvy (amask := 31 - smask) (wm := 0) (dm := 0) ham1 ham30 (by decide) (by decide)
              hneL hsmax_am (clsAvoidsH 0 h0m) (by simp) (by simp) (by simp) (by simp)
            exact closeI1 0 0 (by rw [hsl_hv, if_neg hHvy]) (by rw [hsl_dp, if_neg hndp])
              iv (hokL iv hiv) hPiv
    · -- **CASE I-2 (`2 ≤ m`): ALL 171 PARTITIONS UNIFORMLY VIA CERTIFIED `caseI2_all_ok`!**
      have hm2 : 2 ≤ m := by omega
      -- First check whether any class triggers `H1'` Subcase 2!
      by_cases hAnyS2 : ∃ i, ∃ hi_m : i < m, part[i]'(by omega) = 28 ∧ IsHeavy (clsG i hi_m) ∧
          ¬ ∃ Q ∈ evaluated Crt (word M) auxBank1.shape (aux1Cutoff M.overhead.toNat), ¬ clsG i hi_m ∣ Q
      · obtain ⟨i, hi_m, hp28, hHvy, hnoAv⟩ := hAnyS2
        exact dispatchH1pS2 i hi_m hp28 hHvy hnoAv
      · have hAllH1p : ∀ i (hi_m : i < m), part[i]'(by omega) = 28 → IsHeavy (clsG i hi_m) →
            ∃ Q ∈ evaluated Crt (word M) auxBank1.shape (aux1Cutoff M.overhead.toNat), ¬ clsG i hi_m ∣ Q := by
          intro i hi_m hp28 hHvy
          by_contra hno; exact hAnyS2 ⟨i, hi_m, hp28, hHvy, hno⟩
        have hpart_mem : part ∈ allPartitions :=
          rgs_mem_allPartitions (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4) rg.hrgs hm2
        have hsm_bds : ∀ sm ∈ part, 1 ≤ sm ∧ sm ≤ 30 := fun sm hsm =>
          decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp allPartitions_sm_bounds part hpart_mem) sm hsm)
        -- Build `hmask` and `dmask` with `(dmask &&& hmask) = dmask`
        obtain ⟨hmask, hhm_lt, hHvyCls⟩ := mkBitmask m (fun i hi => IsHeavy (clsG i hi))
        obtain ⟨dmask, hdm_lt, hDpCls⟩ := mkBitmask m (fun i hi => IsDeep (clsG i hi))
        have hsub_dh : (dmask &&& hmask) = dmask :=
          mask_and_eq_of_imp hdm_lt (fun i hi hd =>
            beq_iff_eq.mp ((hHvyCls i hi).mpr ((hDpCls i hi).mp (beq_iff_eq.mpr hd)).isHeavy))
        -- Pair-avoidance pigeonhole for `W4` and `D4`
        have hW4_ex : ∃ w4f < m, ∀ i (hi_m : i < m), i ≠ w4f →
            ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
              (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179672 M.overhead.toNat 375 - 1),
              ¬ clsG i hi_m ∣ Q := by
          have hpair : ∀ x ∈ List.range m, ∀ y ∈ List.range m, x ≠ y →
              (∃ hx : x < m, ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
                (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179672 M.overhead.toNat 375 - 1), ¬ clsG x hx ∣ Q) ∨
              (∃ hy : y < m, ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
                (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179672 M.overhead.toNat 375 - 1), ¬ clsG y hy ∣ Q) := by
            intro x hx y hy hne
            have hxm := List.mem_range.mp hx; have hym := List.mem_range.mp hy
            have sx := clsSpec x hxm; have sy := clsSpec y hym
            have hcop := isRelPrime_of_not_associated sx.1 sy.1 (clsNotAssoc x hxm y hym hne)
            have hwx : 257285 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys x hxm).raw := by
              have := Nat.mul_le_mul_right 128643 sx.2.2.1; omega
            have hwy : 257285 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys y hym).raw := by
              have := Nat.mul_le_mul_right 128643 sy.2.2.1; omega
            rcases PairBanks.avoiding_W4 lo hi Crt (word M) (clsPhys x hxm) (clsPhys y hym)
              sx.1.irreducible sy.1.irreducible hcop (by omega) (by omega)
              (usesSeed_of_sd1 sx.2.2.2.2.1) (usesSeed_of_sd1 sy.2.2.2.2.1)
              (by omega) (by omega) (by omega) with h1 | h2
            · exact Or.inl ⟨hxm, h1⟩
            · exact Or.inr ⟨hym, h2⟩
          obtain ⟨f, hf, hrest⟩ := exists_atMostOne_fail (List.range m) (by simp; omega) _ hpair
          exact ⟨f, List.mem_range.mp hf, fun i hi_m hne => (hrest i (List.mem_range.mpr hi_m) hne).2⟩
        have hD4_ex : ∃ d4f < m, ∀ i (hi_m : i < m), i ≠ d4f →
            ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
              (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179672 M.overhead.toNat 521 - 1),
              ¬ clsG i hi_m ∣ Q := by
          have hpair : ∀ x ∈ List.range m, ∀ y ∈ List.range m, x ≠ y →
              (∃ hx : x < m, ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
                (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179672 M.overhead.toNat 521 - 1), ¬ clsG x hx ∣ Q) ∨
              (∃ hy : y < m, ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
                (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179672 M.overhead.toNat 521 - 1), ¬ clsG y hy ∣ Q) := by
            intro x hx y hy hne
            have hxm := List.mem_range.mp hx; have hym := List.mem_range.mp hy
            have sx := clsSpec x hxm; have sy := clsSpec y hym
            have hcop := isRelPrime_of_not_associated sx.1 sy.1 (clsNotAssoc x hxm y hym hne)
            have hwx : 257285 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys x hxm).raw := by
              have := Nat.mul_le_mul_right 128643 sx.2.2.1; omega
            have hwy : 257285 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys y hym).raw := by
              have := Nat.mul_le_mul_right 128643 sy.2.2.1; omega
            rcases PairBanks.avoiding_D4 lo hi Crt (word M) (clsPhys x hxm) (clsPhys y hym)
              sx.1.irreducible sy.1.irreducible hcop (by omega) (by omega)
              (usesSeed_of_sd1 sx.2.2.2.2.1) (usesSeed_of_sd1 sy.2.2.2.2.1)
              (by omega) (by omega) (by omega) with h1 | h2
            · exact Or.inl ⟨hxm, h1⟩
            · exact Or.inr ⟨hym, h2⟩
          obtain ⟨f, hf, hrest⟩ := exists_atMostOne_fail (List.range m) (by simp; omega) _ hpair
          exact ⟨f, List.mem_range.mp hf, fun i hi_m hne => (hrest i (List.mem_range.mpr hi_m) hne).2⟩
        obtain ⟨w4f, hw4_lt, hW4_of⟩ := hW4_ex
        obtain ⟨d4f, hd4_lt, hD4_of⟩ := hD4_ex
        -- Obtain certified combo coverage from `caseI2_all_ok`
        have hComboOk : ComboI2CertOk part
            ((prunedProfs (nonaffMask part) (slotsMaskOf part hmask) (slotsMaskOf part dmask)).map
              (mkFastProf (nonaffMask part))) hmask dmask w4f d4f :=
          caseI2_all_ok part hpart_mem hmask dmask w4f d4f
            (by simpa [hpart_len] using hhm_lt) (by simpa [hpart_len] using hdm_lt)
            hsub_dh (by omega) (by omega)
        have hSetsNe : ∀ i (hi_m : i < m),
            ((partSetsExp part hmask dmask w4f d4f)[i]'(by simp [partSetsExp, hpart_len, hi_m])).isEmpty = false := by
          intro i hi_m
          have hi_e : i < (partSetsExp part hmask dmask w4f d4f).length := by simp [partSetsExp, hpart_len, hi_m]
          have hall := List.all_eq_true.mp hComboOk.1 _ (List.getElem_mem hi_e)
          simpa using hall
        -- Choose `x_i ∈ (partSetsExp ...)[i]` with `NormalPiece` for both choices
        have hChoice_i : ∀ i (hi_m : i < m),
            ∃ iv ∈ (partSetsExp part hmask dmask w4f d4f)[i]'(by simp [partSetsExp, hpart_len, hi_m]),
              iv.a = jetDegree (clsG i hi_m) ∧
              iv.slo ≤ seedDegree (clsG i hi_m) ∧ seedDegree (clsG i hi_m) ≤ iv.shi ∧
              (∀ c : Bool, (c = true → iv.has2 = true) →
                Nonempty (NormalPiece F Crt (zeroSet F (clsG i hi_m)) (iv.pick c).f (iv.pick c).e (iv.pick c).v)) := by
          intro i hi_m
          have hsp := clsSpec i hi_m
          obtain ⟨hsm1, hsm30⟩ := hsm_bds (part[i]'(by omega)) (List.getElem_mem (by omega))
          have hne_i := hSetsNe i hi_m
          simp only [partSetsExp, List.getElem_map, List.getElem_zip, List.getElem_range] at hne_i ⊢
          set wm0 : ℕ := if (i != w4f) = true then 1 else 0
          set dm0 : ℕ := if (i != d4f) = true then 1 else 0
          have hwm0_le : wm0 ≤ 2 := by dsimp [wm0]; split_ifs <;> decide
          have hdm0_le : dm0 ≤ 2 := by dsimp [dm0]; split_ifs <;> decide
          have hW4_i : wm0 = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
              (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179672 M.overhead.toNat 375 - 1),
              ¬ clsG i hi_m ∣ Q := fun h => by
            apply hW4_of i hi_m; dsimp [wm0] at h; split_ifs at h with hne
            exact bne_iff_ne.mp hne
          have hD4_i : dm0 = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
              (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179672 M.overhead.toNat 521 - 1),
              ¬ clsG i hi_m ∣ Q := fun h => by
            apply hD4_of i hi_m; dsimp [dm0] at h; split_ifs at h with hne
            exact bne_iff_ne.mp hne
          have hsmax_i : seedDegree (clsG i hi_m) ≤ smaxMask (31 - (31 - part[i]'(by omega))) (jetDegree (clsG i hi_m)) := by
            have h31 : 31 - (31 - part[i]'(by omega)) = part[i]'(by omega) := by omega
            rw [h31]; exact clsSmax i hi_m
          by_cases hHvy : IsHeavy (clsG i hi_m)
          · have hih : (((hmask >>> i) &&& 1) == 1) = true := (hHvyCls i hi_m).mpr hHvy
            have hidp_eq : (((dmask >>> i) &&& 1) == 1) = isDeepOf (jetDegree (clsG i hi_m)) (seedDegree (clsG i hi_m)) := by
              cases h : isDeepOf (jetDegree (clsG i hi_m)) (seedDegree (clsG i hi_m))
              · cases h2 : (((dmask >>> i) &&& 1) == 1)
                · rfl
                · have hd := (hDpCls i hi_m).mp h2
                  rw [(isDeepOf_eq_true_iff hsp.2.2.1 hsp.2.2.2.1).mpr hd] at h; cases h
              · exact (hDpCls i hi_m).mpr ((isDeepOf_eq_true_iff hsp.2.2.1 hsp.2.2.2.1).mp h)
            simp only [hih, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidp_eq] at hne_i ⊢
            have hH1p_i : ((31 - part[i]'(by omega) == 3) = true) →
                ∃ Q ∈ evaluated Crt (word M) auxBank1.shape (aux1Cutoff M.overhead.toNat), ¬ clsG i hi_m ∣ Q := by
              intro h3; exact hAllH1p i hi_m (by simp at h3; omega) hHvy
            exact choiceRec_of_heavy F Crt lo hi noPoleBlock residues (clsPhys i hi_m)
              hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2 hHvy
              (amask := 31 - part[i]'(by omega)) (wm := wm0) (dm := dm0) (hh1p := (31 - part[i]'(by omega) == 3))
              (by omega) (by omega) hwm0_le hdm0_le hne_i hsmax_i
              (clsAvoidsH i hi_m) hH1p_i hW4_i hD4_i
              (fun h => by dsimp [wm0] at h; split_ifs at h <;> omega)
              (fun h => by dsimp [dm0] at h; split_ifs at h <;> omega)
          · have hih : (((hmask >>> i) &&& 1) == 1) = false := by
              cases h : (((hmask >>> i) &&& 1) == 1)
              · rfl
              · exact (hHvy ((hHvyCls i hi_m).mp h)).elim
            simp only [hih, Bool.not_false, ↓reduceIte] at hne_i ⊢
            obtain ⟨iv, hiv, ha, hslo, hshi, _, hP⟩ :=
              choiceRec_of_light F Crt lo hi noPoleBlock residues (clsPhys i hi_m)
                hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2 hHvy
                (amask := 31 - part[i]'(by omega)) (wm := wm0) (dm := dm0)
                (by omega) (by omega) hwm0_le hdm0_le hne_i hsmax_i
                (clsAvoidsH i hi_m) hW4_i hD4_i
                (fun h => by dsimp [wm0] at h; split_ifs at h <;> omega)
                (fun h => by dsimp [dm0] at h; split_ifs at h <;> omega)
            exact ⟨iv, hiv, ha, hslo, hshi, hP⟩
        let xOf : ∀ i, i < m → ChoiceRec := fun i hi_m => Classical.choose (hChoice_i i hi_m)
        have hxSpec := fun i hi_m => Classical.choose_spec (hChoice_i i hi_m)
        let xs : List ChoiceRec := (List.range m).attach.map (fun ⟨i, hi⟩ => xOf i (List.mem_range.mp hi))
        have hxlen : xs.length = m := by simp [xs]
        have hxs_get : ∀ i (hi_m : i < m), xs[i]'(by omega) = xOf i hi_m := fun i hi_m => by simp [xs]
        -- Build `badW5` and `badD5` bitmasks + independence via `avoiding_WDeep` & `avoiding_DDeep`
        obtain ⟨badW5, hWlt, hWiff⟩ := mkBitmask m (fun i hi_m =>
          ¬ ∃ Q ∈ evaluated Crt (word M) PairBanks.bankWDeep.shape
              (_root_.Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179672 M.overhead.toNat PairBanks.resWDeep - 1),
              ¬ clsG i hi_m ∣ Q)
        obtain ⟨badD5, hDlt, hDiff⟩ := mkBitmask m (fun i hi_m =>
          ¬ ∃ Q ∈ evaluated Crt (word M) PairBanks.bankDDeep.shape
              (_root_.Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179672 M.overhead.toNat PairBanks.resDDeep - 1),
              ¬ clsG i hi_m ∣ Q)
        have hW_ind : ∀ i (hi_x : i < xs.length) j (hj_x : j < xs.length), i ≠ j →
            pairEdge5B (xs[i]'hi_x).a (xs[i]'hi_x).slo (xs[j]'hj_x).a (xs[j]'hj_x).slo = true →
            ¬ (((badW5 >>> i) &&& 1) = 1 ∧ ((badW5 >>> j) &&& 1) = 1) := by
          intro i hi_x j hj_x hne hedge ⟨hbi, hbj⟩
          have him : i < m := by omega
          have hjm : j < m := by omega
          have hnoi := (hWiff i him).mp (beq_iff_eq.mpr hbi)
          have hnoj := (hWiff j hjm).mp (beq_iff_eq.mpr hbj)
          have si := clsSpec i him; have sj := clsSpec j hjm
          have hxi := hxSpec i him; have hxj := hxSpec j hjm
          rw [hxs_get i him, hxs_get j hjm] at hedge
          have hpe : PairBanks.PairEdge5 (jetDegree (clsG i him)) (seedDegree (clsG i him))
              (jetDegree (clsG j hjm)) (seedDegree (clsG j hjm)) := by
            rw [← hxi.2.1, ← hxj.2.1]
            exact pairEdge5_mono hxi.2.2.1 hxj.2.2.1 (pairEdge5_of_pairEdge5B hedge)
          rcases PairBanks.avoiding_WDeep lo hi Crt (word M) (clsPhys i him) (clsPhys j hjm)
            si.1.irreducible sj.1.irreducible (isRelPrime_of_not_associated si.1 sj.1 (clsNotAssoc i him j hjm hne))
            (by omega) (by omega) (usesSeed_of_sd1 si.2.2.2.2.1) (usesSeed_of_sd1 sj.2.2.2.2.1)
            si.2.2.2.2.2.2 sj.2.2.2.2.2.2 (by omega) (by omega) hpe with h1 | h2
          · exact hnoi h1
          · exact hnoj h2
        have hD_ind : ∀ i (hi_x : i < xs.length) j (hj_x : j < xs.length), i ≠ j →
            pairEdge5B (xs[i]'hi_x).a (xs[i]'hi_x).slo (xs[j]'hj_x).a (xs[j]'hj_x).slo = true →
            ¬ (((badD5 >>> i) &&& 1) = 1 ∧ ((badD5 >>> j) &&& 1) = 1) := by
          intro i hi_x j hj_x hne hedge ⟨hbi, hbj⟩
          have him : i < m := by omega
          have hjm : j < m := by omega
          have hnoi := (hDiff i him).mp (beq_iff_eq.mpr hbi)
          have hnoj := (hDiff j hjm).mp (beq_iff_eq.mpr hbj)
          have si := clsSpec i him; have sj := clsSpec j hjm
          have hxi := hxSpec i him; have hxj := hxSpec j hjm
          rw [hxs_get i him, hxs_get j hjm] at hedge
          have hpe : PairBanks.PairEdge5 (jetDegree (clsG i him)) (seedDegree (clsG i him))
              (jetDegree (clsG j hjm)) (seedDegree (clsG j hjm)) := by
            rw [← hxi.2.1, ← hxj.2.1]
            exact pairEdge5_mono hxi.2.2.1 hxj.2.2.1 (pairEdge5_of_pairEdge5B hedge)
          rcases PairBanks.avoiding_DDeep lo hi Crt (word M) (clsPhys i him) (clsPhys j hjm)
            si.1.irreducible sj.1.irreducible (isRelPrime_of_not_associated si.1 sj.1 (clsNotAssoc i him j hjm hne))
            (by omega) (by omega) (usesSeed_of_sd1 si.2.2.2.2.1) (usesSeed_of_sd1 sj.2.2.2.2.1)
            si.2.2.2.2.2.2 sj.2.2.2.2.2.2 (by omega) (by omega) hpe with h1 | h2
          · exact hnoi h1
          · exact hnoj h2
        -- Extract winning profile `(pid, fW5, fD5, cs)` from certified `hComboOk`!
        obtain ⟨pid, hallow, fW5, fD5, hsubW, hsubD, cs, hclen, hcok, hclose⟩ :=
          exists_prof_of_comboI2CertOk hsm_bds hComboOk xs (by omega)
            (fun i h1 _ => by
              have hi_m : i < m := by omega
              rw [hxs_get i hi_m]; exact (hxSpec i hi_m).1)
            badW5 badD5 (by simpa [hpart_len] using hWlt) (by simpa [hpart_len] using hDlt) hW_ind hD_ind
        let ys := (xs.zip (List.range xs.length)).map (fun (x, i) =>
          let gw := ((fW5 >>> i) &&& 1) == 0
          let gd := ((fD5 >>> i) &&& 1) == 0
          if !gw && !gd then x
          else upFnForPart part hmask dmask i
            (if gw then 2 else ((List.range part.length).map (fun i => if i != w4f then 1 else 0)).getD i 0)
            (if gd then 2 else ((List.range part.length).map (fun i => if i != d4f then 1 else 0)).getD i 0) x)
        have hylen : ys.length = m := by simp [ys, hxlen]
        have hclen' : cs.length = m := by simpa [ys, hxlen] using hclen
        have hpick_len : (pickChoices ys cs).length = m := by simp [pickChoices, hylen, hclen']
        -- Build `NormalPiece` for each `(pickChoices ys cs)[i] = (ys[i]).pick (cs[i])`!
        have hPys : ∀ i (hi_m : i < m),
            Nonempty (NormalPiece F Crt (zeroSet F (clsG i hi_m))
              ((pickChoices ys cs)[i]'(by omega)).f
              ((pickChoices ys cs)[i]'(by omega)).e
              ((pickChoices ys cs)[i]'(by omega)).v) := by
          intro i hi_m
          have hi_y : i < ys.length := by omega
          have hi_c : i < cs.length := by omega
          have hi_x : i < xs.length := by omega
          have hpick_i : (pickChoices ys cs)[i]'(by omega) = (ys[i]'hi_y).pick (cs[i]'hi_c) := by
            simp [pickChoices]
          rw [hpick_i]
          have hc_i : cs[i]'hi_c = true → (ys[i]'hi_y).has2 = true := hcok i hi_c hi_y
          set gw : Bool := ((fW5 >>> i) &&& 1) == 0
          set gd : Bool := ((fD5 >>> i) &&& 1) == 0
          have hy_eq : ys[i]'hi_y =
              if !gw && !gd then xOf i hi_m
              else upFnForPart part hmask dmask i
                (if gw then 2 else if (i != w4f) = true then 1 else 0)
                (if gd then 2 else if (i != d4f) = true then 1 else 0) (xOf i hi_m) := by
            simp only [ys, List.getElem_map, List.getElem_zip, List.getElem_range, hxs_get i hi_m, gw, gd]
            have hw0d : ((List.range part.length).map (fun j => if (j != w4f) = true then 1 else 0)).getD i 0 =
                if (i != w4f) = true then 1 else 0 := by
              rw [List.getD_eq_getElem _ _ (by simp [hpart_len, hi_m])]; simp
            have hd0d : ((List.range part.length).map (fun j => if (j != d4f) = true then 1 else 0)).getD i 0 =
                if (i != d4f) = true then 1 else 0 := by
              rw [List.getD_eq_getElem _ _ (by simp [hpart_len, hi_m])]; simp
            rw [hw0d, hd0d]
          rw [hy_eq] at hc_i ⊢
          by_cases hnoUp : (!gw && !gd) = true
          · rw [if_pos hnoUp] at hc_i ⊢
            exact (hxSpec i hi_m).2.2.2.2 (cs[i]'hi_c) hc_i
          · rw [if_neg hnoUp] at hc_i ⊢
            have hgw_or_gd : gw = true ∨ gd = true := by
              cases h1 : gw <;> cases h2 : gd <;> simp_all
            set wm' : ℕ := if gw then 2 else if (i != w4f) = true then 1 else 0
            set dm' : ℕ := if gd then 2 else if (i != d4f) = true then 1 else 0
            have hwm'_le : wm' ≤ 2 := by dsimp [wm']; split_ifs <;> decide
            have hdm'_le : dm' ≤ 2 := by dsimp [dm']; split_ifs <;> decide
            have hup_nz : wm' ≠ 0 ∨ dm' ≠ 0 := by
              rcases hgw_or_gd with hg | hg
              · left; simp [wm', hg]
              · right; simp [dm', hg]
            have hgetp : part.getD i 0 = part[i]'(by omega) := List.getD_eq_getElem part 0 (by omega)
            unfold upFnForPart at hc_i ⊢
            rw [hgetp] at hc_i ⊢
            have hsp := clsSpec i hi_m
            obtain ⟨hsm1, hsm30⟩ := hsm_bds (part[i]'(by omega)) (List.getElem_mem (by omega))
            have hW4_i : wm' = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
                (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179672 M.overhead.toNat 375 - 1),
                ¬ clsG i hi_m ∣ Q := fun h => by
              apply hW4_of i hi_m; dsimp [wm'] at h; split_ifs at h with hg hne
              · omega
              · exact bne_iff_ne.mp hne
            have hD4_i : dm' = 1 → ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
                (_root_.Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179672 M.overhead.toNat 521 - 1),
                ¬ clsG i hi_m ∣ Q := fun h => by
              apply hD4_of i hi_m; dsimp [dm'] at h; split_ifs at h with hg hne
              · omega
              · exact bne_iff_ne.mp hne
            have hWD_i : wm' = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankWDeep.shape
                (_root_.Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179672 M.overhead.toNat PairBanks.resWDeep - 1),
                ¬ clsG i hi_m ∣ Q := fun h => by
              have hgw_t : gw = true := by dsimp [wm'] at h; split_ifs at h <;> first | assumption | omega
              have hbw0 : ((badW5 >>> i) &&& 1) = 0 := hsubW i hi_x (beq_iff_eq.mp hgw_t)
              by_contra hno
              have hb1 := beq_iff_eq.mp ((hWiff i hi_m).mpr hno)
              omega
            have hDD_i : dm' = 2 → ∃ Q ∈ evaluated Crt (word M) PairBanks.bankDDeep.shape
                (_root_.Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179672 M.overhead.toNat PairBanks.resDDeep - 1),
                ¬ clsG i hi_m ∣ Q := fun h => by
              have hgd_t : gd = true := by dsimp [dm'] at h; split_ifs at h <;> first | assumption | omega
              have hbd0 : ((badD5 >>> i) &&& 1) = 0 := hsubD i hi_x (beq_iff_eq.mp hgd_t)
              by_contra hno
              have hb1 := beq_iff_eq.mp ((hDiff i hi_m).mpr hno)
              omega
            have hspec := upgradeIvl_spec (31 - part[i]'(by omega)) wm' dm'
              (((hmask >>> i) &&& 1) == 1) ((31 - part[i]'(by omega) == 3) && (((hmask >>> i) &&& 1) == 1))
              (((dmask >>> i) &&& 1) == 1) (xOf i hi_m)
            rcases hspec with heq | ⟨_, hmemL, hnlw, ha, hslo, hshi⟩ | ⟨hih, _, hmemH, _, ha, hslo, hshi⟩
            · rw [heq] at hc_i ⊢
              exact (hxSpec i hi_m).2.2.2.2 (cs[i]'hi_c) hc_i
            · exact piece_of_light_mem F Crt lo hi noPoleBlock residues (clsPhys i hi_m)
                hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
                (by omega) (by omega) hwm'_le hdm'_le hmemL
                (ha.trans (hxSpec i hi_m).2.1) (hslo ▸ (hxSpec i hi_m).2.2.1) (hshi ▸ (hxSpec i hi_m).2.2.2.1)
                hnlw (clsAvoidsH i hi_m) hW4_i hD4_i hWD_i hDD_i (cs[i]'hi_c) hc_i
            · have hHvy : IsHeavy (clsG i hi_m) := (hHvyCls i hi_m).mp hih
              have hH1p_i : ((31 - part[i]'(by omega) == 3) && (((hmask >>> i) &&& 1) == 1)) = true →
                  ∃ Q ∈ evaluated Crt (word M) auxBank1.shape (aux1Cutoff M.overhead.toNat), ¬ clsG i hi_m ∣ Q := by
                intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h
                exact hAllH1p i hi_m (by omega) hHvy
              exact piece_of_heavy_upgraded F Crt lo hi noPoleBlock residues (clsPhys i hi_m)
                hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
                (by omega) (by omega) hwm'_le hdm'_le hup_nz hmemH
                (ha.trans (hxSpec i hi_m).2.1) (hslo ▸ (hxSpec i hi_m).2.2.1) (hshi ▸ (hxSpec i hi_m).2.2.2.1)
                (clsAvoidsH i hi_m) hH1p_i hW4_i hD4_i hWD_i hDD_i (cs[i]'hi_c) hc_i
        exact close_from_profCloses F Crt lo hi noPoleBlock noPoleProd residues rg m rfl part rfl
          hmask dmask hhm_lt hdm_lt clsG sd hcanon0 hcanonP rfl hHvyCls hDpCls
          (pickChoices ys cs) hpick_len hPys pid hallow hclose

end
end Koala6976.Band2351.NearModel

end
