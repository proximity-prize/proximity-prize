import ProximityPrize.SubmissionLower.Band78A1_RescueTables
import ProximityPrize.SubmissionLower.Band78A1_Wide

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.PieceBridge
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry594 (Model Family word)
open Koala6978.Band78.RescueCore (NormalPiece)
open Koala6978.Band78A1.WideData (terminalShape)
open Koala6978.Band78A1.Helper5 (helperBank helperCutoff helperReserve helperSub)
open Koala6978.Band78A1.HelperForbid (IsHeavy IsDeep)
open Koala6978.Band78A1.RescuePlans
  (StageId stageOfId envShape avoids_helper_res0 avoids_helper_resR
   earlyAt normAt numEarly numNorm earlyAt_ok normAt_ok early_card_of_entry normal_piece_of_entry)
open Koala6978.Band78A1.RescueTables
  (ChoiceRec smaxMask heavyMinOf isDeepOf soloRule stageAllowedTight entryOk choiceRecOk lwFeeFor
   lightPerA lightKeyOk light_all_ok heavyIvls heavyKeyOk heavy_all_ok)
open Koala6978.Band78A1.LowWeight (lwSeed lwThresh lwFee low_count)
open Koala6978.Mid80.NewSmall (smallCap seed_zero_card_le)
open scoped Classical

abbrev zeroSet {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ) (G : Jet) : Finset K :=
  Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)

theorem envShape_eq : envShape = terminalShape := rfl

theorem avoids_stageAllowedTight {h : ℕ} (lo : 2400 ≤ h) (hi : h ≤ 2500)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (amask : ℕ) (useWD useDD allowS2 : Bool)
    (a slo : ℕ) (ha : jetDegree G = a) (hslo : slo ≤ seedDegree G)
    (hH : ∀ k : Fin 5, ((amask >>> k.val) &&& 1) = 1 → ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q)
    (hWD : useWD = true →
      ∃ Q ∈ evaluated Crt word PairBanks.bankWDeep.shape
        (Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179594 h PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : useDD = true →
      ∃ Q ∈ evaluated Crt word PairBanks.bankDDeep.shape
        (Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179594 h PairBanks.resDDeep - 1), ¬ G ∣ Q)
    (hS2_31 : allowS2 = true → a = 2 → slo = 31 →
      288872 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hS2_36 : allowS2 = true → a = 2 → slo = 36 →
      287581 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hS2_42 : allowS2 = true → a = 2 → (slo = 42 ∨ slo = 45) →
      285817 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    {sid : StageId} (hal : stageAllowedTight amask useWD useDD a slo allowS2 sid = true) :
    ∃ Q ∈ evaluated Crt word (stageOfId sid).1.shape
      (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179594 h (stageOfId sid).2 - 1), ¬ G ∣ Q := by
  have hirr : Irreducible G := prime.irreducible
  have hsl : 0 < G.natDegree := by omega
  have hus : UsesSeed G := by
    by_contra hno
    have h0 : seedDegree G = 0 :=
      Nat.le_zero.mp ((K1_14_2_2_2_1.seedDegree_le G 0).2 fun j' i' => by
        by_contra hpos; exact hno ⟨j', i', by omega⟩)
    omega
  have hw_of (d : ℕ) (hd : d ≤ jetDegree G) : d * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right 128556 hd) 1).trans wtConst
  cases sid with
  | h0 k => exact avoids_helper_res0 (hi.trans (by decide)) Crt word k (hH k (by simpa [stageAllowedTight] using hal))
  | hR k => exact avoids_helper_resR Crt word k (hH k (by simpa [stageAllowedTight] using hal))
  | wd => exact hWD (by simpa [stageAllowedTight] using hal)
  | dd => exact hDD (by simpa [stageAllowedTight] using hal)
  | solo idx =>
    clear hH hWD hDD
    rcases idx with ⟨n, hn⟩
    dsimp only [RescueSrc.numSolo] at hn
    by_cases hlt_104 : n < 104
    ·
      by_cases hlt_52 : n < 52
      ·
        by_cases hlt_26 : n < 26
        ·
          by_cases hlt_13 : n < 13
          ·
            by_cases hlt_6 : n < 6
            ·
              by_cases hlt_3 : n < 3
              ·
                by_cases hlt_1 : n < 1
                ·
                  have hne : n = 0 := by omega
                  subst hne
                  have hal' : 5 ≤ a ∧ 53 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨0, hn⟩ = (5, 53, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_0 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_2 : n < 2
                  ·
                    have hne : n = 1 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 61 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨1, hn⟩ = (3, 61, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_1 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 2 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 37 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨2, hn⟩ = (6, 37, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_2 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_4 : n < 4
                ·
                  have hne : n = 3 := by omega
                  subst hne
                  have hal' : 2 ≤ a ∧ 61 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨3, hn⟩ = (2, 61, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_3 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_5 : n < 5
                  ·
                    have hne : n = 4 := by omega
                    subst hne
                    have hal' : 7 ≤ a ∧ 1 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨4, hn⟩ = (7, 1, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 7 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_4 lo hi Crt word phys hirr hsl hus hjd' (hw_of 7 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 5 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 54 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨5, hn⟩ = (4, 54, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_5 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_9 : n < 9
              ·
                by_cases hlt_7 : n < 7
                ·
                  have hne : n = 6 := by omega
                  subst hne
                  have hal' : 5 ≤ a ∧ 45 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨6, hn⟩ = (5, 45, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_6 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_8 : n < 8
                  ·
                    have hne : n = 7 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 27 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨7, hn⟩ = (6, 27, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_7 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 8 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 17 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨8, hn⟩ = (6, 17, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_8 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_11 : n < 11
                ·
                  by_cases hlt_10 : n < 10
                  ·
                    have hne : n = 9 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 9 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨9, hn⟩ = (6, 9, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_9 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 10 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 53 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨10, hn⟩ = (3, 53, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_10 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_12 : n < 12
                  ·
                    have hne : n = 11 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 53 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨11, hn⟩ = (2, 53, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_11 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 12 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 49 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨12, hn⟩ = (3, 49, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_12 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
          ·
            by_cases hlt_19 : n < 19
            ·
              by_cases hlt_16 : n < 16
              ·
                by_cases hlt_14 : n < 14
                ·
                  have hne : n = 13 := by omega
                  subst hne
                  have hal' : 2 ≤ a ∧ 49 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨13, hn⟩ = (2, 49, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_13 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_15 : n < 15
                  ·
                    have hne : n = 14 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 27 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨14, hn⟩ = (6, 27, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_14 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 15 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 17 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨15, hn⟩ = (6, 17, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_15 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_17 : n < 17
                ·
                  have hne : n = 16 := by omega
                  subst hne
                  have hal' : 6 ≤ a ∧ 9 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨16, hn⟩ = (6, 9, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_16 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_18 : n < 18
                  ·
                    have hne : n = 17 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 61 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨17, hn⟩ = (3, 61, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_17 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 18 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 54 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨18, hn⟩ = (4, 54, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_18 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_22 : n < 22
              ·
                by_cases hlt_20 : n < 20
                ·
                  have hne : n = 19 := by omega
                  subst hne
                  have hal' : 3 ≤ a ∧ 53 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨19, hn⟩ = (3, 53, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_19 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_21 : n < 21
                  ·
                    have hne : n = 20 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 53 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨20, hn⟩ = (5, 53, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_20 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 21 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 45 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨21, hn⟩ = (5, 45, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_21 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_24 : n < 24
                ·
                  by_cases hlt_23 : n < 23
                  ·
                    have hne : n = 22 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 35 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨22, hn⟩ = (5, 35, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_22 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 23 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 35 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨23, hn⟩ = (5, 35, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_23 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_25 : n < 25
                  ·
                    have hne : n = 24 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 43 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨24, hn⟩ = (3, 43, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_24 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 25 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 45 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨25, hn⟩ = (2, 45, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_25 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
        ·
          by_cases hlt_39 : n < 39
          ·
            by_cases hlt_32 : n < 32
            ·
              by_cases hlt_29 : n < 29
              ·
                by_cases hlt_27 : n < 27
                ·
                  have hne : n = 26 := by omega
                  subst hne
                  have hal' : 3 ≤ a ∧ 49 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨26, hn⟩ = (3, 49, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_26 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_28 : n < 28
                  ·
                    have hne : n = 27 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 49 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨27, hn⟩ = (2, 49, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_27 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 28 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 53 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨28, hn⟩ = (2, 53, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_28 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_30 : n < 30
                ·
                  have hne : n = 29 := by omega
                  subst hne
                  have hal' : 5 ≤ a ∧ 23 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨29, hn⟩ = (5, 23, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_29 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_31 : n < 31
                  ·
                    have hne : n = 30 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 19 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨30, hn⟩ = (5, 19, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_30 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 31 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 13 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨31, hn⟩ = (5, 13, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_31 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_35 : n < 35
              ·
                by_cases hlt_33 : n < 33
                ·
                  have hne : n = 32 := by omega
                  subst hne
                  have hal' : 4 ≤ a ∧ 46 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨32, hn⟩ = (4, 46, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_32 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_34 : n < 34
                  ·
                    have hne : n = 33 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 43 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨33, hn⟩ = (2, 43, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_33 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 34 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 39 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨34, hn⟩ = (3, 39, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_34 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_37 : n < 37
                ·
                  by_cases hlt_36 : n < 36
                  ·
                    have hne : n = 35 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 41 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨35, hn⟩ = (2, 41, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_35 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 36 := by omega
                    subst hne
                    have hal' : 7 ≤ a ∧ 1 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨36, hn⟩ = (7, 1, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 7 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_36 lo hi Crt word phys hirr hsl hus hjd' (hw_of 7 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_38 : n < 38
                  ·
                    have hne : n = 37 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 32 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨37, hn⟩ = (4, 32, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_37 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 38 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 37 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨38, hn⟩ = (6, 37, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_38 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
          ·
            by_cases hlt_45 : n < 45
            ·
              by_cases hlt_42 : n < 42
              ·
                by_cases hlt_40 : n < 40
                ·
                  have hne : n = 39 := by omega
                  subst hne
                  have hal' : 4 ≤ a ∧ 32 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨39, hn⟩ = (4, 32, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_39 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_41 : n < 41
                  ·
                    have hne : n = 40 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 35 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨40, hn⟩ = (5, 35, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_40 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 41 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 23 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨41, hn⟩ = (5, 23, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_41 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_43 : n < 43
                ·
                  have hne : n = 42 := by omega
                  subst hne
                  have hal' : 5 ≤ a ∧ 19 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨42, hn⟩ = (5, 19, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_42 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_44 : n < 44
                  ·
                    have hne : n = 43 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 13 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨43, hn⟩ = (5, 13, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_43 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 44 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 36 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨44, hn⟩ = (4, 36, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_44 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_48 : n < 48
              ·
                by_cases hlt_46 : n < 46
                ·
                  have hne : n = 45 := by omega
                  subst hne
                  have hal' : 2 ≤ a ∧ 61 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨45, hn⟩ = (2, 61, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_45 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_47 : n < 47
                  ·
                    have hne : n = 46 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 46 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨46, hn⟩ = (4, 46, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_46 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 47 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 53 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨47, hn⟩ = (3, 53, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_47 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_50 : n < 50
                ·
                  by_cases hlt_49 : n < 49
                  ·
                    have hne : n = 48 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 54 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨48, hn⟩ = (4, 54, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_48 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 49 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 37 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨49, hn⟩ = (3, 37, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_49 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_51 : n < 51
                  ·
                    have hne : n = 50 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 49 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨50, hn⟩ = (2, 49, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_50 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 51 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 39 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨51, hn⟩ = (2, 39, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_51 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
      ·
        by_cases hlt_78 : n < 78
        ·
          by_cases hlt_65 : n < 65
          ·
            by_cases hlt_58 : n < 58
            ·
              by_cases hlt_55 : n < 55
              ·
                by_cases hlt_53 : n < 53
                ·
                  have hne : n = 52 := by omega
                  subst hne
                  have hal' : 3 ≤ a ∧ 43 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨52, hn⟩ = (3, 43, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_52 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_54 : n < 54
                  ·
                    have hne : n = 53 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 43 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨53, hn⟩ = (2, 43, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_53 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 54 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 45 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨54, hn⟩ = (2, 45, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_54 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_56 : n < 56
                ·
                  have hne : n = 55 := by omega
                  subst hne
                  have hal' : 3 ≤ a ∧ 39 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨55, hn⟩ = (3, 39, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_55 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_57 : n < 57
                  ·
                    have hne : n = 56 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 36 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨56, hn⟩ = (4, 36, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_56 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 57 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 37 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨57, hn⟩ = (3, 37, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_57 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_61 : n < 61
              ·
                by_cases hlt_59 : n < 59
                ·
                  have hne : n = 58 := by omega
                  subst hne
                  have hal' : 4 ≤ a ∧ 28 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨58, hn⟩ = (4, 28, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_58 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_60 : n < 60
                  ·
                    have hne : n = 59 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 35 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨59, hn⟩ = (3, 35, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_59 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 60 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 37 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨60, hn⟩ = (2, 37, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_60 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_63 : n < 63
                ·
                  by_cases hlt_62 : n < 62
                  ·
                    have hne : n = 61 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 45 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨61, hn⟩ = (5, 45, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_61 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 62 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 13 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨62, hn⟩ = (5, 13, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_62 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_64 : n < 64
                  ·
                    have hne : n = 63 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 13 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨63, hn⟩ = (5, 13, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_63 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 64 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 53 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨64, hn⟩ = (2, 53, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_64 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
          ·
            by_cases hlt_71 : n < 71
            ·
              by_cases hlt_68 : n < 68
              ·
                by_cases hlt_66 : n < 66
                ·
                  have hne : n = 65 := by omega
                  subst hne
                  have hal' : 2 ≤ a ∧ 49 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨65, hn⟩ = (2, 49, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_65 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_67 : n < 67
                  ·
                    have hne : n = 66 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 49 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨66, hn⟩ = (3, 49, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_66 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 67 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 24 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨67, hn⟩ = (4, 24, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_67 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_69 : n < 69
                ·
                  have hne : n = 68 := by omega
                  subst hne
                  have hal' : 4 ≤ a ∧ 28 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨68, hn⟩ = (4, 28, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_68 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_70 : n < 70
                  ·
                    have hne : n = 69 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 22 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨69, hn⟩ = (4, 22, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_69 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 70 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 26 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨70, hn⟩ = (4, 26, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_70 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_74 : n < 74
              ·
                by_cases hlt_72 : n < 72
                ·
                  have hne : n = 71 := by omega
                  subst hne
                  have hal' : 4 ≤ a ∧ 18 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨71, hn⟩ = (4, 18, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_71 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_73 : n < 73
                  ·
                    have hne : n = 72 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 24 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨72, hn⟩ = (4, 24, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_72 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 73 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 22 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨73, hn⟩ = (4, 22, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_73 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_76 : n < 76
                ·
                  by_cases hlt_75 : n < 75
                  ·
                    have hne : n = 74 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 18 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨74, hn⟩ = (4, 18, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_74 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 75 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 36 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨75, hn⟩ = (4, 36, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_75 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_77 : n < 77
                  ·
                    have hne : n = 76 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 26 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨76, hn⟩ = (4, 26, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_76 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 77 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 32 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨77, hn⟩ = (4, 32, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_77 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
        ·
          by_cases hlt_91 : n < 91
          ·
            by_cases hlt_84 : n < 84
            ·
              by_cases hlt_81 : n < 81
              ·
                by_cases hlt_79 : n < 79
                ·
                  have hne : n = 78 := by omega
                  subst hne
                  have hal' : 3 ≤ a ∧ 39 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨78, hn⟩ = (3, 39, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_78 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_80 : n < 80
                  ·
                    have hne : n = 79 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 41 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨79, hn⟩ = (2, 41, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_79 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 80 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 33 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨80, hn⟩ = (3, 33, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_80 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_82 : n < 82
                ·
                  have hne : n = 81 := by omega
                  subst hne
                  have hal' : 2 ≤ a ∧ 35 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨81, hn⟩ = (2, 35, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_81 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_83 : n < 83
                  ·
                    have hne : n = 82 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 39 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨82, hn⟩ = (2, 39, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_82 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 83 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 37 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨83, hn⟩ = (2, 37, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_83 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_87 : n < 87
              ·
                by_cases hlt_85 : n < 85
                ·
                  have hne : n = 84 := by omega
                  subst hne
                  have hal' : 3 ≤ a ∧ 35 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨84, hn⟩ = (3, 35, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_84 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_86 : n < 86
                  ·
                    have hne : n = 85 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 33 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨85, hn⟩ = (3, 33, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_85 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 86 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 35 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨86, hn⟩ = (2, 35, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_86 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_89 : n < 89
                ·
                  by_cases hlt_88 : n < 88
                  ·
                    have hne : n = 87 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 31 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨87, hn⟩ = (3, 31, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_87 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 88 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 33 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨88, hn⟩ = (2, 33, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_88 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_90 : n < 90
                  ·
                    have hne : n = 89 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 61 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨89, hn⟩ = (3, 61, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_89 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 90 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 61 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨90, hn⟩ = (2, 61, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_90 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
          ·
            by_cases hlt_97 : n < 97
            ·
              by_cases hlt_94 : n < 94
              ·
                by_cases hlt_92 : n < 92
                ·
                  have hne : n = 91 := by omega
                  subst hne
                  have hal' : 4 ≤ a ∧ 32 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨91, hn⟩ = (4, 32, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_91 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_93 : n < 93
                  ·
                    have hne : n = 92 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 13 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨92, hn⟩ = (5, 13, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_92 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 93 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 37 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨93, hn⟩ = (3, 37, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_93 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_95 : n < 95
                ·
                  have hne : n = 94 := by omega
                  subst hne
                  have hal' : 4 ≤ a ∧ 26 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨94, hn⟩ = (4, 26, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_94 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_96 : n < 96
                  ·
                    have hne : n = 95 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 28 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨95, hn⟩ = (4, 28, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_95 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 96 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 35 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨96, hn⟩ = (2, 35, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_96 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_100 : n < 100
              ·
                by_cases hlt_98 : n < 98
                ·
                  have hne : n = 97 := by omega
                  subst hne
                  have hal' : 5 ≤ a ∧ 53 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨97, hn⟩ = (5, 53, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_97 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_99 : n < 99
                  ·
                    have hne : n = 98 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 66 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨98, hn⟩ = (4, 66, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_98 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 99 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 45 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨99, hn⟩ = (5, 45, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_99 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_102 : n < 102
                ·
                  by_cases hlt_101 : n < 101
                  ·
                    have hne : n = 100 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 61 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨100, hn⟩ = (3, 61, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_100 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 101 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 37 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨101, hn⟩ = (6, 37, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_101 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_103 : n < 103
                  ·
                    have hne : n = 102 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 61 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨102, hn⟩ = (2, 61, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_102 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 103 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 27 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨103, hn⟩ = (6, 27, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_103 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
    ·
      by_cases hlt_156 : n < 156
      ·
        by_cases hlt_130 : n < 130
        ·
          by_cases hlt_117 : n < 117
          ·
            by_cases hlt_110 : n < 110
            ·
              by_cases hlt_107 : n < 107
              ·
                by_cases hlt_105 : n < 105
                ·
                  have hne : n = 104 := by omega
                  subst hne
                  have hal' : 6 ≤ a ∧ 17 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨104, hn⟩ = (6, 17, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_104 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_106 : n < 106
                  ·
                    have hne : n = 105 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 53 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨105, hn⟩ = (3, 53, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_105 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 106 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 32 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨106, hn⟩ = (4, 32, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_106 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_108 : n < 108
                ·
                  have hne : n = 107 := by omega
                  subst hne
                  have hal' : 5 ≤ a ∧ 53 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨107, hn⟩ = (5, 53, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_107 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_109 : n < 109
                  ·
                    have hne : n = 108 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 46 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨108, hn⟩ = (4, 46, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_108 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 109 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 61 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨109, hn⟩ = (3, 61, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_109 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_113 : n < 113
              ·
                by_cases hlt_111 : n < 111
                ·
                  have hne : n = 110 := by omega
                  subst hne
                  have hal' : 6 ≤ a ∧ 39 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨110, hn⟩ = (6, 39, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_110 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_112 : n < 112
                  ·
                    have hne : n = 111 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 45 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨111, hn⟩ = (6, 45, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_111 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 112 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 37 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨112, hn⟩ = (6, 37, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_112 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_115 : n < 115
                ·
                  by_cases hlt_114 : n < 114
                  ·
                    have hne : n = 113 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 61 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨113, hn⟩ = (2, 61, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_113 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 114 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 35 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨114, hn⟩ = (6, 35, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_114 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_116 : n < 116
                  ·
                    have hne : n = 115 := by omega
                    subst hne
                    have hal' : 7 ≤ a ∧ 1 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨115, hn⟩ = (7, 1, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 7 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_115 lo hi Crt word phys hirr hsl hus hjd' (hw_of 7 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 116 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 54 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨116, hn⟩ = (4, 54, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_116 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
          ·
            by_cases hlt_123 : n < 123
            ·
              by_cases hlt_120 : n < 120
              ·
                by_cases hlt_118 : n < 118
                ·
                  have hne : n = 117 := by omega
                  subst hne
                  have hal' : 5 ≤ a ∧ 45 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨117, hn⟩ = (5, 45, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_117 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_119 : n < 119
                  ·
                    have hne : n = 118 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 53 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨118, hn⟩ = (2, 53, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_118 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 119 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 27 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨119, hn⟩ = (6, 27, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_119 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_121 : n < 121
                ·
                  have hne : n = 120 := by omega
                  subst hne
                  have hal' : 6 ≤ a ∧ 9 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨120, hn⟩ = (6, 9, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_120 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_122 : n < 122
                  ·
                    have hne : n = 121 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 53 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨121, hn⟩ = (3, 53, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_121 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 122 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 49 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨122, hn⟩ = (3, 49, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_122 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_126 : n < 126
              ·
                by_cases hlt_124 : n < 124
                ·
                  have hne : n = 123 := by omega
                  subst hne
                  have hal' : 5 ≤ a ∧ 35 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨123, hn⟩ = (5, 35, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_123 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_125 : n < 125
                  ·
                    have hne : n = 124 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 23 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨124, hn⟩ = (5, 23, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_124 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 125 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 49 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨125, hn⟩ = (2, 49, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_125 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_128 : n < 128
                ·
                  by_cases hlt_127 : n < 127
                  ·
                    have hne : n = 126 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 36 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨126, hn⟩ = (4, 36, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_126 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 127 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 37 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨127, hn⟩ = (3, 37, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_127 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_129 : n < 129
                  ·
                    have hne : n = 128 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 66 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨128, hn⟩ = (4, 66, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_128 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 129 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 45 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨129, hn⟩ = (6, 45, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_129 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
        ·
          by_cases hlt_143 : n < 143
          ·
            by_cases hlt_136 : n < 136
            ·
              by_cases hlt_133 : n < 133
              ·
                by_cases hlt_131 : n < 131
                ·
                  have hne : n = 130 := by omega
                  subst hne
                  have hal' : 3 ≤ a ∧ 61 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨130, hn⟩ = (3, 61, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_130 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_132 : n < 132
                  ·
                    have hne : n = 131 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 53 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨131, hn⟩ = (5, 53, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_131 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 132 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 45 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨132, hn⟩ = (5, 45, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_132 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_134 : n < 134
                ·
                  have hne : n = 133 := by omega
                  subst hne
                  have hal' : 6 ≤ a ∧ 39 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨133, hn⟩ = (6, 39, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_133 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_135 : n < 135
                  ·
                    have hne : n = 134 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 37 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨134, hn⟩ = (6, 37, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_134 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 135 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 61 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨135, hn⟩ = (2, 61, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_135 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_139 : n < 139
              ·
                by_cases hlt_137 : n < 137
                ·
                  have hne : n = 136 := by omega
                  subst hne
                  have hal' : 3 ≤ a ∧ 53 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨136, hn⟩ = (3, 53, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_136 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_138 : n < 138
                  ·
                    have hne : n = 137 := by omega
                    subst hne
                    have hal' : 7 ≤ a ∧ 9 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨137, hn⟩ = (7, 9, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 7 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_137 lo hi Crt word phys hirr hsl hus hjd' (hw_of 7 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 138 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 27 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨138, hn⟩ = (6, 27, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_138 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_141 : n < 141
                ·
                  by_cases hlt_140 : n < 140
                  ·
                    have hne : n = 139 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 17 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨139, hn⟩ = (6, 17, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_139 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 140 := by omega
                    subst hne
                    have hal' : 7 ≤ a ∧ 1 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨140, hn⟩ = (7, 1, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 7 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_140 lo hi Crt word phys hirr hsl hus hjd' (hw_of 7 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_142 : n < 142
                  ·
                    have hne : n = 141 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 9 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨141, hn⟩ = (6, 9, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_141 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 142 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 53 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨142, hn⟩ = (2, 53, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_142 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
          ·
            by_cases hlt_149 : n < 149
            ·
              by_cases hlt_146 : n < 146
              ·
                by_cases hlt_144 : n < 144
                ·
                  have hne : n = 143 := by omega
                  subst hne
                  have hal' : 5 ≤ a ∧ 39 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨143, hn⟩ = (5, 39, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_143 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_145 : n < 145
                  ·
                    have hne : n = 144 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 49 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨144, hn⟩ = (3, 49, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_144 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 145 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 35 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨145, hn⟩ = (5, 35, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_145 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_147 : n < 147
                ·
                  have hne : n = 146 := by omega
                  subst hne
                  have hal' : 2 ≤ a ∧ 49 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨146, hn⟩ = (2, 49, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_146 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_148 : n < 148
                  ·
                    have hne : n = 147 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 19 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨147, hn⟩ = (5, 19, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_147 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 148 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 13 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨148, hn⟩ = (5, 13, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_148 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_152 : n < 152
              ·
                by_cases hlt_150 : n < 150
                ·
                  have hne : n = 149 := by omega
                  subst hne
                  have hal' : 3 ≤ a ∧ 43 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨149, hn⟩ = (3, 43, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_149 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_151 : n < 151
                  ·
                    have hne : n = 150 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 45 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨150, hn⟩ = (2, 45, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_150 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 151 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 36 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨151, hn⟩ = (4, 36, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_151 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_154 : n < 154
                ·
                  by_cases hlt_153 : n < 153
                  ·
                    have hne : n = 152 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 43 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨152, hn⟩ = (2, 43, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_152 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 153 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 39 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨153, hn⟩ = (3, 39, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_153 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_155 : n < 155
                  ·
                    have hne : n = 154 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 37 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨154, hn⟩ = (6, 37, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_154 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 155 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 61 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨155, hn⟩ = (2, 61, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_155 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
      ·
        by_cases hlt_182 : n < 182
        ·
          by_cases hlt_169 : n < 169
          ·
            by_cases hlt_162 : n < 162
            ·
              by_cases hlt_159 : n < 159
              ·
                by_cases hlt_157 : n < 157
                ·
                  have hne : n = 156 := by omega
                  subst hne
                  have hal' : 3 ≤ a ∧ 53 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨156, hn⟩ = (3, 53, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_156 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_158 : n < 158
                  ·
                    have hne : n = 157 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 54 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨157, hn⟩ = (4, 54, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_157 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 158 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 46 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨158, hn⟩ = (4, 46, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_158 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_160 : n < 160
                ·
                  have hne : n = 159 := by omega
                  subst hne
                  have hal' : 4 ≤ a ∧ 36 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨159, hn⟩ = (4, 36, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_159 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_161 : n < 161
                  ·
                    have hne : n = 160 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 66 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨160, hn⟩ = (4, 66, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_160 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 161 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 61 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨161, hn⟩ = (3, 61, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_161 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_165 : n < 165
              ·
                by_cases hlt_163 : n < 163
                ·
                  have hne : n = 162 := by omega
                  subst hne
                  have hal' : 7 ≤ a ∧ 9 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨162, hn⟩ = (7, 9, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 7 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_162 lo hi Crt word phys hirr hsl hus hjd' (hw_of 7 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_164 : n < 164
                  ·
                    have hne : n = 163 := by omega
                    subst hne
                    have hal' : 7 ≤ a ∧ 1 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨163, hn⟩ = (7, 1, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 7 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_163 lo hi Crt word phys hirr hsl hus hjd' (hw_of 7 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 164 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 37 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨164, hn⟩ = (6, 37, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_164 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_167 : n < 167
                ·
                  by_cases hlt_166 : n < 166
                  ·
                    have hne : n = 165 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 45 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨165, hn⟩ = (5, 45, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_165 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 166 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 35 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨166, hn⟩ = (6, 35, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_166 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_168 : n < 168
                  ·
                    have hne : n = 167 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 27 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨167, hn⟩ = (6, 27, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_167 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 168 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 39 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨168, hn⟩ = (5, 39, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_168 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
          ·
            by_cases hlt_175 : n < 175
            ·
              by_cases hlt_172 : n < 172
              ·
                by_cases hlt_170 : n < 170
                ·
                  have hne : n = 169 := by omega
                  subst hne
                  have hal' : 2 ≤ a ∧ 53 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨169, hn⟩ = (2, 53, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_169 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_171 : n < 171
                  ·
                    have hne : n = 170 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 21 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨170, hn⟩ = (6, 21, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_170 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 171 := by omega
                    subst hne
                    have hal' : 6 ≤ a ∧ 17 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨171, hn⟩ = (6, 17, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_171 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_173 : n < 173
                ·
                  have hne : n = 172 := by omega
                  subst hne
                  have hal' : 6 ≤ a ∧ 9 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨172, hn⟩ = (6, 9, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 6 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_172 lo hi Crt word phys hirr hsl hus hjd' (hw_of 6 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_174 : n < 174
                  ·
                    have hne : n = 173 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 49 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨173, hn⟩ = (3, 49, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_173 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 174 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 35 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨174, hn⟩ = (5, 35, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_174 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_178 : n < 178
              ·
                by_cases hlt_176 : n < 176
                ·
                  have hne : n = 175 := by omega
                  subst hne
                  have hal' : 2 ≤ a ∧ 49 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨175, hn⟩ = (2, 49, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_175 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_177 : n < 177
                  ·
                    have hne : n = 176 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 23 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨176, hn⟩ = (5, 23, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_176 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 177 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 43 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨177, hn⟩ = (3, 43, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_177 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_180 : n < 180
                ·
                  by_cases hlt_179 : n < 179
                  ·
                    have hne : n = 178 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 45 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨178, hn⟩ = (2, 45, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_178 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 179 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 19 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨179, hn⟩ = (5, 19, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_179 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_181 : n < 181
                  ·
                    have hne : n = 180 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 13 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨180, hn⟩ = (5, 13, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_180 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 181 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 43 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨181, hn⟩ = (2, 43, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_181 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
        ·
          by_cases hlt_195 : n < 195
          ·
            by_cases hlt_188 : n < 188
            ·
              by_cases hlt_185 : n < 185
              ·
                by_cases hlt_183 : n < 183
                ·
                  have hne : n = 182 := by omega
                  subst hne
                  have hal' : 2 ≤ a ∧ 41 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨182, hn⟩ = (2, 41, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_182 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_184 : n < 184
                  ·
                    have hne : n = 183 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 37 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨183, hn⟩ = (3, 37, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_183 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 184 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 39 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨184, hn⟩ = (2, 39, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_184 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_186 : n < 186
                ·
                  have hne : n = 185 := by omega
                  subst hne
                  have hal' : 3 ≤ a ∧ 35 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨185, hn⟩ = (3, 35, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_185 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_187 : n < 187
                  ·
                    have hne : n = 186 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 26 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨186, hn⟩ = (4, 26, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_186 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 187 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 24 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨187, hn⟩ = (4, 24, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_187 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_191 : n < 191
              ·
                by_cases hlt_189 : n < 189
                ·
                  have hne : n = 188 := by omega
                  subst hne
                  have hal' : 4 ≤ a ∧ 22 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨188, hn⟩ = (4, 22, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_188 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_190 : n < 190
                  ·
                    have hne : n = 189 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 18 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨189, hn⟩ = (4, 18, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_189 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 190 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 28 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨190, hn⟩ = (4, 28, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_190 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_193 : n < 193
                ·
                  by_cases hlt_192 : n < 192
                  ·
                    have hne : n = 191 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 37 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨191, hn⟩ = (2, 37, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_191 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 192 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 33 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨192, hn⟩ = (3, 33, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_192 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_194 : n < 194
                  ·
                    have hne : n = 193 := by omega
                    subst hne
                    have hal' : 7 ≤ a ∧ 9 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨193, hn⟩ = (7, 9, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 7 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_193 lo hi Crt word phys hirr hsl hus hjd' (hw_of 7 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 194 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 54 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨194, hn⟩ = (4, 54, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_194 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
          ·
            by_cases hlt_201 : n < 201
            ·
              by_cases hlt_198 : n < 198
              ·
                by_cases hlt_196 : n < 196
                ·
                  have hne : n = 195 := by omega
                  subst hne
                  have hal' : 2 ≤ a ∧ 49 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨195, hn⟩ = (2, 49, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_195 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_197 : n < 197
                  ·
                    have hne : n = 196 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 45 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨196, hn⟩ = (2, 45, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_196 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 197 := by omega
                    subst hne
                    have hal' : 5 ≤ a ∧ 19 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨197, hn⟩ = (5, 19, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 5 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_197 lo hi Crt word phys hirr hsl hus hjd' (hw_of 5 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_199 : n < 199
                ·
                  have hne : n = 198 := by omega
                  subst hne
                  have hal' : 2 ≤ a ∧ 43 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨198, hn⟩ = (2, 43, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_198 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_200 : n < 200
                  ·
                    have hne : n = 199 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 36 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨199, hn⟩ = (4, 36, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_199 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 200 := by omega
                    subst hne
                    have hal' : 4 ≤ a ∧ 40 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨200, hn⟩ = (4, 40, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 4 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_200 lo hi Crt word phys hirr hsl hus hjd' (hw_of 4 hjd') (Nat.le_trans hal'.2 hslo)
            ·
              by_cases hlt_204 : n < 204
              ·
                by_cases hlt_202 : n < 202
                ·
                  have hne : n = 201 := by omega
                  subst hne
                  have hal' : 3 ≤ a ∧ 39 ≤ slo := by
                    dsimp only [stageAllowedTight] at hal
                    rw [show soloRule ⟨201, hn⟩ = (3, 39, 0) from rfl] at hal
                    simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                  have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                  exact RescueSrc.av_solo_201 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_203 : n < 203
                  ·
                    have hne : n = 202 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 41 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨202, hn⟩ = (2, 41, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_202 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 203 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 39 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨203, hn⟩ = (2, 39, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_203 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
              ·
                by_cases hlt_206 : n < 206
                ·
                  by_cases hlt_205 : n < 205
                  ·
                    have hne : n = 204 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 33 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨204, hn⟩ = (3, 33, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_204 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 205 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 35 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨205, hn⟩ = (2, 35, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_205 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)
                ·
                  by_cases hlt_207 : n < 207
                  ·
                    have hne : n = 206 := by omega
                    subst hne
                    have hal' : 3 ≤ a ∧ 31 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨206, hn⟩ = (3, 31, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 3 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_206 lo hi Crt word phys hirr hsl hus hjd' (hw_of 3 hjd') (Nat.le_trans hal'.2 hslo)
                  ·
                    have hne : n = 207 := by omega
                    subst hne
                    have hal' : 2 ≤ a ∧ 33 ≤ slo := by
                      dsimp only [stageAllowedTight] at hal
                      rw [show soloRule ⟨207, hn⟩ = (2, 33, 0) from rfl] at hal
                      simpa only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] using hal
                    have hjd' : 2 ≤ jetDegree G := ha ▸ hal'.1
                    exact RescueSrc.av_solo_207 lo hi Crt word phys hirr hsl hus hjd' (hw_of 2 hjd') (Nat.le_trans hal'.2 hslo)

theorem piece_of_entryOk {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2400 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2500)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    {amask : ℕ} {useWD useDD allowS2 : Bool} {a slo shi k idx f e v : ℕ}
    (hok : entryOk amask useWD useDD allowS2 a slo shi k idx f e v = true)
    (ha : jetDegree G = a) (hslo : slo ≤ seedDegree G) (hshi : seedDegree G ≤ shi)
    (hH : ∀ j : Fin 5, ((amask >>> j.val) &&& 1) = 1 → ∃ Q ∈ helperSub Crt (word M) j, ¬ G ∣ Q)
    (hWD : useWD = true →
      ∃ Q ∈ evaluated Crt (word M) PairBanks.bankWDeep.shape
        (Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179594 M.overhead.toNat PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : useDD = true →
      ∃ Q ∈ evaluated Crt (word M) PairBanks.bankDDeep.shape
        (Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179594 M.overhead.toNat PairBanks.resDDeep - 1), ¬ G ∣ Q)
    (hS2_31 : allowS2 = true → a = 2 → slo = 31 →
      288872 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hS2_36 : allowS2 = true → a = 2 → slo = 36 →
      287581 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hS2_42 : allowS2 = true → a = 2 → (slo = 42 ∨ slo = 45) →
      285817 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw) :
    Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) f e v) := by
  unfold entryOk at hok
  by_cases hk0 : (k == 0) = true
  · rw [if_pos hk0] at hok
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, List.all_eq_true] at hok
    obtain ⟨hidx, ⟨⟨⟨⟨⟨hea, hes⟩, hcap⟩, he0⟩, hv0⟩, hall⟩⟩ := hok
    have hcard := early_card_of_entry F Crt (by omega) hi noPole residues prime slope (earlyAt idx)
      (earlyAt_ok (by omega)) jd2 (by omega) (by omega) (fun sid hsid =>
        avoids_stageAllowedTight (by omega) hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
          amask useWD useDD allowS2 a slo ha hslo hH hWD hDD hS2_31 hS2_36 hS2_42 (hall sid hsid))
    exact ⟨(NormalPiece.ofCard F Crt terminalShape (hcard.trans hcap)).mono Subset.rfl le_rfl (by omega) (by omega)⟩
  · rw [if_neg hk0] at hok
    by_cases hk1 : (k == 1) = true
    · rw [if_pos hk1] at hok
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, List.all_eq_true] at hok
      obtain ⟨hidx, ⟨⟨⟨⟨⟨hea, hes⟩, hf⟩, he⟩, hv⟩, hall⟩⟩ := hok
      obtain ⟨P⟩ := normal_piece_of_entry F Crt (by omega) hi noPole residues prime slope (normAt idx)
        (normAt_ok (by omega)) jd2 (by omega) (by omega) (fun sid hsid =>
          avoids_stageAllowedTight (by omega) hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
            amask useWD useDD allowS2 a slo ha hslo hH hWD hDD hS2_31 hS2_36 hS2_42 (hall sid hsid))
      rw [envShape_eq] at P
      exact ⟨P.mono Subset.rfl hf he hv⟩
    · rw [if_neg hk1] at hok
      by_cases hk2 : (k == 2) = true
      · rw [if_pos hk2] at hok
        simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hok
        obtain ⟨⟨⟨⟨⟨⟨⟨ha2, ha7⟩, hi1⟩, hi55⟩, hsi⟩, hcap⟩, he0⟩, hv0⟩ := hok
        have hcard := seed_zero_card_le F (filter_subset _ _) Crt (by omega) hi noPole residues
          ha2 ha7 hi1 hi55 prime slope ha (hshi.trans hsi) (fun γ hγ => (mem_filter.mp hγ).2)
        exact ⟨(NormalPiece.ofCard F Crt terminalShape (hcard.trans hcap)).mono Subset.rfl le_rfl (by omega) (by omega)⟩
      · rw [if_neg hk2] at hok; cases hok

theorem piece_of_lowWeight {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2400 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2500)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1) (ha2 : jetDegree G = 2)
    (i : Fin 4) (hcap : seedDegree G ≤ lwSeed i)
    (hlow : RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw < lwThresh i) :
    Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) (lwFee i) 0 0) := by
  have hcard := low_count F (filter_subset _ _) (by omega) hi noPole
    (fun γ hγ => residues γ (filter_subset _ _ hγ)) phys prime slope ha2 i hcap hlow
    (fun γ hγ => (mem_filter.mp hγ).2)
  exact ⟨NormalPiece.ofCard F Crt terminalShape hcard⟩

theorem isDeepOf_eq_true_iff {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) :
    isDeepOf a s = true ↔ IsDeep a s := by
  unfold isDeepOf IsDeep
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
  constructor <;> intro h <;> omega

theorem heavyMinOf_le_iff {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) :
    heavyMinOf a ≤ s ↔ IsHeavy a s := by
  interval_cases a <;> simp only [heavyMinOf, IsHeavy] <;> constructor <;> intro h <;> omega

theorem piece_of_choiceRec_direct {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2400 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2500)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    {amask : ℕ} {useWD useDD allowS2 : Bool} {iv : ChoiceRec}
    (hok : choiceRecOk amask useWD useDD allowS2 iv = true)
    (hnlw : iv.isLW = false)
    (ha : jetDegree G = iv.a) (hslo : iv.slo ≤ seedDegree G) (hshi : seedDegree G ≤ iv.shi)
    (hH : ∀ j : Fin 5, ((amask >>> j.val) &&& 1) = 1 → ∃ Q ∈ helperSub Crt (word M) j, ¬ G ∣ Q)
    (hWD : useWD = true →
      ∃ Q ∈ evaluated Crt (word M) PairBanks.bankWDeep.shape
        (Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179594 M.overhead.toNat PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : useDD = true →
      ∃ Q ∈ evaluated Crt (word M) PairBanks.bankDDeep.shape
        (Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179594 M.overhead.toNat PairBanks.resDDeep - 1), ¬ G ∣ Q)
    (hS2_31 : allowS2 = true → iv.a = 2 → iv.slo = 31 →
      288872 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hS2_36 : allowS2 = true → iv.a = 2 → iv.slo = 36 →
      287581 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hS2_42 : allowS2 = true → iv.a = 2 → (iv.slo = 42 ∨ iv.slo = 45) →
      285817 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw) :
    Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv.f1 iv.e1 iv.v1) ∧
    (iv.has2 = true → Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv.f2 iv.e2 iv.v2)) := by
  unfold choiceRecOk at hok
  rw [hnlw] at hok
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
  refine ⟨piece_of_entryOk F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst hok.1 ha hslo hshi hH hWD hDD hS2_31 hS2_36 hS2_42, fun hh2 => ?_⟩
  have hok2 : entryOk amask useWD useDD allowS2 iv.a iv.slo iv.shi iv.k2 iv.id2 iv.f2 iv.e2 iv.v2 = true := by
    rcases hok.2 with h | h
    · rw [hh2] at h; cases h
    · exact h
  exact piece_of_entryOk F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst hok2 ha hslo hshi hH hWD hDD hS2_31 hS2_36 hS2_42

private theorem piece_of_ivls_aux {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2400 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2500)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    {amask : ℕ} {useWD useDD : Bool} {ivls : List ChoiceRec}
    (hall : ∀ iv ∈ ivls, choiceRecOk amask useWD useDD (ivls.any (fun lw => lw.isLW && lw.a == iv.a && lw.slo == iv.slo && lw.shi == iv.shi)) iv = true)
    {iv : ChoiceRec} (hmem : iv ∈ ivls) (hnlw : iv.isLW = false)
    (ha : jetDegree G = iv.a) (hslo : iv.slo ≤ seedDegree G) (hshi : seedDegree G ≤ iv.shi)
    (hH : ∀ j : Fin 5, ((amask >>> j.val) &&& 1) = 1 → ∃ Q ∈ helperSub Crt (word M) j, ¬ G ∣ Q)
    (hWD : useWD = true →
      ∃ Q ∈ evaluated Crt (word M) PairBanks.bankWDeep.shape
        (Lower6960.HelperSource.cutoffCount PairBanks.bankWDeep.shape 179594 M.overhead.toNat PairBanks.resWDeep - 1), ¬ G ∣ Q)
    (hDD : useDD = true →
      ∃ Q ∈ evaluated Crt (word M) PairBanks.bankDDeep.shape
        (Lower6960.HelperSource.cutoffCount PairBanks.bankDDeep.shape 179594 M.overhead.toNat PairBanks.resDDeep - 1), ¬ G ∣ Q) :
    ∃ iv' ∈ ivls, iv'.a = jetDegree G ∧ iv'.slo ≤ seedDegree G ∧ seedDegree G ≤ iv'.shi ∧
      (iv'.isLW = false → iv' = iv) ∧
      Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv'.f1 iv'.e1 iv'.v1) ∧
      (iv'.has2 = true → Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv'.f2 iv'.e2 iv'.v2)) := by
  let hasLW := ivls.any (fun lw => lw.isLW && lw.a == iv.a && lw.slo == iv.slo && lw.shi == iv.shi)
  by_cases hLW : hasLW = true
  · obtain ⟨lw, hlw_mem, hlw_cond⟩ := List.any_eq_true.mp hLW
    simp only [Bool.and_eq_true, beq_iff_eq] at hlw_cond
    obtain ⟨⟨⟨hlw_is, hlw_a⟩, hlw_slo⟩, hlw_shi⟩ := hlw_cond
    have hlw_ok := hall lw hlw_mem
    unfold choiceRecOk at hlw_ok
    rw [hlw_is] at hlw_ok
    simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, Bool.not_eq_true'] at hlw_ok
    obtain ⟨⟨⟨⟨⟨⟨hlwa2, hcases⟩, _⟩, hfee⟩, he0⟩, hv0⟩, hnh2⟩ := hlw_ok
    let W := RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw
    rcases hcases with (⟨hs31, hle35⟩ | ⟨hs36, hle41⟩) | ⟨hs42, hle48⟩
    · by_cases hlt : W < 288872
      · obtain ⟨P⟩ := piece_of_lowWeight F Crt (by omega) hi noPole residues phys prime slope (by omega) ⟨0, by decide⟩ (by change seedDegree G ≤ 35; omega) (by simpa [lwThresh, W] using hlt)
        have hf_eq : lwFee ⟨0, by decide⟩ ≤ lw.f1 := by unfold lwFeeFor at hfee; simpa [Nat.ble_eq, hle35] using hfee
        exact ⟨lw, hlw_mem, by omega, by omega, by omega, (fun h => by rw [hlw_is] at h; cases h), ⟨P.mono Subset.rfl hf_eq (Nat.zero_le _) (Nat.zero_le _)⟩, (fun h => by rw [hnh2] at h; cases h)⟩
      · have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst (hall iv hmem) hnlw ha hslo hshi hH hWD hDD (fun _ _ _ => by dsimp [W] at hlt; omega) (fun _ _ h => by omega) (fun _ _ h => by omega)
        exact ⟨iv, hmem, ha.symm, hslo, hshi, fun _ => rfl, hp.1, hp.2⟩
    · by_cases hlt : W < 287581
      · obtain ⟨P⟩ := piece_of_lowWeight F Crt (by omega) hi noPole residues phys prime slope (by omega) ⟨1, by decide⟩ (by change seedDegree G ≤ 41; omega) (by simpa [lwThresh, W] using hlt)
        have hgt35 : ¬ lw.shi ≤ 35 := by omega
        have hf_eq : lwFee ⟨1, by decide⟩ ≤ lw.f1 := by unfold lwFeeFor at hfee; rw [ite_eq_right (by simpa [Nat.ble_eq] using hgt35), ite_eq_left (by simpa [Nat.ble_eq] using hle41)] at hfee; exact hfee
        exact ⟨lw, hlw_mem, by omega, by omega, by omega, (fun h => by rw [hlw_is] at h; cases h), ⟨P.mono Subset.rfl hf_eq (Nat.zero_le _) (Nat.zero_le _)⟩, (fun h => by rw [hnh2] at h; cases h)⟩
      · have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst (hall iv hmem) hnlw ha hslo hshi hH hWD hDD (fun _ _ h => by omega) (fun _ _ _ => by dsimp [W] at hlt; omega) (fun _ _ h => by omega)
        exact ⟨iv, hmem, ha.symm, hslo, hshi, fun _ => rfl, hp.1, hp.2⟩
    · by_cases hlt : W < 285817
      · obtain ⟨P⟩ := piece_of_lowWeight F Crt (by omega) hi noPole residues phys prime slope (by omega) ⟨2, by decide⟩ (by change seedDegree G ≤ 48; omega) (by simpa [lwThresh, W] using hlt)
        have hgt35 : ¬ lw.shi ≤ 35 := by omega
        have hgt41 : ¬ lw.shi ≤ 41 := by omega
        have hf_eq : lwFee ⟨2, by decide⟩ ≤ lw.f1 := by unfold lwFeeFor at hfee; rw [ite_eq_right (by simpa [Nat.ble_eq] using hgt35), ite_eq_right (by simpa [Nat.ble_eq] using hgt41), ite_eq_left (by simpa [Nat.ble_eq] using hle48)] at hfee; exact hfee
        exact ⟨lw, hlw_mem, by omega, by omega, by omega, (fun h => by rw [hlw_is] at h; cases h), ⟨P.mono Subset.rfl hf_eq (Nat.zero_le _) (Nat.zero_le _)⟩, (fun h => by rw [hnh2] at h; cases h)⟩
      · have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst (hall iv hmem) hnlw ha hslo hshi hH hWD hDD (fun _ _ h => by omega) (fun _ _ h => by omega) (fun _ _ _ => by dsimp [W] at hlt; omega)
        exact ⟨iv, hmem, ha.symm, hslo, hshi, fun _ => rfl, hp.1, hp.2⟩
  · have hLWf : hasLW = false := Bool.eq_false_iff.mpr hLW
    have hok' := hall iv hmem
    change choiceRecOk amask useWD useDD hasLW iv = true at hok'
    rw [hLWf] at hok'
    have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst hok' hnlw ha hslo hshi hH hWD hDD (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    exact ⟨iv, hmem, ha.symm, hslo, hshi, fun _ => rfl, hp.1, hp.2⟩

theorem choiceRec_of_light {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2400 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2500)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hNotHvy : ¬ IsHeavy (jetDegree G) (seedDegree G))
    (amask : ℕ) (h1 : 1 ≤ amask) (h30 : amask ≤ 30)
    (hsmax : seedDegree G ≤ smaxMask (31 - amask) (jetDegree G))
    (hH : ∀ j : Fin 5, ((amask >>> j.val) &&& 1) = 1 → ∃ Q ∈ helperSub Crt (word M) j, ¬ G ∣ Q) :
    ∃ iv ∈ lightPerA amask false false,
      iv.a = jetDegree G ∧ iv.slo ≤ seedDegree G ∧ seedDegree G ≤ iv.shi ∧
      (iv.isLW = false → ¬ (iv.a = 2 ∧ (iv.slo = 31 ∨ iv.slo = 36 ∨ (iv.slo = 42 ∨ iv.slo = 45)))) ∧
      Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv.f1 iv.e1 iv.v1) ∧
      (iv.has2 = true → Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv.f2 iv.e2 iv.v2)) := by
  have ham_m : amask ∈ (List.range 30).map (· + 1) := List.mem_map.mpr ⟨amask - 1, List.mem_range.mpr (by omega), by omega⟩
  have hkey := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp light_all_ok amask ham_m) false (by simp)) false (by simp)
  have hne : (lightPerA amask false false).isEmpty = false := by
    cases h : (lightPerA amask false false).isEmpty
    · rfl
    · simp [h] at hkey
  rw [hne] at hkey; simp only [Bool.false_eq_true, ↓reduceIte] at hkey
  unfold lightKeyOk at hkey; simp only [Bool.and_eq_true, List.all_eq_true] at hkey
  have ha_mem : jetDegree G ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) := by interval_cases (jetDegree G) <;> simp
  have hlt_hmin : seedDegree G < heavyMinOf (jetDegree G) := by
    by_contra hge; exact hNotHvy ((heavyMinOf_le_iff jd2 jd7 sd1).mp (by omega))
  have hcov := hkey.2 (jetDegree G) ha_mem (seedDegree G - 1) (List.mem_range.mpr (by omega))
  obtain ⟨iv, hiv_mem, hiv_c⟩ := List.any_eq_true.mp hcov
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.ble_eq] at hiv_c
  have h1s : seedDegree G - 1 + 1 = seedDegree G := by omega
  rw [h1s] at hiv_c
  obtain ⟨iv', hiv', ha', hslo', hshi', _, hp1, hp2⟩ := piece_of_ivls_aux F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst
    hkey.1 hiv_mem hiv_c.1.1.1 hiv_c.1.1.2.symm hiv_c.1.2 hiv_c.2 hH (fun h => by cases h) (fun h => by cases h)
  refine ⟨iv', hiv', ha', hslo', hshi', fun _ hbad => ?_, hp1, hp2⟩
  have : heavyMinOf 2 = 15 := rfl
  have h2 : jetDegree G = 2 := by omega
  rw [h2] at hlt_hmin
  omega

theorem choiceRec_of_heavy {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2400 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2500)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128556 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hHvy : IsHeavy (jetDegree G) (seedDegree G))
    (amask : ℕ) (h1 : 1 ≤ amask) (h30 : amask ≤ 30)
    (hsmax : seedDegree G ≤ smaxMask (31 - amask) (jetDegree G))
    (hH : ∀ j : Fin 5, ((amask >>> j.val) &&& 1) = 1 → ∃ Q ∈ helperSub Crt (word M) j, ¬ G ∣ Q) :
    let idp := isDeepOf (jetDegree G) (seedDegree G)
    ∃ iv ∈ heavyIvls amask false false idp,
      iv.a = jetDegree G ∧ iv.slo ≤ seedDegree G ∧ seedDegree G ≤ iv.shi ∧
      (iv.isLW = false → (heavyIvls amask false false idp).any (fun lw => lw.isLW && lw.a == iv.a && lw.slo == iv.slo && lw.shi == iv.shi) = true →
        (iv.a = 2 → iv.slo = 31 → 288872 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw) ∧
        (iv.a = 2 → iv.slo = 36 → 287581 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw) ∧
        (iv.a = 2 → (iv.slo = 42 ∨ iv.slo = 45) → 285817 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)) ∧
      Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv.f1 iv.e1 iv.v1) ∧
      (iv.has2 = true → Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv.f2 iv.e2 iv.v2)) := by
  intro idp
  have hne : (heavyIvls amask false false idp).isEmpty = false := by
    by_cases h15 : amask ≤ 15
    · have hm : amask ∈ (List.range 15).map (· + 1) := List.mem_map.mpr ⟨amask - 1, List.mem_range.mpr (by omega), by omega⟩
      have h := List.all_eq_true.mp (List.all_eq_true.mp (by decide : ((List.range 15).map (· + 1)).all (fun am => [false, true].all (fun idp => !(heavyIvls am false false idp).isEmpty)) = true) amask hm) idp (by simp)
      simpa using h
    · have hm : amask ∈ (List.range 15).map (· + 16) := List.mem_map.mpr ⟨amask - 16, List.mem_range.mpr (by omega), by omega⟩
      have h := List.all_eq_true.mp (List.all_eq_true.mp (by decide : ((List.range 15).map (· + 16)).all (fun am => [false, true].all (fun idp => !(heavyIvls am false false idp).isEmpty)) = true) amask hm) idp (by simp)
      simpa using h
  have hkey := heavy_all_ok amask false false idp h1 h30 hne
  unfold heavyKeyOk at hkey; simp only [Bool.and_eq_true, List.all_eq_true] at hkey
  have ha_mem : jetDegree G ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) := by interval_cases (jetDegree G) <;> simp
  have hge_hmin : heavyMinOf (jetDegree G) ≤ seedDegree G := (heavyMinOf_le_iff jd2 jd7 sd1).mpr hHvy
  have hcov0 := hkey.2 (jetDegree G) ha_mem
  have hble : Nat.ble (heavyMinOf (jetDegree G)) (smaxMask (31 - amask) (jetDegree G)) = true := Nat.ble_eq.mpr (hge_hmin.trans hsmax)
  rw [if_pos hble] at hcov0
  have hcov := List.all_eq_true.mp hcov0 (seedDegree G - heavyMinOf (jetDegree G)) (List.mem_range.mpr (by omega))
  have hadd : heavyMinOf (jetDegree G) + (seedDegree G - heavyMinOf (jetDegree G)) = seedDegree G := by omega
  rw [hadd] at hcov; simp only [idp, beq_self_eq_true, ↓reduceIte] at hcov
  obtain ⟨iv, hiv_mem, hiv_c⟩ := List.any_eq_true.mp hcov
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.ble_eq] at hiv_c
  let hasLW := (heavyIvls amask false false idp).any (fun lw => lw.isLW && lw.a == iv.a && lw.slo == iv.slo && lw.shi == iv.shi)
  let W := RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw
  by_cases hLW : hasLW = true
  · obtain ⟨lw, hlw_mem, hlw_cond⟩ := List.any_eq_true.mp hLW
    simp only [Bool.and_eq_true, beq_iff_eq] at hlw_cond
    obtain ⟨⟨⟨hlw_is, hlw_a⟩, hlw_slo⟩, hlw_shi⟩ := hlw_cond
    have hlw_ok := hkey.1 lw hlw_mem
    unfold choiceRecOk at hlw_ok; rw [hlw_is] at hlw_ok
    simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, Bool.not_eq_true'] at hlw_ok
    obtain ⟨⟨⟨⟨⟨⟨hlwa2, hcases⟩, _⟩, hfee⟩, he0⟩, hv0⟩, hnh2⟩ := hlw_ok
    rcases hcases with (⟨hs31, hle35⟩ | ⟨hs36, hle41⟩) | ⟨hs42, hle48⟩
    · by_cases hlt : W < 288872
      · obtain ⟨P⟩ := piece_of_lowWeight F Crt (by omega) hi noPole residues phys prime slope (by omega) ⟨0, by decide⟩ (by change seedDegree G ≤ 35; omega) (by simpa [lwThresh, W] using hlt)
        have hf_eq : lwFee ⟨0, by decide⟩ ≤ lw.f1 := by unfold lwFeeFor at hfee; simpa [Nat.ble_eq, hle35] using hfee
        exact ⟨lw, hlw_mem, by omega, by omega, by omega, (fun h _ => by rw [hlw_is] at h; cases h), ⟨P.mono Subset.rfl hf_eq (Nat.zero_le _) (Nat.zero_le _)⟩, (fun h => by rw [hnh2] at h; cases h)⟩
      · have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst (hkey.1 iv hiv_mem) hiv_c.1.1.1 hiv_c.1.1.2.symm hiv_c.1.2 hiv_c.2 hH (fun h => by cases h) (fun h => by cases h) (fun _ _ _ => by dsimp [W] at hlt; omega) (fun _ _ h => by omega) (fun _ _ h => by omega)
        exact ⟨iv, hiv_mem, hiv_c.1.1.2, hiv_c.1.2, hiv_c.2, fun _ _ => ⟨fun _ _ => by dsimp [W] at hlt; omega, fun _ h => by omega, fun _ h => by omega⟩, hp.1, hp.2⟩
    · by_cases hlt : W < 287581
      · obtain ⟨P⟩ := piece_of_lowWeight F Crt (by omega) hi noPole residues phys prime slope (by omega) ⟨1, by decide⟩ (by change seedDegree G ≤ 41; omega) (by simpa [lwThresh, W] using hlt)
        have hgt35 : ¬ lw.shi ≤ 35 := by omega
        have hf_eq : lwFee ⟨1, by decide⟩ ≤ lw.f1 := by unfold lwFeeFor at hfee; rw [ite_eq_right (by simpa [Nat.ble_eq] using hgt35), ite_eq_left (by simpa [Nat.ble_eq] using hle41)] at hfee; exact hfee
        exact ⟨lw, hlw_mem, by omega, by omega, by omega, (fun h _ => by rw [hlw_is] at h; cases h), ⟨P.mono Subset.rfl hf_eq (Nat.zero_le _) (Nat.zero_le _)⟩, (fun h => by rw [hnh2] at h; cases h)⟩
      · have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst (hkey.1 iv hiv_mem) hiv_c.1.1.1 hiv_c.1.1.2.symm hiv_c.1.2 hiv_c.2 hH (fun h => by cases h) (fun h => by cases h) (fun _ _ h => by omega) (fun _ _ _ => by dsimp [W] at hlt; omega) (fun _ _ h => by omega)
        exact ⟨iv, hiv_mem, hiv_c.1.1.2, hiv_c.1.2, hiv_c.2, fun _ _ => ⟨fun _ h => by omega, fun _ _ => by dsimp [W] at hlt; omega, fun _ h => by omega⟩, hp.1, hp.2⟩
    · by_cases hlt : W < 285817
      · obtain ⟨P⟩ := piece_of_lowWeight F Crt (by omega) hi noPole residues phys prime slope (by omega) ⟨2, by decide⟩ (by change seedDegree G ≤ 48; omega) (by simpa [lwThresh, W] using hlt)
        have hgt35 : ¬ lw.shi ≤ 35 := by omega
        have hgt41 : ¬ lw.shi ≤ 41 := by omega
        have hf_eq : lwFee ⟨2, by decide⟩ ≤ lw.f1 := by unfold lwFeeFor at hfee; rw [ite_eq_right (by simpa [Nat.ble_eq] using hgt35), ite_eq_right (by simpa [Nat.ble_eq] using hgt41), ite_eq_left (by simpa [Nat.ble_eq] using hle48)] at hfee; exact hfee
        exact ⟨lw, hlw_mem, by omega, by omega, by omega, (fun h _ => by rw [hlw_is] at h; cases h), ⟨P.mono Subset.rfl hf_eq (Nat.zero_le _) (Nat.zero_le _)⟩, (fun h => by rw [hnh2] at h; cases h)⟩
      · have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst (hkey.1 iv hiv_mem) hiv_c.1.1.1 hiv_c.1.1.2.symm hiv_c.1.2 hiv_c.2 hH (fun h => by cases h) (fun h => by cases h) (fun _ _ h => by omega) (fun _ _ h => by omega) (fun _ _ _ => by dsimp [W] at hlt; omega)
        exact ⟨iv, hiv_mem, hiv_c.1.1.2, hiv_c.1.2, hiv_c.2, fun _ _ => ⟨fun _ h => by omega, fun _ h => by omega, fun _ _ => by dsimp [W] at hlt; omega⟩, hp.1, hp.2⟩
  · have hLWf : hasLW = false := Bool.eq_false_iff.mpr hLW
    have hok' := hkey.1 iv hiv_mem
    change choiceRecOk amask false false hasLW iv = true at hok'
    rw [hLWf] at hok'
    have hp := piece_of_choiceRec_direct F Crt lo hi noPole residues phys prime slope jd2 jd7 sd1 wtConst hok' hiv_c.1.1.1 hiv_c.1.1.2.symm hiv_c.1.2 hiv_c.2 hH (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    exact ⟨iv, hiv_mem, hiv_c.1.1.2, hiv_c.1.2, hiv_c.2, (fun _ hhas => by change hasLW = true at hhas; rw [hLWf] at hhas; cases hhas), hp.1, hp.2⟩

theorem up_lw_imp_base_lw :
    ((List.range 30).map (· + 1)).all (fun am =>
      [false, true].all (fun idp =>
        let base := heavyIvls am false false idp
        [false, true].all (fun uW => [false, true].all (fun uD =>
          let dst := heavyIvls am uW uD idp
          base.all (fun x => x.isLW ||
            dst.all (fun d =>
              !(d.isLW == false && d.a == x.a && Nat.ble d.slo x.slo && Nat.ble x.shi d.shi) ||
              !(dst.any (fun lw => lw.isLW && lw.a == d.a && lw.slo == d.slo && lw.shi == d.shi)) ||
              (x.slo == d.slo && base.any (fun lw => lw.isLW && lw.a == x.a && lw.slo == x.slo && lw.shi == x.shi)))))))) = true := by decide +kernel

theorem light_no_lw :
    ((List.range 30).map (· + 1)).all (fun am =>
      [false, true].all (fun uW => [false, true].all (fun uD =>
        (lightPerA am uW uD).all (fun x => !x.isLW)))) = true := by decide +kernel

end
end Koala6978.Band78A1.PieceBridge
