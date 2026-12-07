import ProximityPrize.SubmissionLower.Band2316_Slots
import ProximityPrize.SubmissionLower.Band2316_PieceBridge

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

/-!
# Complete Near-Model Closure on `[2316, 2350]` (`Band2316_NearModel`)

Assembles all 5 helper classifications, canonical RGS partition, Branch 1 (`m = 0`),
Case II (`m = 1, part = [31]`), Case I-1 (`m = 1, part = [smask], smask ≤ 30`), and
Case I-2 (`2 ≤ m`, ALL 171 partitions via `caseI2_all_ok`) into the unconditional theorem:
```lean
theorem Koala6972.Band2316.NearModel.count ... : Γ.card ≤ 274811037796760386
```
-/

namespace Koala6972.Band2316.NearModel
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL poleProduct)
open K1_14_2 (UsesSeed toJet eval_toJet)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open PrefixRows (Common)
open Koala6972.Band2316.Helper5 (bankAt helperBank helperCutoff helperReserve)
open Koala6972.Band2316.HelperForbid (forbidCutoff)
open Koala6972.Band2316.RescueSrc (IsHeavy)
open Koala6972.Band2316.NormalMerge (NormalPiece)
open Koala6972.Band2316.RescueSpecs (fitsAnyBook)
open Koala6972.Band2316.RescueTables
  (ProfId profParams profKilledSlot profReqT1 profReqHvy
   fastFitsAnyBook fitsAnyBook_of_fast fitsAnyBook_mono
   Box sumBoxes profClosesConcrete exists_prof_of_checkOneCombo
   max5 isRGS smaskForPrime partOfRGS pop5 nonaffMask heavySlotsMask smaxMask heavyMinOf
   lightLookup heavyLookup heavyNoPairIvls caseIIEntries CaseIIEntry EntryKind
   caseIIOneOk caseII_all_ok caseII_covers_all branch1_and_caseII_direct_ok
   soundProfs profAllowedForPart partCandidates checkOneCombo
   checkCaseI1One caseI1_all_ok checkPartI2 allPartitions caseI2_all_ok rgs_mem_allPartitions)
open Koala6972.Band2316.ProfBridge (profOf count_of_fitsAnyBook_pid)
open Koala6972.Band2316.Slots
  (HelperKind classifyHelper common_of_associated isRelPrime_of_not_associated
   avoids_helper_of_not_associated exists_atMostOne_fail Shrunk
   SlotData buildRows_all5 buildRows_general)
open Koala6972.Band2316.PieceBridge
  (zeroSet avoids_soloAllowed piece_of_earlyEntryOk piece_of_normEntryOk
   piece_of_light piece_of_heavy heavyMinOf_le_seedDegree piece_of_heavyNoPair)
open Koala6972.Order2 (seedCap seed_zero_card_le_30)
open scoped Classical BigOperators

/-! ### 1. Pure Combinatorial Helper Lemmas -/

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
      s ≤ (if (smask &&& (1 <<< k.val)) != 0 then forbidCutoff k a - 1 else 99) := by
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
  have h0 : s ≤ (if (smask &&& 1) != 0 then forbidCutoff 0 a - 1 else 99) := hb 0
  have h1 : s ≤ (if (smask &&& 2) != 0 then forbidCutoff 1 a - 1 else 99) := hb 1
  have h2 : s ≤ (if (smask &&& 4) != 0 then forbidCutoff 2 a - 1 else 99) := hb 2
  have h3 : s ≤ (if (smask &&& 8) != 0 then forbidCutoff 3 a - 1 else 99) := hb 3
  have h4 : s ≤ (if (smask &&& 16) != 0 then forbidCutoff 4 a - 1 else 99) := hb 4
  exact le_min h0 (le_min h1 (le_min h2 (le_min h3 h4)))

private theorem bit_of_sub {a b : ℕ} (hsub : (a &&& b) = a) (k : Fin 5)
    (hka : ((a >>> k.val) &&& 1) == 1) : ((b >>> k.val) &&& 1) = 1 := by
  have ha1 : (a >>> k.val) &&& 1 = 1 := beq_iff_eq.mp hka
  have hta : a.testBit k.val = true := (testBit_eq_true_iff_bit1 a k.val).mpr ha1
  have htb : b.testBit k.val = true := by
    have := congrArg (fun n => n.testBit k.val) hsub
    rw [Nat.testBit_and, hta, Bool.true_and] at this
    exact this
  exact (testBit_eq_true_iff_bit1 b k.val).mp htb

private theorem soundProfs_notC2 :
    soundProfs.all (fun pid =>
      decide (pid ≠ .p_all5_a2s1 ∧ pid ≠ .p_all5_a2s25 ∧ pid ≠ .p_all5_a3s1 ∧
              pid ≠ .p_all5_a3s9 ∧ pid ≠ .p_all5_a3s15)) = true := by decide +kernel

private theorem allPartitions_sm_bounds :
    allPartitions.all (fun part => part.all (fun sm => decide (1 ≤ sm ∧ sm ≤ 30))) = true := by
  decide +kernel

private theorem caseII_prof_guard :
    caseIIEntries.all (fun c =>
      (c.prof == .p_all5_a2s25 && c.a == 2 && decide (31 ≤ c.slo)) ||
      (c.prof == .p_all5_a3s1  && decide (3 ≤ c.a) && decide (1 ≤ c.slo)) ||
      (c.prof == .p_all5_a3s9  && decide (3 ≤ c.a) && decide (9 ≤ c.slo)) ||
      (c.prof == .p_all5_a3s15 && decide (3 ≤ c.a) && decide (15 ≤ c.slo))) = true := by
  decide +kernel

/-! ### 2. Canonical RGS Partition & Class-Representative Bundle (`RGSData`) -/

private structure RGSData {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) where
  hk : ∀ k : Fin 5, HelperKind Crt word k
  r : Fin 5 → Fin 6
  hrgs : isRGS (r 0) (r 1) (r 2) (r 3) (r 4) = true
  hr0 : ∀ k : Fin 5, (r k).val = 0 ↔ ¬ (hk k).isNonaff
  hassoc : ∀ k₁ k₂ : Fin 5, (hk k₁).isNonaff → (hk k₂).isNonaff →
    (r k₁ = r k₂ ↔ Associated (hk k₁).ex (hk k₂).ex)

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

private noncomputable def buildRGS {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) : RGSData Crt word :=
  let hk : ∀ k : Fin 5, HelperKind Crt word k := fun k => classifyHelper lo hi Crt word k
  have hex := mkRGS5 (fun k => (hk k).isNonaff) (fun i j => Associated (hk i).ex (hk j).ex)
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
        (5 - pop5 na == ((List.finRange 5).filter (fun k => (r k).val == 0)).length) &&
        ((List.range (1 <<< m)).all (fun hm =>
          let hs := heavySlotsMask part hm
          (List.finRange 5).all (fun k =>
            (((hs >>> k.val) &&& 1) == 1) == ((r k).val != 0 && (((hm >>> ((r k).val - 1)) &&& 1) == 1))))) &&
        ((List.finRange 5).all (fun k =>
          part.contains (1 <<< k.val) ==
            ((r k).val != 0 && (List.finRange 5).all (fun k' => (r k' != r k) || (k' == k)))))))))) = true := by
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
    (5 - pop5 na = ((List.finRange 5).filter (fun k => (r k).val == 0)).length) ∧
    (∀ hm < 1 <<< m, ∀ k : Fin 5,
      (((heavySlotsMask part hm >>> k.val) &&& 1) == 1) = ((r k).val != 0 && (((hm >>> ((r k).val - 1)) &&& 1) == 1))) ∧
    (∀ k : Fin 5, part.contains (1 <<< k.val) = ((r k).val != 0 && (List.finRange 5).all (fun k' => (r k' != r k) || (k' == k)))) := by
  have h := List.all_eq_true.mp rgs_props_check a0 (List.mem_finRange a0)
  have h := List.all_eq_true.mp h a1 (List.mem_finRange a1)
  have h := List.all_eq_true.mp h a2 (List.mem_finRange a2)
  have h := List.all_eq_true.mp h a3 (List.mem_finRange a3)
  have h := List.all_eq_true.mp h a4 (List.mem_finRange a4)
  simp only [hrgs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · exact beq_iff_eq.mp h5
  · intro hm hhm k
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h6 hm (List.mem_range.mpr hhm)) k (List.mem_finRange k))
  · intro k; exact beq_iff_eq.mp (List.all_eq_true.mp h7 k (List.mem_finRange k))

/-! ### 3. Unified `NormalPiece` Combiner & `close_from_profCloses` -/

private theorem union_slot_pieces {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hi : M.overhead.toNat ≤ 2350)
    (hk : ∀ k : Fin 5, HelperKind Crt (word M) k)
    (r : Fin 5 → Fin 6)
    (hr0 : ∀ k : Fin 5, (r k).val = 0 ↔ ¬ (hk k).isNonaff)
    (part : List ℕ) (m : ℕ) (hpart_len : part.length = m)
    (hbit : ∀ i (hi : i < m) (k : Fin 5), (((part[i]'(by omega) >>> k.val) &&& 1) == 1) = ((r k).val == i + 1))
    (hrm : ∀ k : Fin 5, (r k).val ≤ m)
    (hnaff : 5 - pop5 (nonaffMask part) = ((List.finRange 5).filter (fun k => (r k).val == 0)).length)
    (clsG : ∀ i, i < m → Jet)
    (canon : Fin 5 → Jet)
    (hcanon0 : ∀ k : Fin 5, (r k).val = 0 → canon k = (hk k).ex)
    (hcanonP : ∀ k : Fin 5, ∀ hpos : 0 < (r k).val, canon k = clsG ((r k).val - 1) (by have := hrm k; omega))
    (pid : ProfId)
    (R : WideShrink.Rows (profOf pid) F Crt)
    (hR : ∀ k : Fin 5,
      (profKilledSlot pid = some k.val → (R.slot k).out.exception = 1) ∧
      (profKilledSlot pid ≠ some k.val → (R.slot k).out.exception = canon k))
    (boxes : List Box) (hblen : boxes.length = m)
    (hPcls : ∀ i (hi : i < m),
      Nonempty (NormalPiece F Crt (zeroSet F (clsG i hi)) (boxes[i]'(by omega)).f (boxes[i]'(by omega)).e (boxes[i]'(by omega)).v)) :
    let tot := sumBoxes (5 - pop5 (nonaffMask part)) (profKilledSlot pid) (part.zip boxes)
    Nonempty (NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0))
      tot.f tot.e tot.v) := by
  let zeroSlots := (List.finRange 5).filter (fun k => (r k).val == 0)
  have hAffList : ∀ L : List (Fin 5), (∀ k ∈ L, (r k).val = 0) →
      Nonempty (NormalPiece F Crt
        (Γ.filter (fun γ => ∃ k ∈ L, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0))
        (L.length * 3601363816317297) 0 0) := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨(NormalPiece.empty F Crt).mono ?_ (by simp) le_rfl le_rfl⟩
      intro γ hγ; simp at hγ
    | cons k ks ih =>
      intro hL
      obtain ⟨Pks⟩ := ih (fun k' hk' => hL k' (List.mem_cons_of_mem k hk'))
      have hk0 : (r k).val = 0 := hL k (List.mem_cons_self ..)
      have hPk : Nonempty (NormalPiece F Crt (zeroSet F (R.slot k).out.exception) 3601363816317297 0 0) := by
        by_cases hkill : profKilledSlot pid = some k.val
        · rw [(hR k).1 hkill, zeroSet_one_empty]
          exact ⟨(NormalPiece.empty F Crt).mono Subset.rfl (Nat.zero_le _) le_rfl le_rfl⟩
        · rw [(hR k).2 hkill, hcanon0 k hk0]
          have hnna : ¬ (hk k).isNonaff := (hr0 k).mp hk0
          cases hkk : hk k with
          | unit _ =>
            simp only [HelperKind.ex, zeroSet_one_empty]
            exact ⟨(NormalPiece.empty F Crt).mono Subset.rfl (Nat.zero_le _) le_rfl le_rfl⟩
          | aff G _ prime slope jd1 sd56 =>
            simp only [HelperKind.ex]
            have hcard := Band2316.Wide.affine_roots F (filter_subset _ Γ) hi
              prime slope jd1 sd56 (fun γ hγ => (mem_filter.mp hγ).2)
            have hfee : Band2316.Wide.affineFee = 3601363816317297 := by decide
            exact ⟨NormalPiece.ofCard F Crt (hfee ▸ hcard)⟩
          | nonaff _ _ _ _ _ _ _ _ _ _ _ _ =>
            rw [hkk] at hnna; exact (hnna trivial).elim
      obtain ⟨Pk⟩ := hPk
      refine ⟨(Pk.union Pks).mono ?_ (by simp [Nat.succ_mul]; omega) (by simp) (by simp)⟩
      intro γ hγ
      simp only [mem_filter] at hγ
      obtain ⟨hγΓ, ⟨k', hk', hzero⟩⟩ := hγ
      rcases List.mem_cons.mp hk' with rfl | hk's
      · exact mem_union_left _ (mem_filter.mpr ⟨hγΓ, hzero⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hγΓ, ⟨k', hk's, hzero⟩⟩)
  obtain ⟨Paff⟩ := hAffList zeroSlots (fun k hk => beq_iff_eq.mp (List.mem_filter.mp hk).2)
  rw [← hnaff] at Paff
  have hFold : ∀ (t : ℕ) (ht : t ≤ m),
      let rest := (part.zip boxes).drop (m - t)
      let acc := sumBoxes (5 - pop5 (nonaffMask part)) (profKilledSlot pid) rest
      Nonempty (NormalPiece F Crt
        (Γ.filter (fun γ => ∃ k : Fin 5, ((r k).val = 0 ∨ m - t < (r k).val) ∧
          jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0))
        acc.f acc.e acc.v) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hdrop : (part.zip boxes).drop (m - 0) = [] :=
        List.drop_eq_nil_of_le (by simp [hpart_len, hblen])
      dsimp only
      rw [hdrop]; simp only [sumBoxes]
      refine ⟨Paff.mono ?_ le_rfl le_rfl le_rfl⟩
      intro γ hγ
      simp only [mem_filter] at hγ ⊢
      obtain ⟨hγΓ, k, hcond, hzero⟩ := hγ
      have hk0 : (r k).val = 0 := by have := hrm k; omega
      exact ⟨hγΓ, k, List.mem_filter.mpr ⟨List.mem_finRange k, beq_iff_eq.mpr hk0⟩, hzero⟩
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
      rw [hdrop_succ]; simp only [sumBoxes]
      by_cases hkill_cls : RescueTables.isKilledSlot (profKilledSlot pid) (part[idx]'(by omega)) = true
      · simp only [hkill_cls, ↓reduceIte]
        refine ⟨Pprev.mono ?_ le_rfl le_rfl le_rfl⟩
        intro γ hγ
        simp only [mem_filter] at hγ ⊢
        obtain ⟨hγΓ, k, hcond, hzero⟩ := hγ
        by_cases heq : (r k).val = idx + 1
        · have hbit1 : ((part[idx]'(by omega) >>> k.val) &&& 1) = 1 := by
            have := hbit idx (by omega) k
            rw [heq, beq_self_eq_true] at this
            exact beq_iff_eq.mp this
          cases hks : profKilledSlot pid with
          | none => simp [RescueTables.isKilledSlot, hks] at hkill_cls
          | some k0 =>
            simp only [RescueTables.isKilledSlot, hks, beq_iff_eq] at hkill_cls
            rw [hkill_cls] at hbit1
            have hk_eq : k.val = k0 := by
              by_contra hne
              have ht1 : (1 <<< k0).testBit k.val = true :=
                (testBit_eq_true_iff_bit1 (1 <<< k0) k.val).mpr hbit1
              rw [Nat.testBit_shiftLeft] at ht1
              by_cases hge : k0 ≤ k.val
              · rcases Nat.exists_eq_succ_of_ne_zero (by omega : k.val - k0 ≠ 0) with ⟨d, hd⟩
                simp [hge, hd, Nat.testBit_succ] at ht1
              · simp [hge] at ht1
            have hex1 := (hR k).1 (by rw [hks, hk_eq])
            rw [hex1, ← eval_toJet, map_one, map_one] at hzero
            exact (one_ne_zero hzero).elim
        · exact ⟨hγΓ, k, by omega, hzero⟩
      · simp only [hkill_cls, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨Pt⟩ := hPcls idx (by omega)
        refine ⟨(Pprev.union Pt).mono ?_ le_rfl le_rfl le_rfl⟩
        intro γ hγ
        simp only [mem_filter] at hγ
        obtain ⟨hγΓ, k, hcond, hzero⟩ := hγ
        by_cases heq : (r k).val = idx + 1
        · by_cases hkill : profKilledSlot pid = some k.val
          · rw [(hR k).1 hkill, ← eval_toJet, map_one, map_one] at hzero
            exact (one_ne_zero hzero).elim
          · rw [(hR k).2 hkill, hcanonP k (by omega)] at hzero
            have hidx_eq : (r k).val - 1 = idx := by omega
            have hzero' : jetAt (clsG idx (by omega)) (M.label γ) (F.scalar γ) = 0 := by
              simpa [hidx_eq] using hzero
            exact mem_union_right _ (mem_filter.mpr ⟨hγΓ, hzero'⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hγΓ, k, by omega, hzero⟩)
  obtain ⟨Pfinal⟩ := hFold m le_rfl
  simp only [Nat.sub_self, List.drop_zero] at Pfinal
  refine ⟨Pfinal.mono ?_ le_rfl le_rfl le_rfl⟩
  intro γ hγ
  simp only [mem_filter] at hγ ⊢
  obtain ⟨hγΓ, k, hzero⟩ := hγ
  exact ⟨hγΓ, k, by omega, hzero⟩

private theorem close_from_profCloses {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2316 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2350)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (rg : RGSData Crt (word M))
    (m : ℕ) (hm_eq : m = max5 (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4))
    (part : List ℕ) (hpart_eq : part = partOfRGS (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4))
    (hmask : ℕ) (hhm : hmask < 1 <<< m)
    (clsG : ∀ i, i < m → Jet)
    (sd : SlotData Crt (word M))
    (hcanon0 : ∀ k : Fin 5, (rg.r k).val = 0 → sd.canon k = (rg.hk k).ex)
    (hcanonP : ∀ k : Fin 5, ∀ hpos : 0 < (rg.r k).val, sd.canon k = clsG ((rg.r k).val - 1) (by
      have : (rg.r k).val ≤ max5 (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4) := by
        fin_cases k <;> simp [max5]
      omega))
    (hsd_hk : sd.hk = rg.hk)
    (hHvyCls : ∀ i (hi : i < m), (((hmask >>> i) &&& 1) == 1) = true ↔ IsHeavy (clsG i hi))
    (xs : List Box) (hxlen : xs.length = m)
    (hPcls : ∀ i (hi : i < m),
      Nonempty (NormalPiece F Crt (zeroSet F (clsG i hi)) (xs[i]'(by omega)).f (xs[i]'(by omega)).e (xs[i]'(by omega)).v))
    (pid : ProfId)
    (hnotC2 : pid ≠ .p_all5_a2s1 ∧ pid ≠ .p_all5_a2s25 ∧ pid ≠ .p_all5_a3s1 ∧
              pid ≠ .p_all5_a3s9 ∧ pid ≠ .p_all5_a3s15)
    (hallow : profAllowedForPart part hmask pid = true)
    (hclose : profClosesConcrete (5 - pop5 (nonaffMask part)) part xs pid = true) :
    Γ.card ≤ 274811037796760386 := by
  have hrm : ∀ k : Fin 5, (rg.r k).val ≤ m := fun k => by
    rw [hm_eq]; fin_cases k <;> simp [max5]
  have hprops := rgs_props (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4) rg.hrgs
  have hr_vec : ![rg.r 0, rg.r 1, rg.r 2, rg.r 3, rg.r 4] = rg.r := by
    ext k; fin_cases k <;> rfl
  simp only [hr_vec, ← hm_eq, ← hpart_eq] at hprops
  obtain ⟨_, hbit, _, hnaBit, hnaCount, hhsBit, hcont⟩ := hprops
  have hpart_len : part.length = m := by rw [hpart_eq]; simp [partOfRGS, hm_eq]
  unfold profAllowedForPart at hallow
  simp only [Bool.and_eq_true, beq_iff_eq] at hallow
  obtain ⟨⟨hokKill, hokT1⟩, hokHvy⟩ := hallow
  have nonaff_of_bit (k : Fin 5) (hb : ((nonaffMask part >>> k.val) &&& 1) = 1) :
      (sd.hk k).isNonaff := by
    rw [hsd_hk]
    have hne : ((rg.r k).val != 0) = true := by rw [← hnaBit k]; exact beq_iff_eq.mpr hb
    have hnz : (rg.r k).val ≠ 0 := by simpa using hne
    by_contra hno; exact hnz ((rg.hr0 k).mpr hno)
  have kill_info (k0 : Fin 5) (hk0 : profKilledSlot pid = some k0.val) :
      (sd.hk k0).isNonaff ∧ ∀ k' : Fin 5, k' ≠ k0 → rg.r k' ≠ rg.r k0 := by
    simp only [hk0] at hokKill
    have hck := hcont k0; rw [hokKill] at hck
    have hck' := hck.symm
    simp only [Bool.and_eq_true, bne_iff_ne] at hck'
    refine ⟨?_, ?_⟩
    · rw [hsd_hk]; by_contra hno; exact hck'.1 ((rg.hr0 k0).mpr hno)
    · intro k' hne heq
      have h1 := List.all_eq_true.mp hck'.2 k' (List.mem_finRange k')
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
      rcases h1 with hne' | heq'
      · exact hne' heq
      · exact hne heq'
  have kill_avoids (k0 k1 : Fin 5) (hk0 : profKilledSlot pid = some k0.val) (hne : k1 ≠ k0) :
      (sd.hk k0).isNonaff ∧
      (∃ Q ∈ evaluated Crt (word M) (helperBank k1).shape (helperCutoff k1 M.overhead.toNat), ¬ sd.canon k0 ∣ Q) ∧
      ¬ Associated (sd.canon k0) (sd.canon k1) := by
    obtain ⟨hna0, huniq⟩ := kill_info k0 hk0
    have hne_r : rg.r k1 ≠ rg.r k0 := huniq k1 hne
    have hna0' : (rg.hk k0).isNonaff := by rwa [← hsd_hk]
    obtain ⟨_, p0, sl0, jd2_0, _, sd1_0, _⟩ := sd.nonaffPhys k0 hna0
    have hus0 := usesSeed_of_sd1 sd1_0
    have hna_ex0 : Associated (sd.canon k0) (rg.hk k0).ex := by
      have hcom0 : Common (evaluated Crt (word M) (helperBank k0).shape (helperCutoff k0 M.overhead.toNat)) (sd.canon k0) := by
        have hc := sd.hcanon k0; rw [hsd_hk] at hc
        cases h : rg.hk k0 <;> rw [h] at hc hna0'
        · exact hna0'.elim
        · exact hna0'.elim
        · exact hc
      cases h : rg.hk k0 with
      | unit _ => rw [h] at hna0'; exact hna0'.elim
      | aff _ _ _ _ _ _ => rw [h] at hna0'; exact hna0'.elim
      | nonaff G' _ com' p' _ _ _ _ _ _ _ _ =>
        simp only [HelperKind.ex]
        by_contra hna
        exact Helper5.helper_not_two k0 Crt (word M) lo (hi.trans (by decide))
          p0.irreducible com'.1 (isRelPrime_of_not_associated p0 p' hna)
          (by omega) com'.2.1 hus0 com'.2.2.1 hcom0.2.2.2 com'.2.2.2
    have hdiff_k1 : ∀ G' phys com p' sl' j2 j7 s1 s56 sL wL wC,
        rg.hk k1 = .nonaff G' phys com p' sl' j2 j7 s1 s56 sL wL wC → ¬ Associated (sd.canon k0) G' := by
      intro G' phys com p' sl' j2 j7 s1 s56 sL wL wC h1 ha
      have hna1 : (rg.hk k1).isNonaff := by rw [h1]; trivial
      have ha' : Associated (rg.hk k0).ex (rg.hk k1).ex := by
        rw [h1]; exact hna_ex0.symm.trans ha
      exact hne_r (((rg.hassoc k0 k1 hna0' hna1).mpr ha').symm)
    have hav : ∃ Q ∈ evaluated Crt (word M) (helperBank k1).shape (helperCutoff k1 M.overhead.toNat), ¬ sd.canon k0 ∣ Q :=
      avoids_helper_of_not_associated lo hi Crt (word M) k1 (rg.hk k1) p0 (by omega) hus0 jd2_0 hdiff_k1
    have hna_c01 : ¬ Associated (sd.canon k0) (sd.canon k1) := by
      intro ha
      by_cases hna1 : (rg.hk k1).isNonaff
      · have hcom1 : Common (evaluated Crt (word M) (helperBank k1).shape (helperCutoff k1 M.overhead.toNat)) (sd.canon k1) := by
          have hc := sd.hcanon k1; rw [hsd_hk] at hc
          cases h : rg.hk k1 <;> rw [h] at hc hna1
          · exact hna1.elim
          · exact hna1.elim
          · exact hc
        obtain ⟨Q, hQm, hQnd⟩ := hav
        exact hQnd ((common_of_associated ha.symm hcom1).2.2.2 Q hQm)
      · have hr10 : (rg.r k1).val = 0 := (rg.hr0 k1).mpr hna1
        rw [hcanon0 k1 hr10] at ha
        cases h1 : rg.hk k1 with
        | unit _ =>
          rw [h1] at ha; simp only [HelperKind.ex] at ha
          obtain ⟨u, hu⟩ := ha
          exact p0.not_isUnit (isUnit_of_mul_isUnit_left (hu ▸ isUnit_one))
        | aff G' _ p' _ jd1 _ =>
          rw [h1] at ha; simp only [HelperKind.ex] at ha
          obtain ⟨u, hu⟩ := ha
          have h1' : jetDegree (sd.canon k0) ≤ jetDegree G' := by
            rw [← hu, K1_14_2_2_2_1.jetDegree_mul p0.ne_zero u.ne_zero]; omega
          omega
        | nonaff _ _ _ _ _ _ _ _ _ _ _ _ => rw [h1] at hna1; exact hna1 trivial
    exact ⟨hna0, hav, hna_c01⟩
  obtain ⟨R, hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd pid hnotC2
    (fun hk0 => by obtain ⟨hna, hav, hna01⟩ := kill_avoids 0 1 hk0 (by decide); exact ⟨hna, hav, fun _ => hna01⟩)
    (fun hk1 => by obtain ⟨hna, hav, hna12⟩ := kill_avoids 1 2 hk1 (by decide); exact ⟨hna, hav, fun _ => hna12⟩)
    (fun k hk => nonaff_of_bit k (bit_of_sub hokT1 k hk))
    (fun k hk => by
      have hb_hs : ((heavySlotsMask part hmask >>> k.val) &&& 1) = 1 := bit_of_sub hokHvy k hk
      have hhs_k := hhsBit hmask hhm k
      have htrue : (((rg.r k).val != 0) && (((hmask >>> ((rg.r k).val - 1)) &&& 1) == 1)) = true := by
        rw [← hhs_k]; exact beq_iff_eq.mpr hb_hs
      simp only [Bool.and_eq_true, bne_iff_ne] at htrue
      have hpos : 0 < (rg.r k).val := by omega
      have hna : (sd.hk k).isNonaff := by rw [hsd_hk]; by_contra hno; exact htrue.1 ((rg.hr0 k).mpr hno)
      refine ⟨hna, ?_⟩
      rw [hcanonP k hpos]
      exact (hHvyCls ((rg.r k).val - 1) (by have := hrm k; omega)).mp htrue.2)
  obtain ⟨P⟩ := union_slot_pieces F Crt hi rg.hk rg.r rg.hr0 part m hpart_len hbit hrm hnaCount
    clsG sd.canon hcanon0 hcanonP pid R hR xs hxlen hPcls
  exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues P hclose

/-! ### 4. Unconditional Near-Model Count Theorem on `[2316, 2350]` -/

theorem count {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2316 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2350)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    Γ.card ≤ 274811037796760386 := by
  let rg := buildRGS lo hi Crt (word M)
  let m := max5 (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4)
  let part := partOfRGS (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4)
  have hrm : ∀ k : Fin 5, (rg.r k).val ≤ m := fun k => by fin_cases k <;> simp [m, max5]
  have hprops := rgs_props (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4) rg.hrgs
  have hr_vec : ![rg.r 0, rg.r 1, rg.r 2, rg.r 3, rg.r 4] = rg.r := by ext k; fin_cases k <;> rfl
  simp only [hr_vec] at hprops
  obtain ⟨hnonempty, hbit, hcompBit, hnaBit, hnaCount, hhsBit, hcont⟩ := hprops
  have hpart_len : part.length = m := by simp [part, partOfRGS, m]
  -- Pick canonical representative slot `clsRep i` and prime `clsG i` for each class `i < m`
  have hclsExist : ∀ i (hi_m : i < m), ∃ k : Fin 5, (rg.r k).val = i + 1 := hnonempty
  let clsRep : ∀ i, i < m → Fin 5 := fun i hi_m => Classical.choose (hclsExist i hi_m)
  have hclsRep : ∀ i (hi_m : i < m), (rg.r (clsRep i hi_m)).val = i + 1 :=
    fun i hi_m => Classical.choose_spec (hclsExist i hi_m)
  let clsG : ∀ i, i < m → Jet := fun i hi_m => (rg.hk (clsRep i hi_m)).ex
  have clsNonaff : ∀ i (hi_m : i < m), (rg.hk (clsRep i hi_m)).isNonaff := fun i hi_m => by
    by_contra hno; have := (rg.hr0 (clsRep i hi_m)).mpr hno; have := hclsRep i hi_m; omega
  have clsPhysEx : ∀ i (hi_m : i < m),
      ∃ phys : HelperPhysicalModel.Model Crt (clsG i hi_m),
        Prime (clsG i hi_m) ∧ (clsG i hi_m).natDegree = 1 ∧
        2 ≤ jetDegree (clsG i hi_m) ∧ jetDegree (clsG i hi_m) ≤ 7 ∧
        1 ≤ seedDegree (clsG i hi_m) ∧ seedDegree (clsG i hi_m) ≤ 56 ∧
        jetDegree (clsG i hi_m) * (131071 - M.overhead.toNat - 1) ≤
          RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw ∧
        jetDegree (clsG i hi_m) * 128721 - 1 ≤
          RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
    intro i hi_m
    have hna := clsNonaff i hi_m
    dsimp only [clsG]
    cases h : rg.hk (clsRep i hi_m) with
    | unit _ => rw [h] at hna; exact hna.elim
    | aff _ _ _ _ _ _ => rw [h] at hna; exact hna.elim
    | nonaff G phys _ pr sl j2 j7 s1 s56 _ wL wC =>
      exact ⟨phys, pr, sl, j2, j7, s1, s56, wL, wC⟩
  let clsPhys : ∀ i (hi_m : i < m), HelperPhysicalModel.Model Crt (clsG i hi_m) :=
    fun i hi_m => Classical.choose (clsPhysEx i hi_m)
  have clsSpec : ∀ i (hi_m : i < m),
      Prime (clsG i hi_m) ∧ (clsG i hi_m).natDegree = 1 ∧
      2 ≤ jetDegree (clsG i hi_m) ∧ jetDegree (clsG i hi_m) ≤ 7 ∧
      1 ≤ seedDegree (clsG i hi_m) ∧ seedDegree (clsG i hi_m) ≤ 56 ∧
      jetDegree (clsG i hi_m) * (131071 - M.overhead.toNat - 1) ≤
        RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys i hi_m).raw ∧
      jetDegree (clsG i hi_m) * 128721 - 1 ≤
        RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys i hi_m).raw :=
    fun i hi_m => Classical.choose_spec (clsPhysEx i hi_m)
  have clsCommon : ∀ i (hi_m : i < m) (k : Fin 5), (rg.r k).val = i + 1 →
      Common (evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)) (clsG i hi_m) := by
    intro i hi_m k hrk
    have hna_k : (rg.hk k).isNonaff := by by_contra hno; have := (rg.hr0 k).mpr hno; omega
    have hna_r := clsNonaff i hi_m
    have heq_r : rg.r k = rg.r (clsRep i hi_m) := Fin.ext (by rw [hrk, hclsRep i hi_m])
    have hass : Associated (rg.hk k).ex (clsG i hi_m) := (rg.hassoc k (clsRep i hi_m) hna_k hna_r).mp heq_r
    cases h : rg.hk k with
    | unit _ => rw [h] at hna_k; exact hna_k.elim
    | aff _ _ _ _ _ _ => rw [h] at hna_k; exact hna_k.elim
    | nonaff G' _ com' _ _ _ _ _ _ _ _ _ =>
      rw [h] at hass; exact common_of_associated hass com'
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
      hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.2.2.2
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
      (usesSeed_of_sd1 hsp.2.2.2.2.1) hsp.2.2.1 (fun G' phys com p' sl' j2 j7 s1 s56 sL wL wC hkk hass => by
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
    if hpos : 0 < (rg.r k).val then clsG ((rg.r k).val - 1) (by have := hrm k; omega) else (rg.hk k).ex
  have hcanon0 : ∀ k : Fin 5, (rg.r k).val = 0 → canon k = (rg.hk k).ex := fun k hz => by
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
        | nonaff _ _ _ _ _ _ _ _ _ _ _ _ => exact hcom
      · have hz : (rg.r k).val = 0 := by omega
        rw [hcanon0 k hz]
        have hnna := (rg.hr0 k).mp hz
        cases h : rg.hk k with
        | unit _ => rfl
        | aff _ _ _ _ _ _ => rfl
        | nonaff _ _ _ _ _ _ _ _ _ _ _ _ => rw [h] at hnna; exact (hnna trivial).elim
    nonaffPhys := fun k hna => by
      have hpos : 0 < (rg.r k).val := by
        have : (rg.r k).val ≠ 0 := fun hz => ((rg.hr0 k).mp hz) hna
        omega
      rw [hcanonP k hpos]
      have hsp := clsSpec ((rg.r k).val - 1) (by have := hrm k; omega)
      exact ⟨clsPhys ((rg.r k).val - 1) (by have := hrm k; omega),
        hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.2.2⟩
  }
  -- Branch on `m = 0`, `m = 1` (Case II / Case I-1), or `2 ≤ m` (Case I-2)!
  by_cases hm0 : m = 0
  · -- **BRANCH 1 (`m = 0`): all 5 helpers are unit or affine (`p0_raw`)**
    have hna0 : nonaffMask part = 0 := by
      have hpnil : part = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hpnil, nonaffMask]
    have hfit0 : let (pc, dc, wc, oC, sC) := profParams .p0_raw
        fitsAnyBook pc dc wc oC sC (5 * 3601363816317297) 0 0 = true := by
      have h := branch1_and_caseII_direct_ok
      simp only [Bool.and_eq_true] at h
      exact fitsAnyBook_of_fast h.1.1.1
    obtain ⟨R, hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd .p0_raw
      (by decide) (by simp [profKilledSlot]) (by simp [profKilledSlot])
      (by simp [profReqT1]) (by simp [profReqHvy])
    obtain ⟨P⟩ := union_slot_pieces F Crt hi rg.hk rg.r rg.hr0 part m hpart_len hbit hrm hnaCount
      clsG sd.canon hcanon0 hcanonP .p0_raw R hR [] (by simp [hm0]) (fun i hi => by omega)
    have htot : sumBoxes (5 - pop5 (nonaffMask part)) (profKilledSlot .p0_raw) (part.zip []) =
        ⟨5 * 3601363816317297, 0, 0⟩ := by
      simp [hna0, pop5, sumBoxes]
    rw [htot] at P
    exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues P hfit0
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
        have hsp := clsSpec 0 h0m
        set G := clsG 0 h0m
        set phys := clsPhys 0 h0m
        have hjdG : jetDegree G = jetDegree (clsG 0 h0m) := rfl
        have hsdG : seedDegree G = seedDegree (clsG 0 h0m) := rfl
        have hallCom : ∀ k : Fin 5, Common (evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)) G := by
          intro k
          have hb := hbit 0 h0m k
          have hk1 : ((part[0]'(by omega) >>> k.val) &&& 1) = 1 := by
            rw [h31]; fin_cases k <;> decide
          rw [beq_iff_eq.mpr hk1] at hb
          exact clsCommon 0 h0m k (beq_iff_eq.mp hb.symm)
        have hsmax31 : seedDegree G ≤ smaxMask 31 (jetDegree G) := by
          have := clsSmax 0 h0m; rwa [h31] at this
        have closeAll5 : ∀ (pid : ProfId) (U : Fin 5 → ℕ)
            (hsh : ∀ k : Fin 5, (profOf pid).helperShape k = (bankAt k (U k)).shape)
            (hU : ∀ k : Fin 5, U k ≤ (helperBank k).shape.U)
            (hshr : ∀ k : Fin 5, Shrunk Crt (word M) k (U k) G)
            {fP eP vP : ℕ}
            (hP : Nonempty (NormalPiece F Crt (zeroSet F G) fP eP vP))
            (hfit : let (pc, dc, wc, oC, sC) := profParams pid; fastFitsAnyBook pc dc wc oC sC fP eP vP = true),
            Γ.card ≤ 274811037796760386 := by
          intro pid U hsh hU hshr fP eP vP ⟨P⟩ hfit
          obtain ⟨R, hR⟩ := buildRows_all5 F Crt lo hi noPoleBlock residues pid U hsh hU hshr
          have hP' : NormalPiece F Crt
              (Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) fP eP vP :=
            P.mono (fun γ hγ => by
              simp only [mem_filter] at hγ ⊢
              obtain ⟨hγΓ, k, hzk⟩ := hγ
              rw [hR k] at hzk; exact ⟨hγΓ, hzk⟩) le_rfl le_rfl le_rfl
          exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues hP' (fitsAnyBook_of_fast hfit)
        have hdir := branch1_and_caseII_direct_ok
        simp only [Bool.and_eq_true] at hdir
        have hwt2 : 257441 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
          have h1 := Nat.mul_le_mul_right 128721 hsp.2.2.1
          have h2 := hsp.2.2.2.2.2.2.2
          omega
        have hwt3 : 3 ≤ jetDegree G → 386162 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
          intro h3
          have h1 := Nat.mul_le_mul_right 128721 h3
          have h2 := hsp.2.2.2.2.2.2.2
          omega
        have shr_t1_all : ∀ k : Fin 5, Shrunk Crt (word M) k (![5316, 6412, 8457, 15797, 36650] k) G := fun k => by
          fin_cases k
          · exact HelperForbid.shr_t1_0 lo hi Crt (word M) phys (hallCom 0) hsp.2.2.1 hwt2 hsp.2.2.2.2.1
          · exact HelperForbid.shr_t1_1 lo hi Crt (word M) phys (hallCom 1) hsp.2.2.1 hwt2 hsp.2.2.2.2.1
          · exact HelperForbid.shr_t1_2 lo hi Crt (word M) phys (hallCom 2) hsp.2.2.1 hwt2 hsp.2.2.2.2.1
          · exact HelperForbid.shr_t1_3 lo hi Crt (word M) phys (hallCom 3) hsp.2.2.1 hwt2 hsp.2.2.2.2.1
          · exact HelperForbid.shr_t1_4 lo hi Crt (word M) phys (hallCom 4) hsp.2.2.1 hwt2 hsp.2.2.2.2.1
        have shr_a2s25_all : 25 ≤ seedDegree G → ∀ k : Fin 5, Shrunk Crt (word M) k (![3791, 4536, 6008, 11178, 26311] k) G := fun hs25 k => by
          fin_cases k
          · exact HelperForbid.shr_a2s25_0 lo hi Crt (word M) phys (hallCom 0) hsp.2.2.1 hwt2 hs25
          · exact HelperForbid.shr_a2s25_1 lo hi Crt (word M) phys (hallCom 1) hsp.2.2.1 hwt2 hs25
          · exact HelperForbid.shr_a2s25_2 lo hi Crt (word M) phys (hallCom 2) hsp.2.2.1 hwt2 hs25
          · exact HelperForbid.shr_a2s25_3 lo hi Crt (word M) phys (hallCom 3) hsp.2.2.1 hwt2 hs25
          · exact HelperForbid.shr_a2s25_4 lo hi Crt (word M) phys (hallCom 4) hsp.2.2.1 hwt2 hs25
        have shr_a3s1_all : 3 ≤ jetDegree G → ∀ k : Fin 5, Shrunk Crt (word M) k (![4826, 5795, 7655, 14279, 33284] k) G := fun h3 k => by
          fin_cases k
          · exact HelperForbid.shr_a3s1_0 lo hi Crt (word M) phys (hallCom 0) h3 (hwt3 h3) hsp.2.2.2.2.1
          · exact HelperForbid.shr_a3s1_1 lo hi Crt (word M) phys (hallCom 1) h3 (hwt3 h3) hsp.2.2.2.2.1
          · exact HelperForbid.shr_a3s1_2 lo hi Crt (word M) phys (hallCom 2) h3 (hwt3 h3) hsp.2.2.2.2.1
          · exact HelperForbid.shr_a3s1_3 lo hi Crt (word M) phys (hallCom 3) h3 (hwt3 h3) hsp.2.2.2.2.1
          · exact HelperForbid.shr_a3s1_4 lo hi Crt (word M) phys (hallCom 4) h3 (hwt3 h3) hsp.2.2.2.2.1
        have shr_a3s9_all : 3 ≤ jetDegree G → 9 ≤ seedDegree G → ∀ k : Fin 5, Shrunk Crt (word M) k (![4373, 5241, 6930, 12914, 30213] k) G := fun h3 hs9 k => by
          fin_cases k
          · exact HelperForbid.shr_a3s9_0 lo hi Crt (word M) phys (hallCom 0) h3 (hwt3 h3) hs9
          · exact HelperForbid.shr_a3s9_1 lo hi Crt (word M) phys (hallCom 1) h3 (hwt3 h3) hs9
          · exact HelperForbid.shr_a3s9_2 lo hi Crt (word M) phys (hallCom 2) h3 (hwt3 h3) hs9
          · exact HelperForbid.shr_a3s9_3 lo hi Crt (word M) phys (hallCom 3) h3 (hwt3 h3) hs9
          · exact HelperForbid.shr_a3s9_4 lo hi Crt (word M) phys (hallCom 4) h3 (hwt3 h3) hs9
        have shr_a3s15_all : 3 ≤ jetDegree G → 15 ≤ seedDegree G → ∀ k : Fin 5, Shrunk Crt (word M) k (![4049, 4844, 6411, 11938, 28016] k) G := fun h3 hs15 k => by
          fin_cases k
          · exact HelperForbid.shr_a3s15_0 lo hi Crt (word M) phys (hallCom 0) h3 (hwt3 h3) hs15
          · exact HelperForbid.shr_a3s15_1 lo hi Crt (word M) phys (hallCom 1) h3 (hwt3 h3) hs15
          · exact HelperForbid.shr_a3s15_2 lo hi Crt (word M) phys (hallCom 2) h3 (hwt3 h3) hs15
          · exact HelperForbid.shr_a3s15_3 lo hi Crt (word M) phys (hallCom 3) h3 (hwt3 h3) hs15
          · exact HelperForbid.shr_a3s15_4 lo hi Crt (word M) phys (hallCom 4) h3 (hwt3 h3) hs15
        by_cases ha2s24 : jetDegree G = 2 ∧ seedDegree G ≤ 24
        · have hcard := seed_zero_card_le_30 F (filter_subset _ Γ) Crt (by omega) hi noPoleBlock residues
            (s := 24) (by decide) (by decide) hsp.1 hsp.2.1 ha2s24.1 ha2s24.2 (fun γ hγ => (mem_filter.mp hγ).2)
          exact closeAll5 .p_all5_a2s1 ![5316, 6412, 8457, 15797, 36650]
            (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide)
            shr_t1_all ⟨NormalPiece.ofCard F Crt hcard⟩ hdir.1.1.2
        · by_cases ha2s30 : jetDegree G = 2 ∧ seedDegree G ≤ 30
          · have hs25 : 25 ≤ seedDegree G := by omega
            have hcard := seed_zero_card_le_30 F (filter_subset _ Γ) Crt (by omega) hi noPoleBlock residues
              (s := 30) (by decide) (by decide) hsp.1 hsp.2.1 ha2s30.1 ha2s30.2 (fun γ hγ => (mem_filter.mp hγ).2)
            exact closeAll5 .p_all5_a2s25 ![3791, 4536, 6008, 11178, 26311]
              (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide)
              (shr_a2s25_all hs25) ⟨NormalPiece.ofCard F Crt hcard⟩ hdir.1.2
          · by_cases ha2low : jetDegree G = 2 ∧
                RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw <
                  _root_.Lower6960.Prefix6969Early.threshold ⟨55, by decide⟩
            · have hs25 : 25 ≤ seedDegree G := by omega
              have hcard := LowWeight.low_count F (filter_subset _ Γ) lo hi noPoleBlock
                (fun γ hγ => residues γ (mem_filter.mp hγ).1) phys hsp.1 hsp.2.1 ha2low.1 ⟨55, by decide⟩
                (by change seedDegree G ≤ 56; exact hsp.2.2.2.2.2.1) ha2low.2 (fun γ hγ => (mem_filter.mp hγ).2)
              have hlf : _root_.Lower6960.Prefix6969Early.lowFee = 21000000000000000 := rfl
              exact closeAll5 .p_all5_a2s25 ![3791, 4536, 6008, 11178, 26311]
                (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide)
                (shr_a2s25_all hs25) ⟨NormalPiece.ofCard F Crt (hlf ▸ hcard)⟩ hdir.2
            · -- All remaining Case II `(a, s)` covered uniformly by `caseIIEntries`!
              have hW31 : jetDegree G = 2 → 299051 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
                intro h2
                have hnotlt : ¬ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw <
                    _root_.Lower6960.Prefix6969Early.threshold ⟨55, by decide⟩ := fun hlt => ha2low ⟨h2, hlt⟩
                have ht : _root_.Lower6960.Prefix6969Early.threshold ⟨55, by decide⟩ = 299051 := by decide
                omega
              have ha_mem : jetDegree G ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) := by
                have hjd2 := hsp.2.2.1; have hjd7 := hsp.2.2.2.1
                have : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨ jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
                rcases this with h | h | h | h | h | h <;> simp [h]
              have hcov := List.all_eq_true.mp (List.all_eq_true.mp caseII_covers_all (jetDegree G) ha_mem)
                (seedDegree G) (List.mem_range.mpr (by omega))
              have hskip_false : ((seedDegree G == 0) || ((jetDegree G == 2) && Nat.ble (seedDegree G) 30)) = false := by
                have hsd1 := hsp.2.2.2.2.1
                cases h1 : (seedDegree G == 0) <;> cases h2 : (jetDegree G == 2) <;> cases h3 : Nat.ble (seedDegree G) 30 <;> simp at *
                · have := ha2s30 h2; omega
                · omega
                · omega
                · omega
                · omega
              simp only [hskip_false, Bool.false_eq_true, ↓reduceIte] at hcov
              obtain ⟨c, hc_mem, hmatch⟩ := List.any_eq_true.mp hcov
              simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hmatch
              obtain ⟨⟨hca, hslo⟩, hshi⟩ := hmatch
              have hcOk := List.all_eq_true.mp caseII_all_ok c hc_mem
              unfold caseIIOneOk at hcOk
              simp only [Bool.and_eq_true] at hcOk
              obtain ⟨hfit, hspec⟩ := hcOk
              have hPiece : Nonempty (NormalPiece F Crt (zeroSet F G) c.fee c.eStop c.vStop) := by
                have hav : ∀ sid, (RescuePlans.stageAllowed 0 false false sid ||
                    (true && RescuePlans.soloAllowed 0 c.a c.slo sid)) = true →
                    ∃ Q ∈ evaluated Crt (word M) (RescuePlans.stageOfId sid).1.shape
                      (Lower6960.HelperSource.cutoffCount (RescuePlans.stageOfId sid).1.shape 179711 M.overhead.toNat (RescuePlans.stageOfId sid).2 - 1), ¬ G ∣ Q := by
                  intro sid hsid
                  rcases Bool.or_eq_true_iff.mp hsid with hst | hso
                  · exact RescuePlans.avoids_stageAllowed hi Crt (word M) 0 false false
                      (fun k hk => by fin_cases k <;> simp at hk) (by simp) (by simp) hst
                  · exact avoids_soloAllowed lo hi Crt (word M) phys hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1
                      hsp.2.2.2.2.2.2.2 0 c.a c.slo hca.symm hslo (fun k hk => by fin_cases k <;> simp at hk)
                      (fun h2 _ => hW31 (by omega)) (Bool.and_eq_true_iff.mp hso).2
                cases hk : c.kind with
                | early =>
                  rw [hk] at hspec; simp only [Bool.and_eq_true, beq_iff_eq] at hspec
                  rw [hspec.1.1, hspec.1.2]
                  exact piece_of_earlyEntryOk F Crt lo hi noPoleBlock residues hsp.1 hsp.2.1 hsp.2.2.1
                    hspec.2 hca.symm.le hshi (fun sid _ => hav sid)
                | norm =>
                  rw [hk] at hspec
                  exact piece_of_normEntryOk F Crt lo hi noPoleBlock residues hsp.1 hsp.2.1
                    hspec hca.symm.le hshi (fun sid _ => hav sid)
                | o2 => rw [hk] at hspec; cases hspec
                | lw => rw [hk] at hspec; cases hspec
              have hpg := List.all_eq_true.mp caseII_prof_guard c hc_mem
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpg
              rcases hpg with ((⟨⟨hp, _⟩, hs⟩ | ⟨⟨hp, ha3⟩, _⟩) | ⟨⟨hp, ha3⟩, hs⟩) | ⟨⟨hp, ha3⟩, hs⟩
              · rw [hp] at hfit
                exact closeAll5 .p_all5_a2s25 ![3791, 4536, 6008, 11178, 26311]
                  (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide)
                  (shr_a2s25_all (by omega)) hPiece hfit
              · rw [hp] at hfit
                exact closeAll5 .p_all5_a3s1 ![4826, 5795, 7655, 14279, 33284]
                  (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide)
                  (shr_a3s1_all (by omega)) hPiece hfit
              · rw [hp] at hfit
                exact closeAll5 .p_all5_a3s9 ![4373, 5241, 6930, 12914, 30213]
                  (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide)
                  (shr_a3s9_all (by omega) (by omega)) hPiece hfit
              · rw [hp] at hfit
                exact closeAll5 .p_all5_a3s15 ![4049, 4844, 6411, 11938, 28016]
                  (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide)
                  (shr_a3s15_all (by omega) (by omega)) hPiece hfit
      · -- **CASE I-1 (`m = 1, 1 ≤ smask ≤ 30`)**
        set smask := part[0]'(by omega)
        have hsm30 : smask ≤ 30 := by omega
        have hsm_mem : smask ∈ (List.range 30).map (· + 1) := by
          rw [List.mem_map]; exact ⟨smask - 1, List.mem_range.mpr (by omega), by omega⟩
        have hI1 := List.all_eq_true.mp caseI1_all_ok smask hsm_mem
        unfold checkCaseI1One at hI1
        simp only [Bool.and_eq_true] at hI1
        have hsp := clsSpec 0 h0m
        let hmask : ℕ := if IsHeavy (clsG 0 h0m) then 1 else 0
        have hhm_lt : hmask < 1 <<< m := by dsimp [hmask]; rw [hm1]; split_ifs <;> decide
        have hHvyCls : ∀ i (hi_m : i < m), (((hmask >>> i) &&& 1) == 1) = true ↔ IsHeavy (clsG i hi_m) := by
          intro i hi_m
          have hi0 : i = 0 := by omega
          subst hi0
          dsimp [hmask]; split_ifs with h <;> simp [h]
        have hchk : checkOneCombo part hmask 0 0 = true := by
          rw [hp_eq]; dsimp [hmask]; split_ifs
          · exact hI1.2
          · exact hI1.1
        have hbx : ∃ b ∈ (partCandidates part hmask 0 0)[0]'(by simp [partCandidates, hpart_len, h0m]),
            Nonempty (NormalPiece F Crt (zeroSet F (clsG 0 h0m)) b.f b.e b.v) := by
          simp only [partCandidates, List.getElem_map, List.getElem_zip, List.getElem_range]
          by_cases hHvy : IsHeavy (clsG 0 h0m)
          · have hih : (((hmask >>> 0) &&& 1) == 1) = true := (hHvyCls 0 h0m).mpr hHvy
            simp only [hih, Bool.not_true, Bool.false_eq_true, bne_self_eq_false, Bool.or_self, ↓reduceIte]
            obtain ⟨iv, hiv, hP⟩ := piece_of_heavyNoPair F Crt lo hi noPoleBlock residues (clsPhys 0 h0m)
              hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2 hHvy
              (31 - smask) (by omega) (by omega)
              (by
                have h31s : 31 - (31 - smask) = smask := by omega
                rw [h31s]; exact clsSmax 0 h0m)
              (clsAvoidsH 0 h0m)
            exact ⟨⟨iv.fee, iv.eStop, iv.vStop⟩, List.mem_map.mpr ⟨iv, hiv, rfl⟩, hP⟩
          · have hih : (((hmask >>> 0) &&& 1) == 1) = false := by
              cases h : (((hmask >>> 0) &&& 1) == 1)
              · rfl
              · exact (hHvy ((hHvyCls 0 h0m).mp h)).elim
            simp only [hih, Bool.not_false, ↓reduceIte, bne_self_eq_false]
            obtain ⟨Pl⟩ := piece_of_light F Crt lo hi noPoleBlock residues (clsPhys 0 h0m)
              hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.2 hHvy
              (31 - smask) (by omega) (by omega) false false (clsAvoidsH 0 h0m) (by simp) (by simp)
            exact ⟨⟨(lightLookup (31 - smask) false false).fee, 0, 0⟩, List.mem_singleton_self _, ⟨Pl⟩⟩
        obtain ⟨b, hb_mem, hPb⟩ := hbx
        obtain ⟨pid, hpid_mem, hclose⟩ := exists_prof_of_checkOneCombo hchk [b]
          (by simp [partCandidates, hpart_len, hm1])
          (fun i h1 h2 => by
            have hi0 : i = 0 := by simp at h1; omega
            subst hi0; exact hb_mem)
        obtain ⟨hpid_s, hallow⟩ := List.mem_filter.mp hpid_mem
        have hnotAll := List.all_eq_true.mp soundProfs_notC2 pid hpid_s
        simp only [decide_eq_true_eq] at hnotAll
        exact close_from_profCloses F Crt lo hi noPoleBlock noPoleProd residues rg m rfl part rfl
          hmask hhm_lt clsG sd hcanon0 hcanonP rfl hHvyCls [b] (by simp [hm1])
          (fun i hi_m => by
            have hi0 : i = 0 := by omega
            subst hi0; exact hPb)
          pid hnotAll hallow hclose
    · -- **CASE I-2 (`2 ≤ m`): ALL 171 PARTITIONS UNIFORMLY VIA `caseI2_all_ok`!**
      have hm2 : 2 ≤ m := by omega
      have hpart_mem : part ∈ allPartitions := rgs_mem_allPartitions (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4) rg.hrgs hm2
      have hpart_ok := List.all_eq_true.mp caseI2_all_ok part hpart_mem
      have hsm_bds : ∀ sm ∈ part, 1 ≤ sm ∧ sm ≤ 30 := fun sm hsm =>
        decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp allPartitions_sm_bounds part hpart_mem) sm hsm)
      -- Heavy bitmask `hmask < 1 <<< m`
      have hmaskEx : ∃ hmask < 1 <<< m,
          ∀ i (hi_m : i < m), (((hmask >>> i) &&& 1) == 1) = true ↔ IsHeavy (clsG i hi_m) := by
        let step : ℕ → ℕ → ℕ := fun acc i =>
          if hi : i < m then if IsHeavy (clsG i hi) then acc + 2 ^ i else acc else acc
        have hgen : ∀ n (hn : n ≤ m),
            let v := (List.range n).foldl step 0
            v < 2 ^ n ∧
            (∀ i (hi_n : i < n), (((v >>> i) &&& 1) == 1) = true ↔ IsHeavy (clsG i (by omega))) := by
          intro n
          induction n with
          | zero => intro _; exact ⟨by norm_num, fun i hi => by omega⟩
          | succ n ih =>
            intro hn
            obtain ⟨hlt_n, hiff_n⟩ := ih (by omega)
            set prev := (List.range n).foldl step 0
            have hstep : (List.range (n + 1)).foldl step 0 =
                if IsHeavy (clsG n (by omega)) then prev + 2 ^ n else prev := by
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              simp only [prev, step, show n < m by omega, ↓reduceDIte]
            dsimp only
            rw [hstep]
            split_ifs with hHn
            · refine ⟨by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
              rw [beq_iff_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
              by_cases hin : i = n
              · subst hin
                have hq : (prev + 2 ^ i) / 2 ^ i = 1 := by
                  rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt_n]
                simp [hq, hHn]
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
                simp [hHn]
              · exact hiff_n i (by omega)
        obtain ⟨hlt, hiff⟩ := hgen m le_rfl
        exact ⟨(List.range m).foldl step 0, by simpa [Nat.shiftLeft_eq] using hlt, hiff⟩
      obtain ⟨hmask, hhm_lt, hHvyCls⟩ := hmaskEx
      -- Pair-avoidance pigeonhole for `W4` and `D4`
      have hW4_ex : ∃ f_pw4 < m, ∀ i (hi_m : i < m), i ≠ f_pw4 →
          ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
            (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179711 M.overhead.toNat 401 - 1),
            ¬ clsG i hi_m ∣ Q := by
        have hpair : ∀ x ∈ List.range m, ∀ y ∈ List.range m, x ≠ y →
            (∃ hx : x < m, ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
              (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179711 M.overhead.toNat 401 - 1), ¬ clsG x hx ∣ Q) ∨
            (∃ hy : y < m, ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
              (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179711 M.overhead.toNat 401 - 1), ¬ clsG y hy ∣ Q) := by
          intro x hx y hy hne
          have hxm := List.mem_range.mp hx; have hym := List.mem_range.mp hy
          have sx := clsSpec x hxm; have sy := clsSpec y hym
          have hcop := isRelPrime_of_not_associated sx.1 sy.1 (clsNotAssoc x hxm y hym hne)
          have hwx : 257441 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys x hxm).raw := by
            have := Nat.mul_le_mul_right 128721 sx.2.2.1; omega
          have hwy : 257441 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys y hym).raw := by
            have := Nat.mul_le_mul_right 128721 sy.2.2.1; omega
          rcases PairBanks.avoiding_W4 lo hi Crt (word M) (clsPhys x hxm) (clsPhys y hym)
            sx.1.irreducible sy.1.irreducible hcop (by omega) (by omega)
            (usesSeed_of_sd1 sx.2.2.2.2.1) (usesSeed_of_sd1 sy.2.2.2.2.1)
            (by omega) (by omega) (by omega) with h1 | h2
          · exact Or.inl ⟨hxm, h1⟩
          · exact Or.inr ⟨hym, h2⟩
        obtain ⟨f, hf, hrest⟩ := exists_atMostOne_fail (List.range m) (by simp; omega) _ hpair
        exact ⟨f, List.mem_range.mp hf, fun i hi_m hne => (hrest i (List.mem_range.mpr hi_m) hne).2⟩
      have hD4_ex : ∃ f_pd4 < m, ∀ i (hi_m : i < m), i ≠ f_pd4 →
          ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
            (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179711 M.overhead.toNat 555 - 1),
            ¬ clsG i hi_m ∣ Q := by
        have hpair : ∀ x ∈ List.range m, ∀ y ∈ List.range m, x ≠ y →
            (∃ hx : x < m, ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
              (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179711 M.overhead.toNat 555 - 1), ¬ clsG x hx ∣ Q) ∨
            (∃ hy : y < m, ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
              (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179711 M.overhead.toNat 555 - 1), ¬ clsG y hy ∣ Q) := by
          intro x hx y hy hne
          have hxm := List.mem_range.mp hx; have hym := List.mem_range.mp hy
          have sx := clsSpec x hxm; have sy := clsSpec y hym
          have hcop := isRelPrime_of_not_associated sx.1 sy.1 (clsNotAssoc x hxm y hym hne)
          have hwx : 257441 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys x hxm).raw := by
            have := Nat.mul_le_mul_right 128721 sx.2.2.1; omega
          have hwy : 257441 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys y hym).raw := by
            have := Nat.mul_le_mul_right 128721 sy.2.2.1; omega
          rcases PairBanks.avoiding_D4 lo hi Crt (word M) (clsPhys x hxm) (clsPhys y hym)
            sx.1.irreducible sy.1.irreducible hcop (by omega) (by omega)
            (usesSeed_of_sd1 sx.2.2.2.2.1) (usesSeed_of_sd1 sy.2.2.2.2.1)
            (by omega) (by omega) (by omega) with h1 | h2
          · exact Or.inl ⟨hxm, h1⟩
          · exact Or.inr ⟨hym, h2⟩
        obtain ⟨f, hf, hrest⟩ := exists_atMostOne_fail (List.range m) (by simp; omega) _ hpair
        exact ⟨f, List.mem_range.mp hf, fun i hi_m hne => (hrest i (List.mem_range.mpr hi_m) hne).2⟩
      obtain ⟨f_pw4, hfw_lt, hW4_of⟩ := hW4_ex
      obtain ⟨f_pd4, hfd_lt, hD4_of⟩ := hD4_ex
      unfold checkPartI2 at hpart_ok
      dsimp only at hpart_ok
      have h1 := List.all_eq_true.mp hpart_ok hmask (List.mem_range.mpr (by simpa [hpart_len] using hhm_lt))
      have h2 := List.all_eq_true.mp h1 f_pw4 (List.mem_range.mpr (by omega))
      have hchk := List.all_eq_true.mp h2 f_pd4 (List.mem_range.mpr (by omega))
      have hPiece_i : ∀ i (hi_m : i < m),
          ∃ b ∈ (partCandidates part hmask f_pw4 f_pd4)[i]'(by simp [partCandidates, hpart_len, hi_m]),
            Nonempty (NormalPiece F Crt (zeroSet F (clsG i hi_m)) b.f b.e b.v) := by
        intro i hi_m
        have hsp := clsSpec i hi_m
        obtain ⟨hsm1, hsm30⟩ := hsm_bds (part[i]'(by omega)) (List.getElem_mem (by omega))
        simp only [partCandidates, List.getElem_map, List.getElem_zip, List.getElem_range]
        by_cases hHvy : IsHeavy (clsG i hi_m)
        · have hih : (((hmask >>> i) &&& 1) == 1) = true := (hHvyCls i hi_m).mpr hHvy
          simp only [hih, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hpair : ((i != f_pw4) || (i != f_pd4)) = true
          · simp only [hpair, ↓reduceIte]
            have hmin : heavyMinOf (jetDegree (clsG i hi_m)) ≤ smaxMask (part[i]'(by omega)) (jetDegree (clsG i hi_m)) :=
              (heavyMinOf_le_seedDegree hsp.2.2.1 hsp.2.2.2.1 hHvy).trans (clsSmax i hi_m)
            obtain ⟨Ph⟩ := piece_of_heavy F Crt lo hi noPoleBlock residues hsp.1 hsp.2.1
              hsp.2.2.1 hsp.2.2.2.1 hHvy (31 - part[i]'(by omega)) (by omega) (by omega)
              (i != f_pw4) (i != f_pd4) (Bool.or_eq_true_iff.mp hpair)
              (by
                have h31p : 31 - (31 - part[i]'(by omega)) = part[i]'(by omega) := by omega
                rw [h31p]; exact clsSmax i hi_m)
              (clsAvoidsH i hi_m)
              (fun h => hW4_of i hi_m (bne_iff_ne.mp h))
              (fun h => hD4_of i hi_m (bne_iff_ne.mp h))
            let r := heavyLookup (31 - part[i]'(by omega)) (i != f_pw4) (i != f_pd4) (jetDegree (clsG i hi_m))
            refine ⟨⟨r.fee, r.eStop, r.vStop⟩, ?_, ⟨Ph⟩⟩
            refine List.mem_filterMap.mpr ⟨jetDegree (clsG i hi_m), ?_, by simp [hmin, r]⟩
            have : jetDegree (clsG i hi_m) = 2 ∨ jetDegree (clsG i hi_m) = 3 ∨ jetDegree (clsG i hi_m) = 4 ∨
                   jetDegree (clsG i hi_m) = 5 ∨ jetDegree (clsG i hi_m) = 6 ∨ jetDegree (clsG i hi_m) = 7 := by omega
            rcases this with h | h | h | h | h | h <;> simp [h]
          · simp only [hpair]
            obtain ⟨iv, hiv, hP⟩ := piece_of_heavyNoPair F Crt lo hi noPoleBlock residues (clsPhys i hi_m)
              hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2 hHvy
              (31 - part[i]'(by omega)) (by omega) (by omega)
              (by
                have h31p : 31 - (31 - part[i]'(by omega)) = part[i]'(by omega) := by omega
                rw [h31p]; exact clsSmax i hi_m)
              (clsAvoidsH i hi_m)
            exact ⟨⟨iv.fee, iv.eStop, iv.vStop⟩, List.mem_map.mpr ⟨iv, hiv, rfl⟩, hP⟩
        · have hih : (((hmask >>> i) &&& 1) == 1) = false := by
            cases h : (((hmask >>> i) &&& 1) == 1)
            · rfl
            · exact (hHvy ((hHvyCls i hi_m).mp h)).elim
          simp only [hih, Bool.not_false, ↓reduceIte]
          obtain ⟨Pl⟩ := piece_of_light F Crt lo hi noPoleBlock residues (clsPhys i hi_m)
            hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.2 hHvy
            (31 - part[i]'(by omega)) (by omega) (by omega) (i != f_pw4) (i != f_pd4)
            (clsAvoidsH i hi_m)
            (fun h => hW4_of i hi_m (bne_iff_ne.mp h))
            (fun h => hD4_of i hi_m (bne_iff_ne.mp h))
          exact ⟨⟨(lightLookup (31 - part[i]'(by omega)) (i != f_pw4) (i != f_pd4)).fee, 0, 0⟩,
            List.mem_singleton_self _, ⟨Pl⟩⟩
      let bOf : ∀ i, i < m → Box := fun i hi_m => Classical.choose (hPiece_i i hi_m)
      have hbSpec := fun i hi_m => Classical.choose_spec (hPiece_i i hi_m)
      let xs : List Box := (List.range m).attach.map (fun ⟨i, hi⟩ => bOf i (List.mem_range.mp hi))
      have hxlen : xs.length = m := by simp [xs]
      have hxs_get : ∀ i (hi_m : i < m), xs[i]'(by omega) = bOf i hi_m := fun i hi_m => by simp [xs]
      obtain ⟨pid, hpid_mem, hclose⟩ := exists_prof_of_checkOneCombo hchk xs
        (by simp [partCandidates, hpart_len, hxlen])
        (fun i h1 h2 => by
          have hi_m : i < m := by omega
          rw [hxs_get i hi_m]; exact (hbSpec i hi_m).1)
      obtain ⟨hpid_s, hallow⟩ := List.mem_filter.mp hpid_mem
      have hnotAll := List.all_eq_true.mp soundProfs_notC2 pid hpid_s
      simp only [decide_eq_true_eq] at hnotAll
      exact close_from_profCloses F Crt lo hi noPoleBlock noPoleProd residues rg m rfl part rfl
        hmask hhm_lt clsG sd hcanon0 hcanonP rfl hHvyCls xs hxlen
        (fun i hi_m => by rw [hxs_get i hi_m]; exact (hbSpec i hi_m).2)
        pid hnotAll hallow hclose

end
end Koala6972.Band2316.NearModel
