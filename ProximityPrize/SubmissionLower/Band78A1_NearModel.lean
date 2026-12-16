import ProximityPrize.SubmissionLower.After86
import ProximityPrize.SubmissionLower.Affine81
import ProximityPrize.SubmissionLower.Band78A1_Slots
import ProximityPrize.SubmissionLower.Resolve2407
import ProximityPrize.SubmissionLower.AllRuns2407
import ProximityPrize.SubmissionLower.Merge2407

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 26000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.NearModel
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL poleProduct)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open Koala6978.Band78.RescueCore (NormalPiece)
open Koala6978.Band78.CaseI2Core
open Koala6978.Band78A1.WideData (terminalShape)
open Koala6978.Band78A1.Affine81 (affineFeeOf affine_roots_k)
open Koala6978.Band78A1.Helper5 (helperBank helperCutoff helperSub)
open Koala6978.Band78A1.HelperForbid (forbidCutoff IsHeavy IsDeep)
open Koala6978.Band78A1.CaseI2Data (slotsMaskOf nonaffMask)
open Koala6980.Quick
open Koala6978.Band78A1.RescueTables
open Koala6978.Band78A1.ProfBridge (profOf count_of_fitsAnyBookS2_pid)
open Koala6978.Band78A1.Slots (HelperKind classifyHelper hkEx SlotData associated_jetAt_zero common_of_associated buildRows_general)
open scoped Classical BigOperators

-- 1. Canonical RGS partition + allPartitions completeness
def isRGS (r0 r1 r2 r3 r4 : Fin 6) : Bool :=
  Nat.ble r0.val 1 &&
  Nat.ble r1.val (r0.val + 1) &&
  Nat.ble r2.val (max r0.val r1.val + 1) &&
  Nat.ble r3.val (max r0.val (max r1.val r2.val) + 1) &&
  Nat.ble r4.val (max r0.val (max r1.val (max r2.val r3.val)) + 1)

def rgsCount (r0 r1 r2 r3 r4 : Fin 6) : ℕ :=
  max r0.val (max r1.val (max r2.val (max r3.val r4.val)))

def classMaskOf (r : Fin 5 → Fin 6) (c : ℕ) : ℕ :=
  (if (r 0).val == c then 1 else 0) +
  (if (r 1).val == c then 2 else 0) +
  (if (r 2).val == c then 4 else 0) +
  (if (r 3).val == c then 8 else 0) +
  (if (r 4).val == c then 16 else 0)

def rgsPart (r0 r1 r2 r3 r4 : Fin 6) : List ℕ :=
  let r : Fin 5 → Fin 6 := fun k => match k.val with | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | _ => r4
  (List.range (rgsCount r0 r1 r2 r3 r4)).map (fun i => classMaskOf r (i + 1))

private theorem rgs_all_in_allParts :
    (List.finRange 6).all (fun r0 =>
      (List.finRange 6).all (fun r1 =>
        (List.finRange 6).all (fun r2 =>
          (List.finRange 6).all (fun r3 =>
            (List.finRange 6).all (fun r4 =>
              if isRGS r0 r1 r2 r3 r4 && Nat.ble 1 (rgsCount r0 r1 r2 r3 r4) then
                allParts.contains (rgsPart r0 r1 r2 r3 r4)
              else true))))) = true := by decide +kernel

theorem rgs_mem_allParts (r0 r1 r2 r3 r4 : Fin 6) (h : isRGS r0 r1 r2 r3 r4 = true)
    (hm : 1 ≤ rgsCount r0 r1 r2 r3 r4) : rgsPart r0 r1 r2 r3 r4 ∈ allParts := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp rgs_all_in_allParts r0 (List.mem_finRange _)) r1 (List.mem_finRange _)) r2 (List.mem_finRange _)) r3 (List.mem_finRange _)) r4 (List.mem_finRange _)
  have hc : (isRGS r0 r1 r2 r3 r4 && Nat.ble 1 (rgsCount r0 r1 r2 r3 r4)) = true := by
    simp [h, Nat.ble_eq, hm]
  rw [ite_eq_left hc] at h1
  exact List.elem_iff.mp h1

private theorem allParts_sm_bounds :
    allParts.all (fun p => p.all (fun sm => Nat.ble 1 sm && Nat.ble sm 31)) = true := by decide +kernel

private theorem mkRGS5 (na : Fin 5 → Prop) (eqv : Fin 5 → Fin 5 → Prop)
    (hrefl : ∀ i, eqv i i) (hsym : ∀ i j, eqv i j → eqv j i)
    (htrans : ∀ i j k, eqv i j → eqv j k → eqv i k) :
    ∃ r : Fin 5 → Fin 6,
      isRGS (r 0) (r 1) (r 2) (r 3) (r 4) = true ∧
      (∀ k : Fin 5, (r k).val = 0 ↔ ¬ na k) ∧
      (∀ k₁ k₂ : Fin 5, na k₁ → na k₂ → (r k₁ = r k₂ ↔ eqv k₁ k₂)) := by
  let r0 : Fin 6 := if na 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  have hr0_le : r0.val ≤ 1 := by dsimp [r0]; split_ifs <;> simp
  let r1 : Fin 6 := if ¬ na 1 then ⟨0, by decide⟩ else if na 0 ∧ eqv 0 1 then r0 else ⟨r0.val + 1, by omega⟩
  have hr1_le : r1.val ≤ 2 := by dsimp [r1]; split_ifs <;> (try simp) <;> omega
  let m1 : ℕ := max r0.val r1.val
  have hm1_le : m1 ≤ 2 := by dsimp [m1]; omega
  let r2 : Fin 6 := if ¬ na 2 then ⟨0, by decide⟩ else if na 0 ∧ eqv 0 2 then r0 else if na 1 ∧ eqv 1 2 then r1 else ⟨m1 + 1, by omega⟩
  have hr2_le : r2.val ≤ 3 := by dsimp [r2]; split_ifs <;> (try simp) <;> omega
  let m2 : ℕ := max r0.val (max r1.val r2.val)
  have hm2_le : m2 ≤ 3 := by dsimp [m2]; omega
  let r3 : Fin 6 := if ¬ na 3 then ⟨0, by decide⟩ else if na 0 ∧ eqv 0 3 then r0 else if na 1 ∧ eqv 1 3 then r1 else if na 2 ∧ eqv 2 3 then r2 else ⟨m2 + 1, by omega⟩
  have hr3_le : r3.val ≤ 4 := by dsimp [r3]; split_ifs <;> (try simp) <;> omega
  let m3 : ℕ := max r0.val (max r1.val (max r2.val r3.val))
  have hm3_le : m3 ≤ 4 := by dsimp [m3]; omega
  let r4 : Fin 6 := if ¬ na 4 then ⟨0, by decide⟩ else if na 0 ∧ eqv 0 4 then r0 else if na 1 ∧ eqv 1 4 then r1 else if na 2 ∧ eqv 2 4 then r2 else if na 3 ∧ eqv 3 4 then r3 else ⟨m3 + 1, by omega⟩
  let r : Fin 5 → Fin 6 := fun k => match k.val with | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | _ => r4
  have hrgs : isRGS r0 r1 r2 r3 r4 = true := by
    unfold isRGS; simp only [Bool.and_eq_true, Nat.ble_eq]
    have h1 : r1.val ≤ r0.val + 1 := by dsimp [r1]; split_ifs <;> simp
    have h2 : r2.val ≤ max r0.val r1.val + 1 := by dsimp [r2, m1]; split_ifs <;> (try simp) <;> omega
    have h3 : r3.val ≤ max r0.val (max r1.val r2.val) + 1 := by dsimp [r3, m2]; split_ifs <;> (try simp) <;> omega
    have h4 : r4.val ≤ max r0.val (max r1.val (max r2.val r3.val)) + 1 := by dsimp [r4, m3]; split_ifs <;> (try simp) <;> omega
    exact ⟨⟨⟨⟨hr0_le, h1⟩, h2⟩, h3⟩, h4⟩
  have h0_pos : na 0 → 1 ≤ r0.val := fun h => by simp [r0, h]
  have h1_pos : na 1 → 1 ≤ r1.val := fun h => by
    dsimp [r1]; rw [ite_eq_right (not_not.mpr h)]
    by_cases h2 : na 0 ∧ eqv 0 1
    · rw [ite_eq_left h2]; exact h0_pos h2.1
    · rw [ite_eq_right h2]; exact Nat.succ_pos _
  have h2_pos : na 2 → 1 ≤ r2.val := fun h => by
    dsimp [r2]; rw [ite_eq_right (not_not.mpr h)]
    by_cases h2 : na 0 ∧ eqv 0 2
    · rw [ite_eq_left h2]; exact h0_pos h2.1
    · rw [ite_eq_right h2]; by_cases h3 : na 1 ∧ eqv 1 2
      · rw [ite_eq_left h3]; exact h1_pos h3.1
      · rw [ite_eq_right h3]; exact Nat.succ_pos _
  have h3_pos : na 3 → 1 ≤ r3.val := fun h => by
    dsimp [r3]; rw [ite_eq_right (not_not.mpr h)]
    by_cases h2 : na 0 ∧ eqv 0 3
    · rw [ite_eq_left h2]; exact h0_pos h2.1
    · rw [ite_eq_right h2]; by_cases h3 : na 1 ∧ eqv 1 3
      · rw [ite_eq_left h3]; exact h1_pos h3.1
      · rw [ite_eq_right h3]; by_cases h4 : na 2 ∧ eqv 2 3
        · rw [ite_eq_left h4]; exact h2_pos h4.1
        · rw [ite_eq_right h4]; exact Nat.succ_pos _
  have h4_pos : na 4 → 1 ≤ r4.val := fun h => by
    dsimp [r4]; rw [ite_eq_right (not_not.mpr h)]
    by_cases h2 : na 0 ∧ eqv 0 4
    · rw [ite_eq_left h2]; exact h0_pos h2.1
    · rw [ite_eq_right h2]; by_cases h3 : na 1 ∧ eqv 1 4
      · rw [ite_eq_left h3]; exact h1_pos h3.1
      · rw [ite_eq_right h3]; by_cases h4 : na 2 ∧ eqv 2 4
        · rw [ite_eq_left h4]; exact h2_pos h4.1
        · rw [ite_eq_right h4]; by_cases h5 : na 3 ∧ eqv 3 4
          · rw [ite_eq_left h5]; exact h3_pos h5.1
          · rw [ite_eq_right h5]; exact Nat.succ_pos _
  have hr0 : ∀ k : Fin 5, (r k).val = 0 ↔ ¬ na k := by
    intro k; fin_cases k
    · refine ⟨fun hz hna => by have := h0_pos hna; change r0.val = 0 at hz; omega, fun hna => by change r0.val = 0; simp [r0, show ¬ na 0 from hna]⟩
    · refine ⟨fun hz hna => by have := h1_pos hna; change r1.val = 0 at hz; omega, fun hna => by change r1.val = 0; simp [r1, show ¬ na 1 from hna]⟩
    · refine ⟨fun hz hna => by have := h2_pos hna; change r2.val = 0 at hz; omega, fun hna => by change r2.val = 0; simp [r2, show ¬ na 2 from hna]⟩
    · refine ⟨fun hz hna => by have := h3_pos hna; change r3.val = 0 at hz; omega, fun hna => by change r3.val = 0; simp [r3, show ¬ na 3 from hna]⟩
    · refine ⟨fun hz hna => by have := h4_pos hna; change r4.val = 0 at hz; omega, fun hna => by change r4.val = 0; simp [r4, show ¬ na 4 from hna]⟩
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
    · exact ⟨fun heq => htrans 1 0 2 (hsym 0 1 ((h01 ha0.1 h1).mp heq.symm)) ha0.2, fun has => ((h01 ha0.1 h1).mpr (htrans 0 2 1 ha0.2 (hsym 1 2 has))).symm⟩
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
    · exact ⟨fun heq => htrans 1 0 3 (hsym 0 1 ((h01 ha0.1 h1).mp heq.symm)) ha0.2, fun has => ((h01 ha0.1 h1).mpr (htrans 0 3 1 ha0.2 (hsym 1 3 has))).symm⟩
    · exact ⟨fun _ => ha1.2, fun _ => rfl⟩
    · exact ⟨fun heq => htrans 1 2 3 ((h12 h1 ha2.1).mp heq) ha2.2, fun has => (ha1 ⟨h1, has⟩).elim⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m2] at this; omega, fun has => (ha1 ⟨h1, has⟩).elim⟩
  have h23 : na 2 → na 3 → (r2 = r3 ↔ eqv 2 3) := by
    intro h2 h3; dsimp [r3]; rw [ite_eq_right (not_not.mpr h3)]; split_ifs with ha0 ha1 ha2
    · exact ⟨fun heq => htrans 2 0 3 (hsym 0 2 ((h02 ha0.1 h2).mp heq.symm)) ha0.2, fun has => ((h02 ha0.1 h2).mpr (htrans 0 3 2 ha0.2 (hsym 2 3 has))).symm⟩
    · exact ⟨fun heq => htrans 2 1 3 (hsym 1 2 ((h12 ha1.1 h2).mp heq.symm)) ha1.2, fun has => ((h12 ha1.1 h2).mpr (htrans 1 3 2 ha1.2 (hsym 2 3 has))).symm⟩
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
    · exact ⟨fun heq => htrans 1 0 4 (hsym 0 1 ((h01 ha0.1 h1).mp heq.symm)) ha0.2, fun has => ((h01 ha0.1 h1).mpr (htrans 0 4 1 ha0.2 (hsym 1 4 has))).symm⟩
    · exact ⟨fun _ => ha1.2, fun _ => rfl⟩
    · exact ⟨fun heq => htrans 1 2 4 ((h12 h1 ha2.1).mp heq) ha2.2, fun has => (ha1 ⟨h1, has⟩).elim⟩
    · exact ⟨fun heq => htrans 1 3 4 ((h13 h1 ha3.1).mp heq) ha3.2, fun has => (ha1 ⟨h1, has⟩).elim⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m3] at this; omega, fun has => (ha1 ⟨h1, has⟩).elim⟩
  have h24 : na 2 → na 4 → (r2 = r4 ↔ eqv 2 4) := by
    intro h2 h4; dsimp [r4]; rw [ite_eq_right (not_not.mpr h4)]; split_ifs with ha0 ha1 ha2 ha3
    · exact ⟨fun heq => htrans 2 0 4 (hsym 0 2 ((h02 ha0.1 h2).mp heq.symm)) ha0.2, fun has => ((h02 ha0.1 h2).mpr (htrans 0 4 2 ha0.2 (hsym 2 4 has))).symm⟩
    · exact ⟨fun heq => htrans 2 1 4 (hsym 1 2 ((h12 ha1.1 h2).mp heq.symm)) ha1.2, fun has => ((h12 ha1.1 h2).mpr (htrans 1 4 2 ha1.2 (hsym 2 4 has))).symm⟩
    · exact ⟨fun _ => ha2.2, fun _ => rfl⟩
    · exact ⟨fun heq => htrans 2 3 4 ((h23 h2 ha3.1).mp heq) ha3.2, fun has => (ha2 ⟨h2, has⟩).elim⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m3] at this; omega, fun has => (ha2 ⟨h2, has⟩).elim⟩
  have h34 : na 3 → na 4 → (r3 = r4 ↔ eqv 3 4) := by
    intro h3 h4; dsimp [r4]; rw [ite_eq_right (not_not.mpr h4)]; split_ifs with ha0 ha1 ha2 ha3
    · exact ⟨fun heq => htrans 3 0 4 (hsym 0 3 ((h03 ha0.1 h3).mp heq.symm)) ha0.2, fun has => ((h03 ha0.1 h3).mpr (htrans 0 4 3 ha0.2 (hsym 3 4 has))).symm⟩
    · exact ⟨fun heq => htrans 3 1 4 (hsym 1 3 ((h13 ha1.1 h3).mp heq.symm)) ha1.2, fun has => ((h13 ha1.1 h3).mpr (htrans 1 4 3 ha1.2 (hsym 3 4 has))).symm⟩
    · exact ⟨fun heq => htrans 3 2 4 (hsym 2 3 ((h23 ha2.1 h3).mp heq.symm)) ha2.2, fun has => ((h23 ha2.1 h3).mpr (htrans 2 4 3 ha2.2 (hsym 3 4 has))).symm⟩
    · exact ⟨fun _ => ha3.2, fun _ => rfl⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m3] at this; omega, fun has => (ha3 ⟨h3, has⟩).elim⟩
  refine ⟨r, hrgs, hr0, fun ⟨k1, hk1⟩ ⟨k2, hk2⟩ hna1 hna2 => ?_⟩
  interval_cases k1 <;> interval_cases k2
  · exact ⟨fun _ => hrefl 0, fun _ => rfl⟩
  · exact h01 hna1 hna2
  · exact h02 hna1 hna2
  · exact h03 hna1 hna2
  · exact h04 hna1 hna2
  · exact ⟨fun h => hsym 0 1 ((h01 hna2 hna1).mp h.symm), fun h => ((h01 hna2 hna1).mpr (hsym 1 0 h)).symm⟩
  · exact ⟨fun _ => hrefl 1, fun _ => rfl⟩
  · exact h12 hna1 hna2
  · exact h13 hna1 hna2
  · exact h14 hna1 hna2
  · exact ⟨fun h => hsym 0 2 ((h02 hna2 hna1).mp h.symm), fun h => ((h02 hna2 hna1).mpr (hsym 2 0 h)).symm⟩
  · exact ⟨fun h => hsym 1 2 ((h12 hna2 hna1).mp h.symm), fun h => ((h12 hna2 hna1).mpr (hsym 2 1 h)).symm⟩
  · exact ⟨fun _ => hrefl 2, fun _ => rfl⟩
  · exact h23 hna1 hna2
  · exact h24 hna1 hna2
  · exact ⟨fun h => hsym 0 3 ((h03 hna2 hna1).mp h.symm), fun h => ((h03 hna2 hna1).mpr (hsym 3 0 h)).symm⟩
  · exact ⟨fun h => hsym 1 3 ((h13 hna2 hna1).mp h.symm), fun h => ((h13 hna2 hna1).mpr (hsym 3 1 h)).symm⟩
  · exact ⟨fun h => hsym 2 3 ((h23 hna2 hna1).mp h.symm), fun h => ((h23 hna2 hna1).mpr (hsym 3 2 h)).symm⟩
  · exact ⟨fun _ => hrefl 3, fun _ => rfl⟩
  · exact h34 hna1 hna2
  · exact ⟨fun h => hsym 0 4 ((h04 hna2 hna1).mp h.symm), fun h => ((h04 hna2 hna1).mpr (hsym 4 0 h)).symm⟩
  · exact ⟨fun h => hsym 1 4 ((h14 hna2 hna1).mp h.symm), fun h => ((h14 hna2 hna1).mpr (hsym 4 1 h)).symm⟩
  · exact ⟨fun h => hsym 2 4 ((h24 hna2 hna1).mp h.symm), fun h => ((h24 hna2 hna1).mpr (hsym 4 2 h)).symm⟩
  · exact ⟨fun h => hsym 3 4 ((h34 hna2 hna1).mp h.symm), fun h => ((h34 hna2 hna1).mpr (hsym 4 3 h)).symm⟩
  · exact ⟨fun _ => hrefl 4, fun _ => rfl⟩

private theorem mkBitmask (m : ℕ) (P : ∀ i, i < m → Prop) :
    ∃ mask : ℕ, mask < 2 ^ m ∧ ∀ i (hi : i < m), (((mask >>> i) &&& 1) == 1) = true ↔ P i hi := by
  induction m with
  | zero => exact ⟨0, by decide, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨m0, hm0, hiff⟩ := ih (fun i hi => P i (Nat.lt_succ_of_lt hi))
    let bit : ℕ := if P n (Nat.lt_succ_self n) then 1 else 0
    refine ⟨m0 + bit * 2 ^ n, ?_, ?_⟩
    · have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      dsimp [bit]; split_ifs <;> omega
    · intro i hi
      by_cases hin : i = n
      · subst hin
        have hdiv : (m0 + bit * 2 ^ i) / 2 ^ i = bit := by
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hm0, Nat.zero_add]
        change (((m0 + bit * 2 ^ i) >>> i) &&& 1 == 1) = true ↔ _
        rw [Nat.shiftRight_eq_div_pow, hdiv]
        dsimp [bit]; split_ifs with hp <;> simp [hp]
      · have hlt : i < n := by omega
        have hpow : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hlt.le]
        have hdiv : (m0 + bit * 2 ^ n) / 2 ^ i = m0 / 2 ^ i + bit * 2 ^ (n - i) := by
          rw [hpow, show bit * (2 ^ i * 2 ^ (n - i)) = bit * 2 ^ (n - i) * 2 ^ i by ring, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
        have heven : (bit * 2 ^ (n - i)) % 2 = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
          rw [hk, Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
        have hand : ((m0 + bit * 2 ^ n) >>> i) &&& 1 = (m0 >>> i) &&& 1 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_one_is_mod, Nat.and_one_is_mod]; omega
        rw [hand]; exact hiff i hlt

private theorem testBit_false_of_ge {mask m j : ℕ} (hlt : mask < 2 ^ m) (hj : m ≤ j) :
    mask.testBit j = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hle : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
  rw [Nat.div_eq_of_lt (hlt.trans_le hle)]; rfl

private theorem testBit_eq_bit {mask i : ℕ} : mask.testBit i = (((mask >>> i) &&& 1) == 1) := by
  rw [Nat.testBit, Nat.one_and_eq_mod_two, Nat.and_one_is_mod]
  cases h : (mask >>> i) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (mask >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk; rfl

private theorem land_pow2_eq_zero_iff (x j : ℕ) :
    (x &&& (1 <<< j) == 0) = true ↔ ((x >>> j) &&& 1) = 0 := by
  simp only [beq_iff_eq, Nat.shiftLeft_eq, one_mul]
  constructor
  · intro h
    have ht : x.testBit j = false := by
      have h0 := congrArg (fun n => n.testBit j) h
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow_self, Bool.and_true] at h0; exact h0
    rw [testBit_eq_bit] at ht
    have hlt : ((x >>> j) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
    have hne : ((x >>> j) &&& 1) ≠ 1 := fun h1 => by rw [h1] at ht; cases ht
    omega
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
    by_cases hij : j = i
    · subst hij; simp only [beq_self_eq_true, Bool.and_true, testBit_eq_bit, h]; rfl
    · simp [hij]

private theorem affine_piece_of_mask {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2407 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2599)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (sd : SlotData Crt (word M)) (na0 km : ℕ)
    (hAff : ∀ k : Fin 5, (((na0 ||| km) >>> k.val) &&& 1) = 0 → ¬ (sd.hk k).isNonaff) :
    Nonempty (NormalPiece F Crt terminalShape
      (Γ.filter (fun γ => ∃ k : Fin 5, (((na0 ||| km) >>> k.val) &&& 1) = 0 ∧ jetAt (sd.canon k) (M.label γ) (F.scalar γ) = 0))
      (affFeeMask na0 km) 0 0) := by
  have oneSlot : ∀ k : Fin 5, Nonempty (NormalPiece F Crt terminalShape
      (Γ.filter (fun γ => (((na0 ||| km) >>> k.val) &&& 1) = 0 ∧ jetAt (sd.canon k) (M.label γ) (F.scalar γ) = 0))
      (if (((na0 ||| km) >>> k.val) &&& 1) = 0 then affineFeeOf k else 0) 0 0) := by
    intro k
    by_cases hk : (((na0 ||| km) >>> k.val) &&& 1) = 0
    · rw [ite_eq_left hk]
      have hna := hAff k hk
      have hc := sd.hcanon k
      cases h : sd.hk k with
      | unit _ =>
        rw [h] at hc; change sd.canon k = 1 at hc; rw [hc]
        have hemp : Γ.filter (fun γ => (((na0 ||| km) >>> k.val) &&& 1) = 0 ∧ jetAt (1 : Jet) (M.label γ) (F.scalar γ) = 0) = ∅ := by
          ext γ; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro _ _
          rw [← K1_14_2.eval_toJet]; simp
        rw [hemp]; exact ⟨(NormalPiece.empty F Crt terminalShape).mono Subset.rfl (Nat.zero_le _) le_rfl le_rfl⟩
      | aff G _ hprime hslope hjd1 hsdCap =>
        rw [h] at hc; change sd.canon k = G at hc; rw [hc]
        have hcard := affine_roots_k k F (filter_subset (fun γ => (((na0 ||| km) >>> k.val) &&& 1) = 0 ∧ jetAt G (M.label γ) (F.scalar γ) = 0) Γ) hi hprime hslope hjd1 (hsdCap.trans (by fin_cases k <;> decide))
          (fun γ hγ => (mem_filter.mp hγ).2.2)
        exact ⟨NormalPiece.ofCard F Crt terminalShape hcard⟩
      | nonaff _ _ _ _ _ _ _ _ _ _ => rw [h] at hna; exact (hna trivial).elim
    · rw [ite_eq_right hk]
      have hemp : Γ.filter (fun γ => (((na0 ||| km) >>> k.val) &&& 1) = 0 ∧ jetAt (sd.canon k) (M.label γ) (F.scalar γ) = 0) = ∅ := by
        ext γ; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro _ h0 _; exact hk h0
      rw [hemp]; exact ⟨NormalPiece.empty F Crt terminalShape⟩
  let P : ∀ k : Fin 5, NormalPiece F Crt terminalShape (Γ.filter (fun γ => (((na0 ||| km) >>> k.val) &&& 1) = 0 ∧ jetAt (sd.canon k) (M.label γ) (F.scalar γ) = 0)) (if (((na0 ||| km) >>> k.val) &&& 1) = 0 then affineFeeOf k else 0) 0 0 := fun k => Classical.choice (oneSlot k)
  -- Merge the 5 Fin-5 slots via NormalPiece.union
  have hU := ((((P 0).union (P 1)).union (P 2)).union (P 3)).union (P 4)
  have hfee : (if (((na0 ||| km) >>> (0 : Fin 5).val) &&& 1) = 0 then affineFeeOf 0 else 0) +
      (if (((na0 ||| km) >>> (1 : Fin 5).val) &&& 1) = 0 then affineFeeOf 1 else 0) +
      (if (((na0 ||| km) >>> (2 : Fin 5).val) &&& 1) = 0 then affineFeeOf 2 else 0) +
      (if (((na0 ||| km) >>> (3 : Fin 5).val) &&& 1) = 0 then affineFeeOf 3 else 0) +
      (if (((na0 ||| km) >>> (4 : Fin 5).val) &&& 1) = 0 then affineFeeOf 4 else 0) = affFeeMask na0 km := by
    unfold affFeeMask affineFeeOf
    have h0 := land_pow2_eq_zero_iff (na0 ||| km) 0
    have h1 := land_pow2_eq_zero_iff (na0 ||| km) 1
    have h2 := land_pow2_eq_zero_iff (na0 ||| km) 2
    have h3 := land_pow2_eq_zero_iff (na0 ||| km) 3
    have h4 := land_pow2_eq_zero_iff (na0 ||| km) 4
    change ((na0 ||| km) &&& 1 == 0) = true ↔ _ at h0
    change ((na0 ||| km) &&& 2 == 0) = true ↔ _ at h1
    change ((na0 ||| km) &&& 4 == 0) = true ↔ _ at h2
    change ((na0 ||| km) &&& 8 == 0) = true ↔ _ at h3
    change ((na0 ||| km) &&& 16 == 0) = true ↔ _ at h4
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl, h0, h1, h2, h3, h4]
  have hset : Γ.filter (fun γ => ∃ k : Fin 5, (((na0 ||| km) >>> k.val) &&& 1) = 0 ∧ jetAt (sd.canon k) (M.label γ) (F.scalar γ) = 0) ⊆
      ((((Γ.filter (fun γ => (((na0 ||| km) >>> 0) &&& 1) = 0 ∧ jetAt (sd.canon 0) (M.label γ) (F.scalar γ) = 0) ∪
          Γ.filter (fun γ => (((na0 ||| km) >>> 1) &&& 1) = 0 ∧ jetAt (sd.canon 1) (M.label γ) (F.scalar γ) = 0)) ∪
          Γ.filter (fun γ => (((na0 ||| km) >>> 2) &&& 1) = 0 ∧ jetAt (sd.canon 2) (M.label γ) (F.scalar γ) = 0)) ∪
          Γ.filter (fun γ => (((na0 ||| km) >>> 3) &&& 1) = 0 ∧ jetAt (sd.canon 3) (M.label γ) (F.scalar γ) = 0)) ∪
          Γ.filter (fun γ => (((na0 ||| km) >>> 4) &&& 1) = 0 ∧ jetAt (sd.canon 4) (M.label γ) (F.scalar γ) = 0)) := by
    intro γ hγ; obtain ⟨hΓ, ⟨k, hk, hz⟩⟩ := mem_filter.mp hγ
    fin_cases k
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hΓ, hk, hz⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hΓ, hk, hz⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hΓ, hk, hz⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hΓ, hk, hz⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hΓ, hk, hz⟩)
  exact ⟨hU.mono hset (le_of_eq hfee) (by decide) (by decide)⟩

private theorem classMask5_bit (b0 b1 b2 b3 b4 : Bool) (k : Fin 5) :
    ((((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0)) >>> k.val) &&& 1 = 1) ↔
    (match k.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4) = true := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> fin_cases k <;> decide

private theorem rgs_has_class (r0 r1 r2 r3 r4 : Fin 6) (h : isRGS r0 r1 r2 r3 r4 = true)
    (c : ℕ) (hc1 : 1 ≤ c) (hcm : c ≤ rgsCount r0 r1 r2 r3 r4) :
    r0.val = c ∨ r1.val = c ∨ r2.val = c ∨ r3.val = c ∨ r4.val = c := by
  unfold isRGS at h; unfold rgsCount at hcm
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  omega

private theorem bit31_comp_zero (a : ℕ) (ha : a ≤ 31) (s : Fin 5)
    (hbit : (((31 - a) >>> s.val) &&& 1) = 1) : ((a >>> s.val) &&& 1) = 0 := by
  have hall : (List.range 32).all (fun a => (List.finRange 5).all (fun s =>
    !(((31 - a) >>> s.val &&& 1) == 1) || ((a >>> s.val &&& 1) == 0))) = true := by decide +kernel
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall a (List.mem_range.mpr (by omega))) s (List.mem_finRange _)
  simp only [hbit, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
  exact h1

private theorem forbidCutoff_le_100 (k : Fin 5) (a : ℕ) (ha2 : 2 ≤ a) (ha7 : a ≤ 7) :
    forbidCutoff k a ≤ 100 := by
  fin_cases k <;> interval_cases a <;> decide

private theorem profKillMask_le_2 (pid : ProfId) : profKillMask pid ≤ 2 := by
  cases pid <;> decide

private theorem km_testBit_false (km : ℕ) (hkm : km ≤ 2) (s : Fin 5)
    (hkeep : (((31 - km) >>> s.val) &&& 1 = 1)) : km.testBit s.val = false := by
  revert hkeep; interval_cases km <;> fin_cases s <;> decide

private theorem rgsPart_getElem (r : Fin 5 → Fin 6) (i : ℕ) (hi : i < (rgsPart (r 0) (r 1) (r 2) (r 3) (r 4)).length) :
    (rgsPart (r 0) (r 1) (r 2) (r 3) (r 4))[i]'hi = classMaskOf r (i + 1) := by
  simp only [rgsPart, List.getElem_map, List.getElem_range]
  congr 1; funext k; fin_cases k <;> rfl

private theorem testBit_eq_true_iff (x i : ℕ) : x.testBit i = true ↔ ((x >>> i) &&& 1) = 1 := by
  rw [testBit_eq_bit, beq_iff_eq]

private theorem lor_bit_iff (a b i : ℕ) :
    (((a ||| b) >>> i) &&& 1 = 1) ↔ (((a >>> i) &&& 1 = 1) ∨ ((b >>> i) &&& 1 = 1)) := by
  rw [← testBit_eq_true_iff, ← testBit_eq_true_iff, ← testBit_eq_true_iff, Nat.testBit_lor, Bool.or_eq_true]

private theorem bit_le_of_and {a b : ℕ} (hab : (a &&& b) = a) (i : ℕ) (h : ((a >>> i) &&& 1) = 1) :
    ((b >>> i) &&& 1) = 1 := by
  rw [← testBit_eq_true_iff] at h ⊢
  rw [← hab, Nat.testBit_and, Bool.and_eq_true] at h
  exact h.2

private theorem foldl_lor_bit (l : List ℕ) (acc i : ℕ) :
    (((l.foldl Nat.lor acc) >>> i) &&& 1 = 1) ↔ (((acc >>> i) &&& 1 = 1) ∨ ∃ x ∈ l, ((x >>> i) &&& 1 = 1)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    change (((acc ||| x) >>> i) &&& 1 = 1) ∨ _ ↔ _
    rw [lor_bit_iff]
    constructor
    · rintro ((ha | hx) | ⟨y, hy, hby⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨x, Or.inl rfl, hx⟩
      · exact Or.inr ⟨y, Or.inr hy, hby⟩
    · rintro (ha | ⟨y, (rfl | hy), hby⟩)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr hby)
      · exact Or.inr ⟨y, hy, hby⟩

private theorem foldl_slots_bit (mask : ℕ) (l : List (ℕ × ℕ)) (acc i : ℕ) :
    (((l.foldl (fun a (x : ℕ × ℕ) => if Nat.beq (Nat.land (Nat.shiftRight mask x.2) 1) 1 then Nat.lor a x.1 else a) acc) >>> i) &&& 1 = 1) ↔
    (((acc >>> i) &&& 1 = 1) ∨ ∃ x ∈ l, Nat.beq (Nat.land (Nat.shiftRight mask x.2) 1) 1 = true ∧ ((x.1 >>> i) &&& 1 = 1)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hb : Nat.beq (Nat.land (Nat.shiftRight mask x.2) 1) 1 = true
    · rw [ite_eq_left hb]
      change (((acc ||| x.1) >>> i) &&& 1 = 1) ∨ _ ↔ _
      rw [lor_bit_iff]
      constructor
      · rintro ((ha | hx) | ⟨y, hy, h1, h2⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨x, Or.inl rfl, hb, hx⟩
        · exact Or.inr ⟨y, Or.inr hy, h1, h2⟩
      · rintro (ha | ⟨y, (rfl | hy), h1, h2⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨y, hy, h1, h2⟩
    · rw [ite_eq_right hb]
      constructor
      · rintro (ha | ⟨y, hy, h1, h2⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨y, Or.inr hy, h1, h2⟩
      · rintro (ha | ⟨y, (rfl | hy), h1, h2⟩)
        · exact Or.inl ha
        · exact (hb h1).elim
        · exact Or.inr ⟨y, hy, h1, h2⟩

private theorem jetDegree_of_associated {G₁ G₂ : Jet} (h1 : G₁ ≠ 0) (ha : Associated G₁ G₂) :
    jetDegree G₂ = jetDegree G₁ := by
  obtain ⟨u, rfl⟩ := ha
  rw [K1_14_2_2_2_1.jetDegree_mul h1 u.ne_zero]
  have h1u := K1_14_2_2_2_1.jetDegree_mul u.ne_zero u⁻¹.ne_zero
  have hu1 : (↑u : Jet) * (↑u⁻¹ : Jet) = 1 := by simp
  rw [hu1] at h1u
  have hdeg1 : jetDegree (1 : Jet) = 0 :=
    Nat.le_zero.mp ((K1_14_2_2_2_1.jetDegree_le 1 0).2 fun j i hij => by
      rw [Polynomial.coeff_one] at hij
      split_ifs at hij with hj
      · subst hj; rw [Polynomial.coeff_one] at hij; split_ifs at hij with hi
        · subst hi; decide
        · exact (hij rfl).elim
      · rw [Polynomial.coeff_zero] at hij; exact (hij rfl).elim)
  omega


private theorem raw_eq {h : ℕ} {D : PoleData h} {Crt : CRTLift D}
    {G H : Jet} (he : H = G) (z : HelperPhysicalModel.Model Crt H) :
    (he ▸ z : HelperPhysicalModel.Model Crt G).raw = z.raw := by
  cases he
  rfl

private theorem branch1_ok :
    let (pc, dc, wc, oC, sC) := profParams .p_0_0_0_0_0
    fitsAnyBookS2 Koala6978.Band78A1.RescueSpecs.booksS2 pc dc wc oC sC (affFeeMask 0 0) 0 0 = true :=
  by decide +kernel

private theorem pay_fast (sm : ℕ) (pid : ProfId) (box : Box)
    (ok : fits (mkFastProf sm pid) box Koala6978.Band78A1.CaseI2Data.booksS2 = true) :
    let (pc,dc,wc,oC,sC) := profParams pid
    fitsAnyBookS2 Koala6978.Band78A1.RescueSpecs.booksS2 pc dc wc oC sC
      ((mkFastProf sm pid).affFee + box.f) box.e box.v = true := by
  have eq : Koala6978.Band78A1.CaseI2Data.booksS2 = Koala6978.Band78A1.RescueSpecs.booksS2 :=
    by decide +kernel
  rw [eq] at ok
  exact ok

theorem count {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo82 : 2407 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2599)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    Γ.card ≤ 274758700000000000 := by
  have lo81 : 2407 ≤ M.overhead.toNat := by omega
  have lo : 2407 ≤ M.overhead.toNat := by omega
  -- Step 1: Classify all 5 helper banks and construct canonical RGS partition
  let hk : ∀ k : Fin 5, HelperKind Crt (word M) k := fun k => classifyHelper (by omega) hi Crt (word M) k
  obtain ⟨r, hrgs, hr0, hassoc⟩ := mkRGS5 (fun k => (hk k).isNonaff)
    (fun k1 k2 => Associated (hkEx (hk k1)) (hkEx (hk k2)))
    (fun _ => Associated.refl _) (fun _ _ h => h.symm) (fun _ _ _ h1 h2 => h1.trans h2)
  let m : ℕ := rgsCount (r 0) (r 1) (r 2) (r 3) (r 4)
  let part : List ℕ := rgsPart (r 0) (r 1) (r 2) (r 3) (r 4)
  have hpart_len : part.length = m := by simp [part, rgsPart, m]
  have hr_le_m : ∀ k : Fin 5, (r k).val ≤ m := fun k => by
    dsimp [m, rgsCount]; fin_cases k
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  -- Pick canonical representative slot for each class c ∈ 1..m
  have hcls_ex : ∀ c, 1 ≤ c → c ≤ m → ∃ k : Fin 5, (r k).val = c := by
    intro c hc1 hcm
    rcases rgs_has_class (r 0) (r 1) (r 2) (r 3) (r 4) hrgs c hc1 hcm with h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  let repSlot : ∀ i, i < m → Fin 5 := fun i hi_m => Classical.choose (hcls_ex (i + 1) (by omega) (by omega))
  have hrep_r : ∀ i (hi_m : i < m), (r (repSlot i hi_m)).val = i + 1 := fun i hi_m => Classical.choose_spec (hcls_ex (i + 1) (by omega) (by omega))
  have hrep_na : ∀ i (hi_m : i < m), (hk (repSlot i hi_m)).isNonaff := fun i hi_m => by
    by_contra hno; have := (hr0 (repSlot i hi_m)).mpr hno; have := hrep_r i hi_m; omega
  let clsG : ∀ i, i < m → Jet := fun i hi_m => hkEx (hk (repSlot i hi_m))
  -- Canonical SlotData replacing every non-affine slot with its class representative clsG!
  let canon : Fin 5 → Jet := fun k =>
    if hk0 : (r k).val = 0 then hkEx (hk k)
    else clsG ((r k).val - 1) (by have := hr_le_m k; omega)
  have hcanon_assoc : ∀ k : Fin 5, (hk k).isNonaff → Associated (hkEx (hk k)) (canon k) := by
    intro k hna
    have hnz : (r k).val ≠ 0 := fun hz => (hr0 k).mp hz hna
    dsimp [canon]; rw [dite_eq_right hnz]
    have hlt : (r k).val - 1 < m := by have := hr_le_m k; omega
    exact (hassoc k (repSlot ((r k).val - 1) hlt) hna (hrep_na _ hlt)).mp (Fin.ext (by rw [hrep_r ((r k).val - 1) hlt]; omega))
  have hcanon_prop : ∀ k : Fin 5, (hk k).CanonProp (canon k) := by
    intro k
    cases h : hk k with
    | unit _ =>
      have hz : (r k).val = 0 := (hr0 k).mpr (by rw [h]; exact id)
      dsimp [canon]; rw [dite_eq_left hz, h]; rfl
    | aff G _ _ _ _ _ =>
      have hz : (r k).val = 0 := (hr0 k).mpr (by rw [h]; exact id)
      dsimp [canon]; rw [dite_eq_left hz, h]; rfl
    | nonaff G _ com _ _ _ _ _ _ _ =>
      have hna : (hk k).isNonaff := by rw [h]; trivial
      have ha := hcanon_assoc k hna
      rw [h] at ha
      exact common_of_associated ha com
  have hcanon_spec : ∀ k : Fin 5, (hk k).isNonaff →
      ∃ (phys : HelperPhysicalModel.Model Crt (canon k)),
        Prime (canon k) ∧ (canon k).natDegree = 1 ∧
        2 ≤ jetDegree (canon k) ∧ jetDegree (canon k) ≤ 7 ∧
        1 ≤ seedDegree (canon k) ∧ seedDegree (canon k) < forbidCutoff k (jetDegree (canon k)) ∧
        jetDegree (canon k) * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
    intro k hna
    have hcom := hcanon_prop k
    cases h : hk k with
    | unit _ => rw [h] at hna; exact False.elim hna
    | aff _ _ _ _ _ _ => rw [h] at hna; exact False.elim hna
    | nonaff G _ _ hpr _ hjd2_G _ _ _ _ =>
      rw [h] at hcom
      have hcaps := Helper5.helper_rect_common_caps k Crt (word M) lo hi hcom.1 hcom.2.2.1 hcom.2.1 hcom.2.2.2
      have hprime : Prime (canon k) := Prefix6969MiddleTransfer.prime_of_irred hcom.1
      let phys : HelperPhysicalModel.Model Crt (canon k) :=
        Classical.choice (HelperPhysicalModel.exists_model Crt hcom.1 hcom.2.1)
      have hraw : 0 < 131071 - M.overhead.toNat := by omega
      have hlower := HelperWeightCap.weight_lower phys hcom.1.ne_zero (131071 - M.overhead.toNat) hraw
      have hwtConst : jetDegree (canon k) * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
        rw [hcaps.1] at hlower
        have hend : 128452 ≤ 131071 - M.overhead.toNat := by omega
        have hm := Nat.mul_le_mul_left (jetDegree (canon k)) hend
        have hlower' : jetDegree (canon k) * (131071 - M.overhead.toNat) ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw + 1 := by
          rw [Nat.mul_comm]; exact hlower
        exact (Nat.sub_le_sub_right hm 1).trans (Nat.sub_le_of_le_add hlower')
      have hjd2 : 2 ≤ jetDegree (canon k) := by
        have ha := hcanon_assoc k (by rw [h]; trivial); rw [h] at ha
        have hjd_eq := jetDegree_of_associated hpr.ne_zero ha
        omega
      have hsdLt := HelperForbid.forbid_helper lo hi Crt (word M) phys k hcom hjd2 hcaps.2.2.1 hwtConst
      exact ⟨phys, hprime, hcaps.1, hjd2, hcaps.2.2.1, hcaps.2.2.2, hsdLt, hwtConst⟩
  let sd : SlotData Crt (word M) := ⟨hk, canon, hcanon_prop, hcanon_spec⟩
  have hpart_bit : ∀ i (hi_m : i < m) (k : Fin 5), (((part[i]'(by omega)) >>> k.val) &&& 1 = 1) ↔ (r k).val = i + 1 := by
    intro i hi_m k
    have hget : part[i]'(by omega) = classMaskOf r (i + 1) := rgsPart_getElem r i (hpart_len ▸ hi_m)
    rw [hget]; unfold classMaskOf
    rw [classMask5_bit ((r 0).val == i + 1) ((r 1).val == i + 1) ((r 2).val == i + 1) ((r 3).val == i + 1) ((r 4).val == i + 1) k]
    fin_cases k <;> simp [beq_iff_eq]
  have hcanon_eq_cls : ∀ i (hi_m : i < m) (k : Fin 5), (r k).val = i + 1 → sd.canon k = clsG i hi_m := by
    intro i hi_m k hrk
    dsimp [sd, canon]; rw [dite_eq_right (by omega)]
    have : (r k).val - 1 = i := by omega
    simp [this]
  have hcls_na_bit : ∀ k : Fin 5, (((nonaffMask part >>> k.val) &&& 1) = 1) ↔ (sd.hk k).isNonaff := by
    intro k
    unfold nonaffMask; rw [foldl_lor_bit]
    simp only [Nat.zero_shiftRight, Nat.zero_and, zero_ne_one, false_or]
    constructor
    · rintro ⟨x, hx, hbit⟩
      obtain ⟨i, hi_p, rfl⟩ := List.getElem_of_mem hx
      have hi_m : i < m := by omega
      have hrk := (hpart_bit i hi_m k).mp hbit
      by_contra hno; have := (hr0 k).mpr hno; omega
    · intro hna
      have hnz : (r k).val ≠ 0 := fun hz => (hr0 k).mp hz hna
      have hi_m : (r k).val - 1 < m := by have := hr_le_m k; omega
      refine ⟨part[(r k).val - 1]'(by omega), List.getElem_mem _, (hpart_bit _ hi_m k).mpr (by omega)⟩
  -- Class specifications + avoidance of all helpers outside part[i]
  have hclsSpec_all : ∀ i (hi_m : i < m),
      ∃ (phys : HelperPhysicalModel.Model Crt (clsG i hi_m)),
        Prime (clsG i hi_m) ∧ (clsG i hi_m).natDegree = 1 ∧
        2 ≤ jetDegree (clsG i hi_m) ∧ jetDegree (clsG i hi_m) ≤ 7 ∧
        1 ≤ seedDegree (clsG i hi_m) ∧
        seedDegree (clsG i hi_m) ≤ smaxMask (part[i]'(by omega)) (jetDegree (clsG i hi_m)) ∧
        jetDegree (clsG i hi_m) * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
    intro i hi_m
    have hrep_eq : sd.canon (repSlot i hi_m) = clsG i hi_m := hcanon_eq_cls i hi_m _ (hrep_r i hi_m)
    have hspec_rep := sd.nonaffSpec (repSlot i hi_m) (hrep_na i hi_m)
    rw [hrep_eq] at hspec_rep
    obtain ⟨phys, hpr, hsl, hj2, hj7, hs1, _, hwt⟩ := hspec_rep
    refine ⟨phys, hpr, hsl, hj2, hj7, hs1, ?_, hwt⟩
    have hlt_k : ∀ k : Fin 5, (((part[i]'(by omega)) >>> k.val) &&& 1 = 1) → seedDegree (clsG i hi_m) ≤ forbidCutoff k (jetDegree (clsG i hi_m)) - 1 := by
      intro k hbit
      have hrk := (hpart_bit i hi_m k).mp hbit
      have hna_k : (sd.hk k).isNonaff := by by_contra hno; have := (hr0 k).mpr hno; omega
      obtain ⟨_, _, _, _, _, _, hsdLt, _⟩ := sd.nonaffSpec k hna_k
      rw [hcanon_eq_cls i hi_m k hrk] at hsdLt; omega
    unfold smaxMask
    have hbound : ∀ k : Fin 5, seedDegree (clsG i hi_m) ≤ (if ((part[i]'(by omega)) &&& (1 <<< k.val)) != 0 then forbidCutoff k (jetDegree (clsG i hi_m)) - 1 else 100) := by
      intro k
      by_cases hb : (((part[i]'(by omega)) &&& (1 <<< k.val)) != 0) = true
      · rw [ite_eq_left hb]
        apply hlt_k k
        have hne0 : ((part[i]'(by omega)) &&& (1 <<< k.val)) ≠ 0 := by simpa using hb
        have hnz_b : (((part[i]'(by omega)) >>> k.val) &&& 1) ≠ 0 := fun h0 => hne0 (beq_iff_eq.mp ((land_pow2_eq_zero_iff (part[i]'(by omega)) k.val).mpr h0))
        have hlt2 : (((part[i]'(by omega)) >>> k.val) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
        omega
      · rw [ite_eq_right hb]
        have hlt0 := hlt_k (repSlot i hi_m) ((hpart_bit i hi_m _).mpr (hrep_r i hi_m))
        have hfc : forbidCutoff (repSlot i hi_m) (jetDegree (clsG i hi_m)) ≤ 100 := forbidCutoff_le_100 (repSlot i hi_m) (jetDegree (clsG i hi_m)) hj2 hj7
        omega
    have b0 := hbound 0; have b1 := hbound 1; have b2 := hbound 2; have b3 := hbound 3; have b4 := hbound 4
    exact le_min b0 (le_min b1 (le_min b2 (le_min b3 b4)))
  let clsPhys : ∀ i (hi_m : i < m), HelperPhysicalModel.Model Crt (clsG i hi_m) := fun i hi_m => Classical.choose (hclsSpec_all i hi_m)
  have clsSpec := fun i hi_m => Classical.choose_spec (hclsSpec_all i hi_m)
  have clsNotAssoc : ∀ i (hi_m : i < m) j (hj_m : j < m), i ≠ j → ¬ Associated (clsG i hi_m) (clsG j hj_m) := by
    intro i hi_m j hj_m hne hass
    have heq := (hassoc (repSlot i hi_m) (repSlot j hj_m) (hrep_na i hi_m) (hrep_na j hj_m)).mpr hass
    have h1 := hrep_r i hi_m; have h2 := hrep_r j hj_m
    have := congrArg Fin.val heq; omega
  by_cases hm0 : m = 0
  · -- BRANCH 1: all 5 helper banks are unit or affine!
    have hAllAff : ∀ k : Fin 5, ¬ (sd.hk k).isNonaff := fun k => by
      have := hr_le_m k; exact (hr0 k).mp (by omega)
    obtain ⟨R, hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd .p_0_0_0_0_0
      (fun k h => by fin_cases k <;> simp [profNaMask] at h)
      (fun k h => by fin_cases k <;> simp [profHvyMask] at h)
      (fun k h => by fin_cases k <;> simp [profDpMask] at h)
    obtain ⟨Paff⟩ := affine_piece_of_mask F Crt lo hi noPoleBlock residues sd 0 0 (fun k _ => hAllAff k)
    have hsub : Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0) ⊆
        Γ.filter (fun γ => ∃ k : Fin 5, (((0 ||| 0) >>> k.val) &&& 1) = 0 ∧ jetAt (sd.canon k) (M.label γ) (F.scalar γ) = 0) := by
      intro γ hγ; obtain ⟨hΓ, ⟨k, hk0⟩⟩ := mem_filter.mp hγ
      obtain ⟨k', _, heq⟩ := hR k; rw [heq] at hk0
      exact mem_filter.mpr ⟨hΓ, ⟨k', by simp, hk0⟩⟩
    exact count_of_fitsAnyBookS2_pid .p_0_0_0_0_0 R lo81 hi noPoleBlock noPoleProd residues (Paff.mono hsub le_rfl le_rfl le_rfl) branch1_ok

  · have hm : 1 ≤ m := by omega
    have hpart_mem : part ∈ allParts := rgs_mem_allParts (r 0) (r 1) (r 2) (r 3) (r 4) hrgs hm
    have hsm_bds : ∀ sm ∈ part, 1 ≤ sm ∧ sm ≤ 31 := fun sm hsm => by
      have h := List.all_eq_true.mp (List.all_eq_true.mp allParts_sm_bounds part hpart_mem) sm hsm
      simpa only [Bool.and_eq_true, Nat.ble_eq] using h
    obtain ⟨hmask, hhm_lt, hHvyCls⟩ := mkBitmask m (fun i hi => IsHeavy (jetDegree (clsG i hi)) (seedDegree (clsG i hi)))
    obtain ⟨dmask, hdm_lt, hDpCls⟩ := mkBitmask m (fun i hi => IsDeep (jetDegree (clsG i hi)) (seedDegree (clsG i hi)))
    have hsub_dh : (dmask &&& hmask) = dmask := by
      apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
      by_cases hj : j < m
      · cases hd : dmask.testBit j
        · simp
        · have hdj : IsDeep (jetDegree (clsG j hj)) (seedDegree (clsG j hj)) := (hDpCls j hj).mp (by rwa [← testBit_eq_bit])
          have hhj : IsHeavy (jetDegree (clsG j hj)) (seedDegree (clsG j hj)) := by unfold IsDeep at hdj; unfold IsHeavy; omega
          have hh : hmask.testBit j = true := by rw [testBit_eq_bit]; exact (hHvyCls j hj).mpr hhj
          simp [hh]
      · have hd0 := testBit_false_of_ge hdm_lt (Nat.le_of_not_lt hj); simp [hd0]

    let G := fun i => if hi : i < m then clsG i hi else 0
    have hclsAt : ∀ i (hi : i < m), G i = clsG i hi := by
      intro i hi; exact dite_eq_left hi
    let model : ∀ i, i < part.length → HelperPhysicalModel.Model Crt (G i) := fun i hp =>
      (hclsAt i (by omega)).symm ▸ clsPhys i (by omega)
    have model_eq : ∀ i (hp : i < part.length), (model i hp).raw = (clsPhys i (by omega)).raw := by
      intro i hp
      exact raw_eq (hclsAt i (by omega)).symm (clsPhys i (by omega))
    have hmsp : ∀ i (hp : i < part.length),
        Prime (G i) ∧ (G i).natDegree = 1 ∧
        2 ≤ jetDegree (G i) ∧ jetDegree (G i) ≤ 7 ∧ 1 ≤ seedDegree (G i) ∧
        seedDegree (G i) ≤ smaxMask (part[i]'hp) (jetDegree (G i)) ∧
        jetDegree (G i) * 128452 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat)
          (131071 - M.overhead.toNat - 1) (model i hp).raw := by
      intro i hp
      rw [model_eq i hp,hclsAt i (by omega)]
      exact clsSpec i (by omega)
    obtain ⟨plan,hallo,hlen,fit,pieces⟩ :=
      resolve F Crt lo hi noPoleBlock residues part hmask dmask (all_solved _ hpart_mem)
        (by rwa [hpart_len]) (by rwa [hpart_len]) hsub_dh hsm_bds G model hmsp
        (fun i hp j hq ne => by
          rw [hclsAt i (by omega),hclsAt j (by omega)]
          exact clsNotAssoc i (by omega) j (by omega) ne)
        (fun i hp => by rw [hclsAt i (by omega),testBit_eq_bit]; exact (hHvyCls i (by omega)).symm)
        (fun i hp => by rw [hclsAt i (by omega),testBit_eq_bit]; exact (hDpCls i (by omega)).symm)
    let sm := nonaffMask part
    let pid := plan.who
    change profAllowedFor sm (slotsMaskOf part hmask) (slotsMaskOf part dmask) pid = true at hallo
    unfold profAllowedFor at hallo; simp only [Bool.and_eq_true, beq_iff_eq] at hallo
    have hslots_bit : ∀ (mask : ℕ) (k : Fin 5), ((slotsMaskOf part mask >>> k.val) &&& 1 = 1) ↔
        ∃ i, i < m ∧ (r k).val = i + 1 ∧ (((mask >>> i) &&& 1) == 1) = true := by
      intro mask k
      unfold slotsMaskOf; rw [foldl_slots_bit]
      simp only [Nat.zero_shiftRight, Nat.zero_and, zero_ne_one, false_or]
      constructor
      · rintro ⟨⟨x, i⟩, hmem_z, hb, hbit⟩
        obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem_z
        have hjm : j < m := by simp [hpart_len] at hj; omega
        have hi_eq : i = j := by have := congrArg Prod.snd heq; simpa using this.symm
        have hx_eq : x = part[j]'(by omega) := by have := congrArg Prod.fst heq; simpa using this.symm
        rw [hi_eq] at hb; rw [hx_eq] at hbit
        exact ⟨j, hjm, (hpart_bit j hjm k).mp hbit, hb⟩
      · rintro ⟨i, hi_m, hrk, hb⟩
        refine ⟨(part[i]'(by omega), i), ?_, hb, (hpart_bit i hi_m k).mpr hrk⟩
        have hj : i < (part.zip (List.range part.length)).length := by simp [hpart_len, hi_m]
        have hget : (part.zip (List.range part.length))[i]'hj = (part[i]'(by omega), i) := by simp
        rw [← hget]; exact List.getElem_mem hj
    obtain ⟨R, hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd pid
      (fun k hk => (hcls_na_bit k).mp (bit_le_of_and hallo.1.1 k.val hk))
      (fun k hk => by
        obtain ⟨i, hi_m, hrk, hb⟩ := (hslots_bit hmask k).mp (bit_le_of_and hallo.1.2 k.val hk)
        have hna : (sd.hk k).isNonaff := by by_contra hno; have := (hr0 k).mpr hno; omega
        rw [hcanon_eq_cls i hi_m k hrk]; exact ⟨hna, (hHvyCls i hi_m).mp hb⟩)
      (fun k hk => by
        obtain ⟨i, hi_m, hrk, hb⟩ := (hslots_bit dmask k).mp (bit_le_of_and hallo.2 k.val hk)
        have hna : (sd.hk k).isNonaff := by by_contra hno; have := (hr0 k).mpr hno; omega
        rw [hcanon_eq_cls i hi_m k hrk]; exact ⟨hna, (hDpCls i hi_m).mp hb⟩)
    -- Affine piece for slots outside (sm ||| km)
    obtain ⟨Paff⟩ := affine_piece_of_mask F Crt lo hi noPoleBlock residues sd sm (profKillMask pid)
      (fun k h0 => by
        intro hna; have h1 := (hcls_na_bit k).mpr hna
        have hor : ((sm ||| profKillMask pid) >>> k.val) &&& 1 = 1 := (lor_bit_iff sm (profKillMask pid) k.val).mpr (Or.inl h1)
        omega)

    obtain ⟨Ttot,hsubA,hsubR,⟨Ptot⟩⟩ :=
      Koala6980.Quick.merge F Crt (mkFastProf sm pid) part plan.bills hlen
        (fun i => zeros F (G i)) Paff pieces
    have hfitT := pay_fast sm pid (total plan.bills) fit
    have hsub_final : Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0) ⊆ Ttot := by
      intro γ hγ; obtain ⟨hΓ, ⟨k, hk0⟩⟩ := mem_filter.mp hγ
      obtain ⟨k', hkeep_k', heq⟩ := hR k; rw [heq] at hk0
      by_cases hna : (sd.hk k').isNonaff
      · have hnz : (r k').val ≠ 0 := fun h => (hr0 k').mp h hna
        have hi_m : (r k').val - 1 < m := by have := hr_le_m k'; omega
        have hp_lt : (r k').val - 1 < part.length := by omega
        have hbit_p : ((part[(r k').val - 1]'hp_lt >>> k'.val) &&& 1) = 1 := (hpart_bit _ hi_m k').mpr (by omega)
        have hland_ne : Nat.land (part[(r k').val - 1]'hp_lt) (Nat.sub 31 (mkFastProf sm pid).km) ≠ 0 := by
          intro h0
          have ht0 : ((part[(r k').val - 1]'hp_lt &&& (31 - profKillMask pid))).testBit k'.val = false := by
            have h0' : (part[(r k').val - 1]'hp_lt &&& (31 - profKillMask pid)) = 0 := h0
            rw [h0']; exact Nat.zero_testBit _
          rw [Nat.testBit_and] at ht0
          have hp1 : (part[(r k').val - 1]'hp_lt).testBit k'.val = true := by rw [testBit_eq_bit]; exact beq_iff_eq.mpr hbit_p
          have hk1 : (31 - profKillMask pid).testBit k'.val = true := by rw [testBit_eq_bit]; exact beq_iff_eq.mpr hkeep_k'
          rw [hp1, hk1] at ht0; cases ht0

        apply hsubR _ hp_lt
        · unfold live
          rw [Bool.not_eq_true']
          apply Bool.eq_false_iff.mpr
          unfold atD
          rw [List.getElem?_eq_getElem hp_lt]
          exact fun h => hland_ne (Nat.eq_of_beq_eq_true h)
        rw [hclsAt _ hi_m, zeros, mem_filter]
        refine ⟨hΓ, ?_⟩
        rw [← hcanon_eq_cls _ hi_m k' (by omega)]; exact hk0
      · apply hsubA; rw [mem_filter]; refine ⟨hΓ, ⟨k', ?_, hk0⟩⟩
        have hnot_sm : (sm.testBit k'.val) = false := by
          rw [testBit_eq_bit]
          cases h : ((sm >>> k'.val) &&& 1 == 1)
          · rfl
          · exact (hna ((hcls_na_bit k').mp (beq_iff_eq.mp h))).elim
        have hnot_km : (profKillMask pid).testBit k'.val = false := km_testBit_false (profKillMask pid) (profKillMask_le_2 pid) k' hkeep_k'
        have ht : (sm ||| profKillMask pid).testBit k'.val = false := by rw [Nat.testBit_lor, hnot_sm, hnot_km]; rfl
        rw [testBit_eq_bit] at ht
        have hlt2 : (((sm ||| profKillMask pid) >>> k'.val) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
        have hne1 : (((sm ||| profKillMask pid) >>> k'.val) &&& 1) ≠ 1 := fun h => by rw [h] at ht; cases ht
        omega
    exact count_of_fitsAnyBookS2_pid pid R lo81 hi noPoleBlock noPoleProd residues (Ptot.mono hsub_final le_rfl le_rfl le_rfl) hfitT

#print axioms count
end
end Koala6978.Band78A1.NearModel
