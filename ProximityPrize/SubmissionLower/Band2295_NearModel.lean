import ProximityPrize.SubmissionLower.Band2295_Slots
import ProximityPrize.SubmissionLower.Band2295_PieceBridge
import ProximityPrize.SubmissionLower.Band2295_CaseI2Verify

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

/-!
# Complete Near-Model Closure on `[2295, 2325]` (`Band2295_NearModel`)

Assembles all 5 helper classifications, canonical RGS partition, Case II (all 5 share `G`),
Case I-1 (`m = 1, smask ≤ 30`), Case I-2 Non-Solo (all 171 partitions via `CaseI2Verify`),
Case I-2 Solo (all 6 solo partitions via `caseI2_solo_ok`), and the 2-interval special split
(`part = [1, 28], hmask = 3, a₁ = 2, s₁ = 26`) into the unconditional theorem:
```lean
theorem Koala6971.Band2295.NearModel.count ... : Γ.card ≤ 274817704529640950
```
-/

namespace Koala6971.Band2295.NearModel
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
open Koala6971.Band2295.Helper5 (bankAt helperBank helperCutoff helperReserve)
open Koala6971.Band2295.RescueSrc (IsHeavy)
open Koala6971.Band2295.NormalMerge (NormalPiece)
open Koala6971.Band2295.RescuePlansA
  (StageId stageOfId stageAllowed avoids_helper_res0 avoids_helper_resR avoids_stageAllowed
   forbidCutoff forbid_helper NormalEntry)
open Koala6971.Band2295.RescueSpecs (fitsAnyBook normal_piece_of_spec)
open Koala6971.Band2295.RescueTables
  (ProfId profParams profKilledSlot profReqT1 profReqHvy profReqD profReq24 profReq26
   fastFitsAnyBook fitsAnyBook_of_fast fitsAnyBook_mono
   Box TagBox sumBoxes profClosesConcrete exists_prof_of_checkBBox
   max5 isRGS smaskForPrime partOfRGS pop5 nonaffMask heavySlotsMask smaxMask heavyMinOf
   lightLookup heavyLookup soloAllowed soloLightIvls soloHeavyIvls SoloIvl
   soundNonSoloProfs soundSoloProfs profAllowedForPart hasSoloPrime
   checkCaseI1One caseI1_all_ok soloPartitions soloCandidates checkPartSolo caseI2_solo_ok
   extraEntry_a2s29 extraEntry_a2s29_ok extraEntry_a3s24 extraEntry_a3s24_ok
   extraEntry_a4s20 extraEntry_a4s20_ok extraEntry_a5s11 extraEntry_a5s11_ok
   specialSplit_ok specialSplit_holds allPartitions rgs_mem_allPartitions solo_part_mem_soloPartitions)
open Koala6971.Band2295.TableValid
  (EarlyCheck NormCheck earlyTree normTreeB normTreeC cmpEarly cmpNorm
   caseII_specs_valid specialSplit_specs_valid)
open Koala6971.Band2295.CaseI2Fast
  (nonSoloCandsNoP4 allPartitions_sm_bounds exists_prof_of_checkPartFast)
open Koala6971.Band2295.CaseI2Verify (allPartitions_fast_ok)
open Koala6971.Band2295.ProfBridge (profOf count_of_fitsAnyBook_pid)
open Koala6971.Band2295.Slots
  (HelperKind classifyHelper common_of_associated isRelPrime_of_not_associated
   avoids_helper_of_not_associated exists_atMostOne_fail Shrunk
   shr_h0_3700_a3 shr_h0_3700_a5 shr_h0_3700_a6 shr_h0_3700_a7
   isD is24 is26 SlotData buildRows_all5 buildRows_general)
open Koala6971.Band2295.PieceBridge
  (zeroSet avoids_soloAllowed piece_of_earlyMem piece_of_normMem
   piece_of_light piece_of_heavy heavyMinOf_le_seedDegree piece_of_solo)
open Koala6971.Band2295.Order2Tail (seedCap28 seed_zero_card_le_28)
open scoped Classical BigOperators

/-! ### 1. Sound Case-II Arithmetic Certificate & Pure Combinatorial Helper Lemmas -/

private theorem caseII_sound_fits_all : (
  (let (pc,dc,wc,oC,sC) := profParams .p0_raw; fastFitsAnyBook pc dc wc oC sC (5 * 3616189873447977) 0 0) &&
  ((List.range 24).all (fun i => let (pc,dc,wc,oC,sC) := profParams .p10_all5_a2s1; fastFitsAnyBook pc dc wc oC sC (seedCap28 (i + 1)) 0 0)) &&
  ([25, 26, 27, 28] : List ℕ).all (fun s => let (pc,dc,wc,oC,sC) := profParams .p10b_all5_a2s25; fastFitsAnyBook pc dc wc oC sC (seedCap28 s) 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p10b_all5_a2s25; fastFitsAnyBook pc dc wc oC sC 21000000000000000 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p10b_all5_a2s25; fastFitsAnyBook pc dc wc oC sC 13549080366457484 212 3154) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9_all5_a3s1; fastFitsAnyBook pc dc wc oC sC 59795170613939041 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9_all5_a3s1; fastFitsAnyBook pc dc wc oC sC 65770637751612003 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9b_all5_a3s9; fastFitsAnyBook pc dc wc oC sC 75139559625863173 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9b2_all5_a3s12; fastFitsAnyBook pc dc wc oC sC 78719177396268015 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9c_all5_a3s15; fastFitsAnyBook pc dc wc oC sC 78770425197381051 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9c_all5_a3s15; fastFitsAnyBook pc dc wc oC sC 80401854941202685 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9c_all5_a3s15; fastFitsAnyBook pc dc wc oC sC 16950768069890048 162 3933) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9_all5_a3s1; fastFitsAnyBook pc dc wc oC sC 34063091324246119 0 0) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9_all5_a3s1; fastFitsAnyBook pc dc wc oC sC 16039708450775917 150 2775) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9_all5_a3s1; fastFitsAnyBook pc dc wc oC sC 11633769764610781 156 1904) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9_all5_a3s1; fastFitsAnyBook pc dc wc oC sC 9757053669276352 174 1721) &&
  (let (pc,dc,wc,oC,sC) := profParams .p9_all5_a3s1; fastFitsAnyBook pc dc wc oC sC 5605273802212750 0 0)
) = true := by decide +kernel

private theorem soloIvls_flags_sound :
    ([(1, 30), (2, 29), (3, 28)] : List (ℕ × ℕ)).all (fun (am, sm) =>
      (soloLightIvls am ++ soloHeavyIvls am sm).all (fun iv =>
        let okD  := if (iv.flags &&& 1) != 0 then
          (iv.a == 2 && 24 ≤ iv.slo) || (iv.a == 3 && 20 ≤ iv.slo) || (iv.a == 4 && 16 ≤ iv.slo) ||
          (iv.a == 5 && 11 ≤ iv.slo) || (iv.a == 6 && 6 ≤ iv.slo) || decide (7 ≤ iv.a) else true
        let ok24 := if (iv.flags &&& 2) != 0 then
          (iv.a == 2 && 25 ≤ iv.slo) || (iv.a == 3 && 21 ≤ iv.slo) || (iv.a == 4 && 17 ≤ iv.slo) ||
          (iv.a == 5 && 12 ≤ iv.slo) || (iv.a == 6 && 7 ≤ iv.slo) || decide (7 ≤ iv.a) else true
        let ok26 := if (iv.flags &&& 4) != 0 then
          (iv.a == 2 && 26 ≤ iv.slo) || (iv.a == 3 && 23 ≤ iv.slo) || (iv.a == 4 && 18 ≤ iv.slo) ||
          (iv.a == 5 && 14 ≤ iv.slo) || (iv.a == 6 && 9 ≤ iv.slo) || (decide (7 ≤ iv.a) && 3 ≤ iv.slo) else true
        okD && ok24 && ok26)) = true := by decide +kernel

private theorem flags_of_soloIvl {am sm : ℕ} (ham : (am, sm) ∈ ([(1, 30), (2, 29), (3, 28)] : List (ℕ × ℕ)))
    {iv : SoloIvl} (hiv : iv ∈ soloLightIvls am ++ soloHeavyIvls am sm) {a s : ℕ}
    (ha : iv.a = a) (hs : iv.slo ≤ s) :
    ((iv.flags &&& 1) != 0 → isD a s) ∧
    ((iv.flags &&& 2) != 0 → is24 a s) ∧
    ((iv.flags &&& 4) != 0 → is26 a s) := by
  have h1 := List.all_eq_true.mp soloIvls_flags_sound (am, sm) ham
  have h2 := List.all_eq_true.mp h1 iv hiv
  simp only [Bool.and_eq_true] at h2
  refine ⟨?_, ?_, ?_⟩
  · intro hf
    have hD := h2.1.1
    simp only [hf, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hD
    unfold isD
    rcases hD with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h1
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · intro hf
    have h24 := h2.1.2
    simp only [hf, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h24
    unfold is24
    rcases h24 with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h1
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · intro hf
    have h26 := h2.2
    simp only [hf, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h26
    unfold is26
    rcases h26 with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))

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

private theorem and_ne_zero_of_bit {a b : ℕ} {k : Fin 5}
    (ha : ((a >>> k.val) &&& 1) = 1) (hb : ((b >>> k.val) &&& 1) = 1) : (a &&& b) ≠ 0 := by
  intro h0
  have ht := congrArg (fun n => n.testBit k.val) h0
  rw [Nat.testBit_and, Nat.zero_testBit] at ht
  have hta := (testBit_eq_true_iff_bit1 a k.val).mpr ha
  have htb := (testBit_eq_true_iff_bit1 b k.val).mpr hb
  simp [hta, htb] at ht

private theorem soundProfs_notC2 :
    (soundNonSoloProfs ++ soundSoloProfs).all (fun pid =>
      decide (pid ≠ .p8_all5_mid ∧ pid ≠ .p9_all5_a3s1 ∧ pid ≠ .p10_all5_a2s1 ∧
              pid ≠ .p10b_all5_a2s25 ∧ pid ≠ .p9b_all5_a3s9 ∧ pid ≠ .p9b2_all5_a3s12 ∧
              pid ≠ .p9c_all5_a3s15 ∧ pid ≠ .pC_h0_3700_234_26)) = true := by decide +kernel

private theorem soundNonSoloProfs_req0 :
    soundNonSoloProfs.all (fun pid =>
      decide (profReqD pid = 0 ∧ profReq24 pid = 0 ∧ profReq26 pid = 0)) = true := by decide +kernel

private theorem soloPartitions_reqSub :
    soloPartitions.all (fun part =>
      soundSoloProfs.all (fun pid =>
        decide ((profReqD pid &&& nonaffMask part) = profReqD pid ∧
                (profReq24 pid &&& nonaffMask part) = profReq24 pid ∧
                (profReq26 pid &&& nonaffMask part) = profReq26 pid))) = true := by decide +kernel

private theorem soloPartitions_unique_solo :
    soloPartitions.all (fun part =>
      let idxs := (List.range part.length).filter (fun i => decide (31 - part.getD i 0 ≤ 3))
      decide (idxs.length = 1)) = true := by decide +kernel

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
    simp only [Bool.and_eq_true, decide_eq_true_eq]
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

private noncomputable def buildRGS {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h}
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
    have hgd : (partOfRGS a0 a1 a2 a3 a4).getD i 0 = (partOfRGS a0 a1 a2 a3 a4)[i]'hlt :=
      List.getD_eq_getElem _ _ hlt
    rw [hgd] at hi'
    exact beq_iff_eq.mp hi'
  · intro i hi k
    have hi' := List.all_eq_true.mp (List.all_eq_true.mp h3 i (List.mem_range.mpr hi)) k (List.mem_finRange k)
    have hlt : i < (partOfRGS a0 a1 a2 a3 a4).length := by simp [partOfRGS, hi]
    have hgd : (partOfRGS a0 a1 a2 a3 a4).getD i 0 = (partOfRGS a0 a1 a2 a3 a4)[i]'hlt :=
      List.getD_eq_getElem _ _ hlt
    rw [hgd] at hi'
    exact beq_iff_eq.mp hi'
  · intro k
    exact beq_iff_eq.mp (List.all_eq_true.mp h4 k (List.mem_finRange k))
  · exact beq_iff_eq.mp h5
  · intro hm hhm k
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h6 hm (List.mem_range.mpr hhm)) k (List.mem_finRange k))
  · intro k
    exact beq_iff_eq.mp (List.all_eq_true.mp h7 k (List.mem_finRange k))

/-! ### 3. Unified `NormalPiece` Combiner Matching `sumBoxes` -/

private theorem union_slot_pieces {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hi : M.overhead.toNat ≤ 2325)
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
        (L.length * 3616189873447977) 0 0) := by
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
      have hPk : Nonempty (NormalPiece F Crt (zeroSet F (R.slot k).out.exception) 3616189873447977 0 0) := by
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
            have hcard := Band2295.Wide.affine_roots F (filter_subset _ Γ) (hi.trans (by decide))
              prime slope jd1 sd56 (fun γ hγ => (mem_filter.mp hγ).2)
            have hfee : Band2295.Wide.affineFee = 3616189873447977 := by decide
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
      rw [hdrop]
      simp only [sumBoxes]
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
      rw [hdrop_succ]
      simp only [sumBoxes]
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

/-! ### 4. Complete Closure Helper from `profClosesConcrete` -/

private theorem close_from_profCloses {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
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
    (xs : List TagBox) (hxlen : xs.length = m)
    (hPcls : ∀ i (hi : i < m),
      Nonempty (NormalPiece F Crt (zeroSet F (clsG i hi)) (xs[i]'(by omega)).box.f (xs[i]'(by omega)).box.e (xs[i]'(by omega)).box.v))
    (hTagA6 : ∀ i (hi : i < m), 6 ≤ (xs[i]'(by omega)).tag → 6 ≤ jetDegree (clsG i hi))
    (hFlags : ∀ i (hi : i < m),
      (((xs[i]'(by omega)).flags &&& 1) != 0 → isD (jetDegree (clsG i hi)) (seedDegree (clsG i hi))) ∧
      (((xs[i]'(by omega)).flags &&& 2) != 0 → is24 (jetDegree (clsG i hi)) (seedDegree (clsG i hi))) ∧
      (((xs[i]'(by omega)).flags &&& 4) != 0 → is26 (jetDegree (clsG i hi)) (seedDegree (clsG i hi))))
    (pid : ProfId)
    (hnotC2 : pid ≠ .p8_all5_mid ∧ pid ≠ .p9_all5_a3s1 ∧ pid ≠ .p10_all5_a2s1 ∧
              pid ≠ .p10b_all5_a2s25 ∧ pid ≠ .p9b_all5_a3s9 ∧ pid ≠ .p9b2_all5_a3s12 ∧ pid ≠ .p9c_all5_a3s15)
    (hnot3700 : pid ≠ .pC_h0_3700_234_26)
    (hReqSub : (profReqD pid &&& nonaffMask part) = profReqD pid ∧
               (profReq24 pid &&& nonaffMask part) = profReq24 pid ∧
               (profReq26 pid &&& nonaffMask part) = profReq26 pid)
    (hallow : profAllowedForPart part hmask pid = true)
    (hclose : profClosesConcrete (5 - pop5 (nonaffMask part)) part xs pid = true) :
    Γ.card ≤ 274817704529640950 := by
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
  unfold profClosesConcrete at hclose
  simp only [Bool.and_eq_true] at hclose
  obtain ⟨⟨hA6, hFl⟩, hFit⟩ := hclose
  have nonaff_of_bit (k : Fin 5) (hb : ((nonaffMask part >>> k.val) &&& 1) = 1) :
      (sd.hk k).isNonaff := by
    rw [hsd_hk]
    have hne : ((rg.r k).val != 0) = true := by rw [← hnaBit k]; exact beq_iff_eq.mpr hb
    have hnz : (rg.r k).val ≠ 0 := by simpa using hne
    by_contra hno; exact hnz ((rg.hr0 k).mpr hno)
  have kill_info (k0 : Fin 5) (hk0 : profKilledSlot pid = some k0.val) :
      (sd.hk k0).isNonaff ∧ ∀ k' : Fin 5, k' ≠ k0 → rg.r k' ≠ rg.r k0 := by
    simp only [hk0] at hokKill
    have hck := hcont k0
    rw [hokKill] at hck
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
          rw [h1] at ha
          simp only [HelperKind.ex] at ha
          obtain ⟨u, hu⟩ := ha
          exact p0.not_isUnit (isUnit_of_mul_isUnit_left (hu ▸ isUnit_one))
        | aff G' _ p' _ jd1 _ =>
          rw [h1] at ha
          simp only [HelperKind.ex] at ha
          obtain ⟨u, hu⟩ := ha
          have h1' : jetDegree (sd.canon k0) ≤ jetDegree G' := by
            rw [← hu, K1_14_2_2_2_1.jetDegree_mul p0.ne_zero u.ne_zero]; omega
          omega
        | nonaff _ _ _ _ _ _ _ _ _ _ _ _ => rw [h1] at hna1; exact hna1 trivial
    exact ⟨hna0, hav, hna_c01⟩
  have hFlagReq (k : Fin 5) {req : ℕ}
      (hreq_sub : (req &&& nonaffMask part) = req)
      (hkreq : ((req >>> k.val) &&& 1) == 1)
      (hspec : ∀ (i : ℕ) (hi : i < m), (req &&& part[i]'(by omega)) != 0 →
        ((xs[i]'(by omega)).flags &&& (if req = profReqD pid then 1 else if req = profReq24 pid then 2 else 4)) != 0) :
      (sd.hk k).isNonaff ∧
      (req = profReqD pid → isD (jetDegree (sd.canon k)) (seedDegree (sd.canon k))) ∧
      (req = profReq24 pid → is24 (jetDegree (sd.canon k)) (seedDegree (sd.canon k))) ∧
      (req = profReq26 pid → is26 (jetDegree (sd.canon k)) (seedDegree (sd.canon k))) := by
    have hb_na := bit_of_sub hreq_sub k hkreq
    have hna := nonaff_of_bit k hb_na
    have hpos : 0 < (rg.r k).val := by
      have : (rg.r k).val ≠ 0 := fun h => by rw [hsd_hk] at hna; exact ((rg.hr0 k).mp h) hna
      omega
    let i := (rg.r k).val - 1
    have hi_m : i < m := by have := hrm k; omega
    have hbit_pi : ((part[i]'(by omega) >>> k.val) &&& 1) = 1 := by
      have := hbit i hi_m k
      have heq : (rg.r k).val = i + 1 := by omega
      rw [heq, beq_self_eq_true] at this
      exact beq_iff_eq.mp this
    have hne_and : (req &&& part[i]'(by omega)) != 0 :=
      bne_iff_ne.mpr (and_ne_zero_of_bit (beq_iff_eq.mp hkreq) hbit_pi)
    have hf := hspec i hi_m hne_and
    rw [hcanonP k hpos]
    refine ⟨hna, ?_, ?_, ?_⟩
    · intro hD; rw [ite_eq_left hD] at hf; exact (hFlags i hi_m).1 hf
    · intro h24
      have hreq0 : req ≠ 0 := fun h0 => by subst h0; simp at hkreq
      have hD : req ≠ profReqD pid := by cases pid <;> simp_all [profReqD, profReq24]
      rw [ite_eq_right hD, ite_eq_left h24] at hf; exact (hFlags i hi_m).2.1 hf
    · intro h26
      have hreq0 : req ≠ 0 := fun h0 => by subst h0; simp at hkreq
      have hD : req ≠ profReqD pid := by cases pid <;> simp_all [profReqD, profReq26]
      have h24 : req ≠ profReq24 pid := by cases pid <;> simp_all [profReq24, profReq26]
      rw [ite_eq_right hD, ite_eq_right h24] at hf; exact (hFlags i hi_m).2.2 hf
  have hFl_of_i (i : ℕ) (hi_m : i < m)
      (hne0 : (profReqD pid == 0 && profReq24 pid == 0 && profReq26 pid == 0) = false) :
      ((profReqD pid &&& part[i]'(by omega)) != 0 → ((xs[i]'(by omega)).flags &&& 1) != 0) ∧
      ((profReq24 pid &&& part[i]'(by omega)) != 0 → ((xs[i]'(by omega)).flags &&& 2) != 0) ∧
      ((profReq26 pid &&& part[i]'(by omega)) != 0 → ((xs[i]'(by omega)).flags &&& 4) != 0) := by
    have hne0' : ¬(((profReqD pid == 0) = true ∧ (profReq24 pid == 0) = true) ∧ (profReq26 pid == 0) = true) := by
      rintro ⟨⟨h1, h2⟩, h3⟩; simp [h1, h2, h3] at hne0
    rw [ite_eq_right hne0'] at hFl
    have hzi : i < (part.zip xs).length := by simp [hpart_len, hxlen, hi_m]
    have hmem : (part[i]'(by omega), xs[i]'(by omega)) ∈ part.zip xs := by
      have := List.getElem_mem hzi; simpa [List.getElem_zip] using this
    have h1 := List.all_eq_true.mp hFl _ hmem
    dsimp only at h1
    refine ⟨?_, ?_, ?_⟩
    · intro hD
      simp only [hD, Bool.not_true, Bool.false_eq_true, false_and, ↓reduceIte, Bool.false_or, Bool.and_eq_true] at h1
      exact h1.1.1
    · intro h24
      simp only [h24, Bool.not_true, Bool.false_eq_true, and_false, false_and, ↓reduceIte, Bool.false_or, Bool.and_eq_true] at h1
      exact h1.1.2
    · intro h26
      simp only [h26, Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte, Bool.false_or, Bool.and_eq_true] at h1
      exact h1.2
  obtain ⟨R, hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd pid hnotC2
    (fun hk0 => by
      obtain ⟨hna, hav, hna01⟩ := kill_avoids 0 1 hk0 (by decide)
      exact ⟨hna, hav, fun _ => hna01⟩)
    (fun hk1 => by
      obtain ⟨hna, hav, hna12⟩ := kill_avoids 1 2 hk1 (by decide)
      exact ⟨hna, hav, fun _ => hna12⟩)
    (fun hp4 => by
      subst hp4
      obtain ⟨hna3, huniq3⟩ := kill_info 3 rfl
      have hpos3 : 0 < (rg.r 3).val := by
        have : (rg.r 3).val ≠ 0 := fun h => by rw [hsd_hk] at hna3; exact ((rg.hr0 3).mp h) hna3
        omega
      let i := (rg.r 3).val - 1
      have hi_m : i < m := by have := hrm 3; omega
      have hpi8 : part[i]'(by omega) = 8 := by
        apply Nat.eq_of_testBit_eq; intro b
        by_cases hb5 : b < 5
        · let kb : Fin 5 := ⟨b, hb5⟩
          have hb_eq := hbit i hi_m kb
          have htb : (part[i]'(by omega)).testBit b = (((part[i]'(by omega) >>> b) &&& 1) == 1) := by
            rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
            have hlt2 : (part[i]'(by omega) >>> b) % 2 < 2 := Nat.mod_lt _ (by decide)
            have : (part[i]'(by omega) >>> b) % 2 = 0 ∨ (part[i]'(by omega) >>> b) % 2 = 1 := by omega
            rcases this with h | h <;> simp [h]
          rw [htb, hb_eq]
          by_cases hb3 : b = 3
          · subst hb3
            have h3eq : (rg.r kb).val = i + 1 := by change (rg.r 3).val = i + 1; omega
            simp [h3eq]; decide
          · have hne : kb ≠ 3 := fun h => hb3 (congrArg Fin.val h)
            have hner := huniq3 kb hne
            have hnev : (rg.r kb).val ≠ i + 1 := fun h => hner (Fin.ext (by omega))
            have h8 : (8 : ℕ).testBit b = false := by interval_cases b <;> first | exact (hb3 rfl).elim | decide
            simp [beq_false_of_ne hnev, h8]
        · have hlt32 : part[i]'(by omega) < 32 := by
            have hget : part[i]'(by omega) = (partOfRGS (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4))[i]'(by simp [partOfRGS, ← hm_eq, hi_m]) := by
              congr 1
            rw [hget]; simp [partOfRGS, smaskForPrime]; split_ifs <;> omega
          have h1 : (part[i]'(by omega)).testBit b = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt32 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ b)))
          have h2 : (8 : ℕ).testBit b = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 8 < 2 ^ 5) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ b)))
          rw [h1, h2]
      have hzi : i < (part.zip xs).length := by simp [hpart_len, hxlen, hi_m]
      have hmem : (part[i]'(by omega), xs[i]'(by omega)) ∈ part.zip xs := by
        have := List.getElem_mem hzi; simpa [List.getElem_zip] using this
      have ha6' := List.all_eq_true.mp hA6 _ hmem
      simp only [hpi8, beq_self_eq_true, ↓reduceIte] at ha6'
      rw [hcanonP 3 hpos3]
      refine ⟨hna3, ?_⟩
      rcases Bool.or_eq_true_iff.mp ha6' with h6 | h7
      · exact hTagA6 i hi_m (by have := beq_iff_eq.mp h6; omega)
      · exact hTagA6 i hi_m (by have := beq_iff_eq.mp h7; omega))
    (fun k hkT1 => nonaff_of_bit k (bit_of_sub hokT1 k hkT1))
    (fun k hkHvy => by
      have hb_hs := bit_of_sub hokHvy k hkHvy
      have hhs := hhsBit hmask hhm k
      rw [beq_iff_eq.mpr hb_hs] at hhs
      have hhs' := hhs.symm
      simp only [Bool.and_eq_true, bne_iff_ne] at hhs'
      have hna : (sd.hk k).isNonaff := by
        rw [hsd_hk]; by_contra hno; exact hhs'.1 ((rg.hr0 k).mpr hno)
      have hpos : 0 < (rg.r k).val := by omega
      rw [hcanonP k hpos]
      exact ⟨hna, (hHvyCls ((rg.r k).val - 1) (by have := hrm k; omega)).mp hhs'.2⟩)
    (fun k hkD => by
      have hne0 : (profReqD pid == 0 && profReq24 pid == 0 && profReq26 pid == 0) = false := by
        have : profReqD pid ≠ 0 := fun h0 => by rw [h0] at hkD; simp at hkD
        simp [beq_false_of_ne this]
      have h := hFlagReq k hReqSub.1 hkD (fun i hi_m hne => by
        rw [ite_eq_left rfl]
        exact (hFl_of_i i hi_m hne0).1 hne)
      exact ⟨h.1, h.2.1 rfl⟩)
    (fun k hk24 => by
      have hne0 : (profReqD pid == 0 && profReq24 pid == 0 && profReq26 pid == 0) = false := by
        have : profReq24 pid ≠ 0 := fun h0 => by rw [h0] at hk24; simp at hk24
        simp [beq_false_of_ne this]
      have h := hFlagReq k hReqSub.2.1 hk24 (fun i hi_m hne => by
        have hreq0 : profReq24 pid ≠ 0 := fun h0 => by rw [h0] at hk24; simp at hk24
        have hD : profReq24 pid ≠ profReqD pid := by cases pid <;> simp_all [profReqD, profReq24]
        rw [ite_eq_right hD, ite_eq_left rfl]
        exact (hFl_of_i i hi_m hne0).2.1 hne)
      exact ⟨h.1, h.2.2.1 rfl⟩)
    (fun k hk26 => by
      have hne0 : (profReqD pid == 0 && profReq24 pid == 0 && profReq26 pid == 0) = false := by
        have : profReq26 pid ≠ 0 := fun h0 => by rw [h0] at hk26; simp at hk26
        simp [beq_false_of_ne this]
      have h := hFlagReq k hReqSub.2.2 hk26 (fun i hi_m hne => by
        have hreq0 : profReq26 pid ≠ 0 := fun h0 => by rw [h0] at hk26; simp at hk26
        have hD : profReq26 pid ≠ profReqD pid := by cases pid <;> simp_all [profReqD, profReq26]
        have h24 : profReq26 pid ≠ profReq24 pid := by cases pid <;> simp_all [profReq24, profReq26]
        rw [ite_eq_right hD, ite_eq_right h24]
        exact (hFl_of_i i hi_m hne0).2.2 hne)
      exact ⟨h.1, h.2.2.2 rfl⟩)
    (fun h37 => (hnot3700 h37).elim)
  obtain ⟨P⟩ := union_slot_pieces F Crt hi rg.hk rg.r rg.hr0 part m hpart_len hbit hrm hnaCount
    clsG sd.canon hcanon0 hcanonP pid R hR (xs.map TagBox.box) (by simp [hxlen])
    (fun i hi_m => by simpa [List.getElem_map] using hPcls i hi_m)
  exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues P hFit

/-! ### 5. Case II (`m = 1, smask = 31`) Closure -/

private theorem close_caseII {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (hcom : ∀ k : Fin 5, Common (evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)) G)
    (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wtConst : jetDegree G * 128746 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw) :
    Γ.card ≤ 274817704529640950 := by
  have hsmax : ∀ k : Fin 5, seedDegree G < forbidCutoff k (jetDegree G) := fun k =>
    forbid_helper lo hi Crt (word M) phys k (hcom k) jd2 jd7 wtConst
  let W := RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw
  have hFits := caseII_sound_fits_all
  simp only [Bool.and_eq_true] at hFits
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hF_a2s1⟩, hF_a2s25⟩, hF_low⟩, hF_a2_29⟩, hF_a3_1⟩, hF_a3_6⟩,
    hF_a3_9⟩, hF_a3_12⟩, hF_a3_15⟩, hF_a3_18⟩, hF_a3_22⟩, hF_a4_1⟩, hF_a4_10⟩, hF_a5_1⟩, hF_a6_1⟩, hF_a7_1⟩ := hFits
  have hSpecs := caseII_specs_valid
  simp only [Bool.and_eq_true] at hSpecs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hS_a2_29, hS_a3_1⟩, hS_a3_6⟩, hS_a3_9⟩, hS_a3_12⟩, hS_a3_15⟩, hS_a3_18⟩,
    hS_a3_22⟩, hS_a4_1⟩, hS_a4_10⟩, hS_a5_1⟩, hS_a6_1⟩, hS_a7_1⟩ := hSpecs
  have closeAll5 (pid : ProfId) (U : Fin 5 → ℕ)
      (hsh : ∀ k : Fin 5, (profOf pid).helperShape k = (bankAt k (U k)).shape)
      (hU : ∀ k : Fin 5, U k ≤ (helperBank k).shape.U)
      (hshr : ∀ k : Fin 5, Shrunk Crt (word M) k (U k) G)
      {fee e v : ℕ} (P : NormalPiece F Crt (zeroSet F G) fee e v)
      (hfit : let (pc, dc, wc, oC, sC) := profParams pid; fastFitsAnyBook pc dc wc oC sC fee e v = true) :
      Γ.card ≤ 274817704529640950 := by
    obtain ⟨R, hR⟩ := buildRows_all5 F Crt lo hi noPoleBlock residues pid U hsh hU hshr
    have hP' : NormalPiece F Crt
        (Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) fee e v :=
      P.mono (fun γ hγ => by
        simp only [mem_filter] at hγ ⊢
        obtain ⟨hγΓ, k, hk⟩ := hγ
        rw [hR k] at hk; exact ⟨hγΓ, hk⟩) le_rfl le_rfl le_rfl
    exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues hP' (fitsAnyBook_of_fast hfit)
  have hAvZero (a slo : ℕ) (ha : jetDegree G = a) (hslo : slo ≤ seedDegree G)
      (hW29 : a = 2 → 29 ≤ slo →
        (seedDegree G = 29 → 305888 ≤ W) ∧ (30 ≤ seedDegree G → seedDegree G ≤ 40 → 303640 ≤ W))
      (sid : StageId)
      (hsid : (stageAllowed 0 false false false false sid || (true && soloAllowed 0 a slo sid)) = true)
      (hfin : sid ≠ .fin ⟨0, by decide⟩ ∧ sid ≠ .fin ⟨1, by decide⟩) :
      ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
        (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179720 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q := by
    have hso : soloAllowed 0 a slo sid = true := by
      rcases Bool.or_eq_true_iff.mp hsid with h1 | h2
      · cases sid <;> simp [stageAllowed] at h1
      · simpa using h2
    exact avoids_soloAllowed lo hi Crt (word M) phys prime slope jd2 jd7 sd1 wtConst
      0 a slo ha hslo (fun k hk => by simp at hk) hW29 hso
      (fun h => (hfin.1 h).elim) (fun h => (hfin.2 h).elim)
  have hNoFin01_caseII :
      ([0, 1, 2, 3, 4] : List ℕ).all (fun i =>
        (RescuePlansC.normEntryAt i).ids.all (fun sid =>
          match sid with | .fin ⟨0, _⟩ | .fin ⟨1, _⟩ => false | _ => true)) &&
      ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ).all (fun i =>
        (RescuePlansA.earlyEntries.getD i ⟨[], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1⟩).ids.all (fun sid =>
          match sid with | .fin ⟨0, _⟩ | .fin ⟨1, _⟩ => false | _ => true)) = true := by decide +kernel
  have hNF_N (idx : ℕ) (hidx : idx ∈ ([0, 1, 2, 3, 4] : List ℕ)) (sid : StageId)
      (hsid : sid ∈ (RescuePlansC.normEntryAt idx).ids) :
      sid ≠ .fin ⟨0, by decide⟩ ∧ sid ≠ .fin ⟨1, by decide⟩ := by
    have h1 := (Bool.and_eq_true_iff.mp hNoFin01_caseII).1
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 idx hidx) sid hsid
    exact ⟨fun h => by subst h; simp at h2, fun h => by subst h; simp at h2⟩
  have hNF_E (idx : ℕ) (hidx : idx ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ)) (sid : StageId)
      (hsid : sid ∈ (RescuePlansA.earlyEntries.getD idx ⟨[], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1⟩).ids) :
      sid ≠ .fin ⟨0, by decide⟩ ∧ sid ≠ .fin ⟨1, by decide⟩ := by
    have h1 := (Bool.and_eq_true_iff.mp hNoFin01_caseII).2
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 idx hidx) sid hsid
    exact ⟨fun h => by subst h; simp at h2, fun h => by subst h; simp at h2⟩
  -- Shrinker builders for the 6 sound Case II profiles
  have shr_a3s1 : 3 ≤ jetDegree G → ∀ k : Fin 5, Shrunk Crt (word M) k (![5000, 5950, 7800, 15400, 34100] k) G := by
    intro h3 k
    have hw3 : 386237 ≤ W := by have := Nat.mul_le_mul_right 128746 h3; omega
    fin_cases k
    · exact HelperForbid.shr_a3s1_0 lo hi Crt (word M) phys (hcom 0) h3 hw3 sd1
    · exact HelperForbid.shr_a3s1_1 lo hi Crt (word M) phys (hcom 1) h3 hw3 sd1
    · exact HelperForbid.shr_a3s1_2 lo hi Crt (word M) phys (hcom 2) h3 hw3 sd1
    · exact HelperForbid.shr_a3s1_3 lo hi Crt (word M) phys (hcom 3) h3 hw3 sd1
    · exact HelperForbid.shr_a3s1_4 lo hi Crt (word M) phys (hcom 4) h3 hw3 sd1
  have hdeg : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨
      jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
  rcases hdeg with ha | ha | ha | ha | ha | ha
  · -- a = 2, s ≤ 46 (from forbidCutoff 3 2 = 47)
    have hs46 : seedDegree G ≤ 46 := by
      have := hsmax 3; rw [ha, show forbidCutoff 3 2 = 47 by decide] at this; omega
    by_cases hs24 : seedDegree G ≤ 24
    · have hcard := seed_zero_card_le_28 F (filter_subset _ Γ) Crt lo (hi.trans (by decide))
        noPoleBlock residues sd1 (by omega) prime slope ha le_rfl (fun γ hγ => (mem_filter.mp hγ).2)
      have hfit := List.all_eq_true.mp hF_a2s1 (seedDegree G - 1) (List.mem_range.mpr (by omega))
      have hfit' : (let (pc,dc,wc,oC,sC) := profParams .p10_all5_a2s1; fastFitsAnyBook pc dc wc oC sC (seedCap28 (seedDegree G)) 0 0) = true := by
        have : seedDegree G - 1 + 1 = seedDegree G := by omega
        simpa [this] using hfit
      have hw2 : 257491 ≤ W := by have := Nat.mul_le_mul_right 128746 jd2; omega
      have hshr_t1 : ∀ k : Fin 5, Shrunk Crt (word M) k (![5450, 6570, 8585, 16620, 37290] k) G := fun k => by
        fin_cases k
        · exact HelperForbid.shr_t1_0 lo hi Crt (word M) phys (hcom 0) jd2 hw2 sd1
        · exact HelperForbid.shr_t1_1 lo hi Crt (word M) phys (hcom 1) jd2 hw2 sd1
        · exact HelperForbid.shr_t1_2 lo hi Crt (word M) phys (hcom 2) jd2 hw2 sd1
        · exact HelperForbid.shr_t1_3 lo hi Crt (word M) phys (hcom 3) jd2 hw2 sd1
        · exact HelperForbid.shr_t1_4 lo hi Crt (word M) phys (hcom 4) jd2 hw2 sd1
      exact closeAll5 .p10_all5_a2s1 ![5450, 6570, 8585, 16620, 37290]
        (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) hshr_t1
        (NormalPiece.ofCard F Crt hcard) hfit'
    · -- a = 2, 25 ≤ s ≤ 46: `p10b_all5_a2s25`!
      have hw2 : 257491 ≤ W := by have := Nat.mul_le_mul_right 128746 jd2; omega
      have hshr25 : ∀ k : Fin 5, Shrunk Crt (word M) k (![3950, 4620, 6080, 12050, 26500] k) G := fun k => by
        fin_cases k
        · exact RescueSrc.shr_a2s25_0_a2 lo hi Crt (word M) phys (hcom 0) jd2 hw2 (by omega)
        · exact RescueSrc.shr_a2s25_1_a2 lo hi Crt (word M) phys (hcom 1) jd2 hw2 (by omega)
        · exact RescueSrc.shr_a2s25_2_a2 lo hi Crt (word M) phys (hcom 2) jd2 hw2 (by omega)
        · exact RescueSrc.shr_a2s25_3_a2 lo hi Crt (word M) phys (hcom 3) jd2 hw2 (by omega)
        · exact RescueSrc.shr_a2s25_4_a2 lo hi Crt (word M) phys (hcom 4) jd2 hw2 (by omega)
      by_cases hs28 : seedDegree G ≤ 28
      · have hcard := seed_zero_card_le_28 F (filter_subset _ Γ) Crt lo (hi.trans (by decide))
          noPoleBlock residues sd1 hs28 prime slope ha le_rfl (fun γ hγ => (mem_filter.mp hγ).2)
        have hs_mem : seedDegree G ∈ ([25, 26, 27, 28] : List ℕ) := by
          have : seedDegree G = 25 ∨ seedDegree G = 26 ∨ seedDegree G = 27 ∨ seedDegree G = 28 := by omega
          rcases this with h | h | h | h <;> simp [h]
        exact closeAll5 .p10b_all5_a2s25 ![3950, 4620, 6080, 12050, 26500]
          (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) hshr25
          (NormalPiece.ofCard F Crt hcard) (List.all_eq_true.mp hF_a2s25 _ hs_mem)
      · by_cases hL29 : seedDegree G = 29 ∧ W < 305888
        · have hcard := LowWeight.low_count F (filter_subset _ Γ) lo hi noPoleBlock
            (fun γ hγ => residues γ (mem_filter.mp hγ).1) phys prime slope ha ⟨28, by decide⟩
            (by rw [show Prefix6969Early.seed ⟨28, by decide⟩ = 29 by decide]; omega)
            (by rw [show Prefix6969Early.threshold ⟨28, by decide⟩ = 305888 by decide]; exact hL29.2)
            (fun γ hγ => (mem_filter.mp hγ).2)
          exact closeAll5 .p10b_all5_a2s25 ![3950, 4620, 6080, 12050, 26500]
            (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) hshr25
            (NormalPiece.ofCard F Crt (by simpa [Prefix6969Early.lowFee] using hcard)) hF_low
        · by_cases hL30 : 30 ≤ seedDegree G ∧ seedDegree G ≤ 40 ∧ W < 303640
          · have hcard := LowWeight.low_count F (filter_subset _ Γ) lo hi noPoleBlock
              (fun γ hγ => residues γ (mem_filter.mp hγ).1) phys prime slope ha ⟨39, by decide⟩
              (by rw [show Prefix6969Early.seed ⟨39, by decide⟩ = 40 by decide]; omega)
              (by rw [show Prefix6969Early.threshold ⟨39, by decide⟩ = 303640 by decide]; exact hL30.2.2)
              (fun γ hγ => (mem_filter.mp hγ).2)
            exact closeAll5 .p10b_all5_a2s25 ![3950, 4620, 6080, 12050, 26500]
              (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) hshr25
              (NormalPiece.ofCard F Crt (by simpa [Prefix6969Early.lowFee] using hcard)) hF_low
          · obtain ⟨P⟩ := piece_of_normMem F Crt lo hi noPoleBlock residues prime slope jd2 _ hS_a2_29
              (by dsimp; omega) hs46 (fun sid hsid_in hsid =>
                hAvZero 2 29 ha (by omega)
                  (fun _ _ => ⟨fun h29 => by by_contra hlt; exact hL29 ⟨h29, by omega⟩,
                               fun h30 h40 => by by_contra hlt; exact hL30 ⟨h30, h40, by omega⟩⟩)
                  sid hsid (hNF_N 0 (by simp) sid hsid_in))
            exact closeAll5 .p10b_all5_a2s25 ![3950, 4620, 6080, 12050, 26500]
              (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) hshr25 P hF_a2_29
  · -- a = 3, s ≤ 40 (from forbidCutoff 3 3 = 41)
    have hs40 : seedDegree G ≤ 40 := by
      have := hsmax 3; rw [ha, show forbidCutoff 3 3 = 41 by decide] at this; omega
    have hw3 : 386237 ≤ W := by have := Nat.mul_le_mul_right 128746 (by omega : 3 ≤ jetDegree G); omega
    by_cases hs5 : seedDegree G ≤ 5
    · obtain ⟨P⟩ := piece_of_earlyMem F Crt lo hi noPoleBlock residues prime slope jd2 _ hS_a3_1
        (by dsimp; omega) hs5 (fun sid hsid_in hsid =>
          hAvZero 3 1 ha sd1 (by omega) sid hsid (hNF_E 0 (by simp) sid hsid_in))
      exact closeAll5 .p9_all5_a3s1 ![5000, 5950, 7800, 15400, 34100]
        (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) (shr_a3s1 (by omega)) P hF_a3_1
    · by_cases hs8 : seedDegree G ≤ 8
      · obtain ⟨P⟩ := piece_of_earlyMem F Crt lo hi noPoleBlock residues prime slope jd2 _ hS_a3_6
          (by dsimp; omega) hs8 (fun sid hsid_in hsid =>
            hAvZero 3 6 ha (by omega) (by omega) sid hsid (hNF_E 1 (by simp) sid hsid_in))
        exact closeAll5 .p9_all5_a3s1 ![5000, 5950, 7800, 15400, 34100]
          (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) (shr_a3s1 (by omega)) P hF_a3_6
      · by_cases hs11 : seedDegree G ≤ 11
        · obtain ⟨P⟩ := piece_of_earlyMem F Crt lo hi noPoleBlock residues prime slope jd2 _ hS_a3_9
            (by dsimp; omega) hs11 (fun sid hsid_in hsid =>
              hAvZero 3 9 ha (by omega) (by omega) sid hsid (hNF_E 2 (by simp) sid hsid_in))
          have hshr9 : ∀ k : Fin 5, Shrunk Crt (word M) k (![4410, 5200, 6820, 13580, 29770] k) G := fun k => by
            fin_cases k
            · exact RescueSrc.shr_a3s9_0_a3 lo hi Crt (word M) phys (hcom 0) (by omega) hw3 (by omega)
            · exact RescueSrc.shr_a3s9_1_a3 lo hi Crt (word M) phys (hcom 1) (by omega) hw3 (by omega)
            · exact RescueSrc.shr_a3s9_2_a3 lo hi Crt (word M) phys (hcom 2) (by omega) hw3 (by omega)
            · exact RescueSrc.shr_a3s9_3_a3 lo hi Crt (word M) phys (hcom 3) (by omega) hw3 (by omega)
            · exact RescueSrc.shr_a3s9_4_a3 lo hi Crt (word M) phys (hcom 4) (by omega) hw3 (by omega)
          exact closeAll5 .p9b_all5_a3s9 ![4410, 5200, 6820, 13580, 29770]
            (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) hshr9 P hF_a3_9
        · by_cases hs14 : seedDegree G ≤ 14
          · obtain ⟨P⟩ := piece_of_earlyMem F Crt lo hi noPoleBlock residues prime slope jd2 _ hS_a3_12
              (by dsimp; omega) hs14 (fun sid hsid_in hsid =>
                hAvZero 3 12 ha (by omega) (by omega) sid hsid (hNF_E 3 (by simp) sid hsid_in))
            have hshr12 : ∀ k : Fin 5, Shrunk Crt (word M) k (![4250, 5000, 6560, 13090, 28640] k) G := fun k => by
              fin_cases k
              · exact RescueSrc.shr_a3s12_0_a3 lo hi Crt (word M) phys (hcom 0) (by omega) hw3 (by omega)
              · exact RescueSrc.shr_a3s12_1_a3 lo hi Crt (word M) phys (hcom 1) (by omega) hw3 (by omega)
              · exact RescueSrc.shr_a3s12_2_a3 lo hi Crt (word M) phys (hcom 2) (by omega) hw3 (by omega)
              · exact RescueSrc.shr_a3s12_3_a3 lo hi Crt (word M) phys (hcom 3) (by omega) hw3 (by omega)
              · exact RescueSrc.shr_a3s12_4_a3 lo hi Crt (word M) phys (hcom 4) (by omega) hw3 (by omega)
            exact closeAll5 .p9b2_all5_a3s12 ![4250, 5000, 6560, 13090, 28640]
              (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) hshr12 P hF_a3_12
          · have hshr15 : ∀ k : Fin 5, Shrunk Crt (word M) k (![4100, 4800, 6300, 12620, 27540] k) G := fun k => by
              fin_cases k
              · exact RescueSrc.shr_a3s15_0_a3 lo hi Crt (word M) phys (hcom 0) (by omega) hw3 (by omega)
              · exact RescueSrc.shr_a3s15_1_a3 lo hi Crt (word M) phys (hcom 1) (by omega) hw3 (by omega)
              · exact RescueSrc.shr_a3s15_2_a3 lo hi Crt (word M) phys (hcom 2) (by omega) hw3 (by omega)
              · exact RescueSrc.shr_a3s15_3_a3 lo hi Crt (word M) phys (hcom 3) (by omega) hw3 (by omega)
              · exact RescueSrc.shr_a3s15_4_a3 lo hi Crt (word M) phys (hcom 4) (by omega) hw3 (by omega)
            by_cases hs17 : seedDegree G ≤ 17
            · obtain ⟨P⟩ := piece_of_earlyMem F Crt lo hi noPoleBlock residues prime slope jd2 _ hS_a3_15
                (by dsimp; omega) hs17 (fun sid hsid_in hsid =>
                  hAvZero 3 15 ha (by omega) (by omega) sid hsid (hNF_E 4 (by simp) sid hsid_in))
              exact closeAll5 .p9c_all5_a3s15 ![4100, 4800, 6300, 12620, 27540]
                (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) hshr15 P hF_a3_15
            · by_cases hs21 : seedDegree G ≤ 21
              · obtain ⟨P⟩ := piece_of_earlyMem F Crt lo hi noPoleBlock residues prime slope jd2 _ hS_a3_18
                  (by dsimp; omega) hs21 (fun sid hsid_in hsid =>
                    hAvZero 3 18 ha (by omega) (by omega) sid hsid (hNF_E 5 (by simp) sid hsid_in))
                exact closeAll5 .p9c_all5_a3s15 ![4100, 4800, 6300, 12620, 27540]
                  (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) hshr15 P hF_a3_18
              · obtain ⟨P⟩ := piece_of_normMem F Crt lo hi noPoleBlock residues prime slope jd2 _ hS_a3_22
                  (by dsimp; omega) hs40 (fun sid hsid_in hsid =>
                    hAvZero 3 22 ha (by omega) (by omega) sid hsid (hNF_N 1 (by simp) sid hsid_in))
                exact closeAll5 .p9c_all5_a3s15 ![4100, 4800, 6300, 12620, 27540]
                  (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) hshr15 P hF_a3_22
  · -- a = 4, s ≤ 34
    have hs34 : seedDegree G ≤ 34 := by
      have := hsmax 3; rw [ha, show forbidCutoff 3 4 = 35 by decide] at this; omega
    by_cases hs9 : seedDegree G ≤ 9
    · obtain ⟨P⟩ := piece_of_earlyMem F Crt lo hi noPoleBlock residues prime slope jd2 _ hS_a4_1
        (by dsimp; omega) hs9 (fun sid hsid_in hsid =>
          hAvZero 4 1 ha sd1 (by omega) sid hsid (hNF_E 6 (by simp) sid hsid_in))
      exact closeAll5 .p9_all5_a3s1 ![5000, 5950, 7800, 15400, 34100]
        (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) (shr_a3s1 (by omega)) P hF_a4_1
    · obtain ⟨P⟩ := piece_of_normMem F Crt lo hi noPoleBlock residues prime slope jd2 _ hS_a4_10
        (by dsimp; omega) hs34 (fun sid hsid_in hsid =>
          hAvZero 4 10 ha (by omega) (by omega) sid hsid (hNF_N 2 (by simp) sid hsid_in))
      exact closeAll5 .p9_all5_a3s1 ![5000, 5950, 7800, 15400, 34100]
        (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) (shr_a3s1 (by omega)) P hF_a4_10
  · -- a = 5, s ≤ 27
    have hs27 : seedDegree G ≤ 27 := by
      have := hsmax 3; rw [ha, show forbidCutoff 3 5 = 28 by decide] at this; omega
    obtain ⟨P⟩ := piece_of_normMem F Crt lo hi noPoleBlock residues prime slope jd2 _ hS_a5_1
      (by dsimp; omega) hs27 (fun sid hsid_in hsid =>
        hAvZero 5 1 ha sd1 (by omega) sid hsid (hNF_N 3 (by simp) sid hsid_in))
    exact closeAll5 .p9_all5_a3s1 ![5000, 5950, 7800, 15400, 34100]
      (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) (shr_a3s1 (by omega)) P hF_a5_1
  · -- a = 6, s ≤ 17
    have hs17 : seedDegree G ≤ 17 := by
      have := hsmax 3; rw [ha, show forbidCutoff 3 6 = 18 by decide] at this; omega
    obtain ⟨P⟩ := piece_of_normMem F Crt lo hi noPoleBlock residues prime slope jd2 _ hS_a6_1
      (by dsimp; omega) hs17 (fun sid hsid_in hsid =>
        hAvZero 6 1 ha sd1 (by omega) sid hsid (hNF_N 4 (by simp) sid hsid_in))
    exact closeAll5 .p9_all5_a3s1 ![5000, 5950, 7800, 15400, 34100]
      (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) (shr_a3s1 (by omega)) P hF_a6_1
  · -- a = 7, s ≤ 1 (from forbidCutoff 1 7 = 2)
    have hs1 : seedDegree G ≤ 1 := by
      have := hsmax 1; rw [ha, show forbidCutoff 1 7 = 2 by decide] at this; omega
    obtain ⟨P⟩ := piece_of_earlyMem F Crt lo hi noPoleBlock residues prime slope jd2 _ hS_a7_1
      (by dsimp; omega) hs1 (fun sid hsid_in hsid =>
        hAvZero 7 1 ha sd1 (by omega) sid hsid (hNF_E 7 (by simp) sid hsid_in))
    exact closeAll5 .p9_all5_a3s1 ![5000, 5950, 7800, 15400, 34100]
      (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> decide) (shr_a3s1 (by omega)) P hF_a7_1

/-! ### 6. Master Near-Model Theorem `Koala6971.Band2295.NearModel.count` -/

theorem count {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    Γ.card ≤ 274817704529640950 := by
  let rg := buildRGS lo hi Crt (word M)
  let m := max5 (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4)
  let part := partOfRGS (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4)
  have hpart_len : part.length = m := by simp [part, partOfRGS, m]
  have hrm : ∀ k : Fin 5, (rg.r k).val ≤ m := fun k => by fin_cases k <;> simp [m, max5]
  have hprops := rgs_props (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4) rg.hrgs
  have hr_vec : ![rg.r 0, rg.r 1, rg.r 2, rg.r 3, rg.r 4] = rg.r := by ext k; fin_cases k <;> rfl
  simp only [hr_vec] at hprops
  obtain ⟨hExSlot, hbit, hbitComp, hnaBit, hnaCount, hhsBit, hcont⟩ := hprops
  -- Choose a canonical representative slot `rep i : Fin 5` for each non-affine class `i < m`
  have hRepEx : ∀ i, i < m → ∃ k : Fin 5, (rg.r k).val = i + 1 := hExSlot
  let rep : ∀ i, i < m → Fin 5 := fun i hi_m => Classical.choose (hRepEx i hi_m)
  have hrep_r : ∀ i (hi_m : i < m), (rg.r (rep i hi_m)).val = i + 1 :=
    fun i hi_m => Classical.choose_spec (hRepEx i hi_m)
  have hrep_na : ∀ i (hi_m : i < m), (rg.hk (rep i hi_m)).isNonaff := fun i hi_m => by
    by_contra hno; have := (rg.hr0 (rep i hi_m)).mpr hno; have := hrep_r i hi_m; omega
  let clsG : ∀ i, i < m → Jet := fun i hi_m => (rg.hk (rep i hi_m)).ex
  -- Extract full physical model & invariants for each class `i < m`
  have clsProps : ∀ i (hi_m : i < m),
      ∃ (phys : HelperPhysicalModel.Model Crt (clsG i hi_m)),
        Prime (clsG i hi_m) ∧ (clsG i hi_m).natDegree = 1 ∧
        2 ≤ jetDegree (clsG i hi_m) ∧ jetDegree (clsG i hi_m) ≤ 7 ∧
        1 ≤ seedDegree (clsG i hi_m) ∧ seedDegree (clsG i hi_m) ≤ 56 ∧
        jetDegree (clsG i hi_m) * (131071 - M.overhead.toNat - 1) ≤
          RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw ∧
        jetDegree (clsG i hi_m) * 128746 - 1 ≤
          RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
    intro i hi_m
    have hna := hrep_na i hi_m
    dsimp only [clsG]
    cases h : rg.hk (rep i hi_m) with
    | unit _ => rw [h] at hna; exact hna.elim
    | aff _ _ _ _ _ _ => rw [h] at hna; exact hna.elim
    | nonaff G phys _ prime slope jd2 jd7 sd1 sd56 _ wtLow wtConst =>
      exact ⟨phys, prime, slope, jd2, jd7, sd1, sd56, wtLow, wtConst⟩
  let clsPhys : ∀ i (hi_m : i < m), HelperPhysicalModel.Model Crt (clsG i hi_m) :=
    fun i hi_m => Classical.choose (clsProps i hi_m)
  have clsSpec := fun i hi_m => Classical.choose_spec (clsProps i hi_m)
  -- Common at every slot `k` with `r k = i + 1`
  have clsCommon : ∀ i (hi_m : i < m) (k : Fin 5), (rg.r k).val = i + 1 →
      Common (evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)) (clsG i hi_m) := by
    intro i hi_m k hrk
    have hnak : (rg.hk k).isNonaff := by
      by_contra hno; have := (rg.hr0 k).mpr hno; omega
    have hass : Associated (rg.hk k).ex (clsG i hi_m) :=
      (rg.hassoc k (rep i hi_m) hnak (hrep_na i hi_m)).mp (Fin.ext (by rw [hrk, hrep_r i hi_m]))
    cases h : rg.hk k with
    | unit _ => rw [h] at hnak; exact hnak.elim
    | aff _ _ _ _ _ _ => rw [h] at hnak; exact hnak.elim
    | nonaff G _ com _ _ _ _ _ _ _ _ _ =>
      rw [h] at hass; exact common_of_associated hass com
  -- `seedDegree (clsG i) ≤ smaxMask part[i] (jetDegree (clsG i))`
  have clsSmax : ∀ i (hi_m : i < m),
      seedDegree (clsG i hi_m) ≤ smaxMask (part[i]'(by omega)) (jetDegree (clsG i hi_m)) := by
    intro i hi_m
    have hsp := clsSpec i hi_m
    apply smaxMask_of_forbid hsp.2.2.2.2.2.1
    intro k hbitk
    have hrk : (rg.r k).val = i + 1 := by
      have := hbit i hi_m k
      rw [beq_iff_eq.mpr hbitk] at this
      exact beq_iff_eq.mp this.symm
    exact forbid_helper lo hi Crt (word M) (clsPhys i hi_m) k (clsCommon i hi_m k hrk)
      hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.2.2.2
  -- `clsG i` avoids `helperBank k` for every `k` with bit `k` set in `31 - part[i]`
  have clsAvoidsH : ∀ i (hi_m : i < m) (k : Fin 5),
      (((31 - part[i]'(by omega)) >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ clsG i hi_m ∣ Q := by
    intro i hi_m k hb
    have hsp := clsSpec i hi_m
    have hner : (rg.r k).val ≠ i + 1 := by
      have := hbitComp i hi_m k
      rw [beq_iff_eq.mpr hb] at this
      exact bne_iff_ne.mp this.symm
    refine avoids_helper_of_not_associated lo hi Crt (word M) k (rg.hk k)
      hsp.1 (by omega) (usesSeed_of_sd1 hsp.2.2.2.2.1) hsp.2.2.1 ?_
    intro G' phys com p' sl' j2 j7 s1 s56 sL wL wC hk_eq ha
    have hnak : (rg.hk k).isNonaff := by rw [hk_eq]; trivial
    have heq : rg.r (rep i hi_m) = rg.r k :=
      (rg.hassoc (rep i hi_m) k (hrep_na i hi_m) hnak).mpr (by rw [hk_eq]; exact ha)
    have : (rg.r k).val = i + 1 := by rw [← hrep_r i hi_m, heq]
    exact hner this
  -- Distinct classes are coprime!
  have clsCoprime : ∀ i j (hi_m : i < m) (hj_m : j < m), i ≠ j → IsRelPrime (clsG i hi_m) (clsG j hj_m) := by
    intro i j hi_m hj_m hne
    refine isRelPrime_of_not_associated (clsSpec i hi_m).1 (clsSpec j hj_m).1 ?_
    intro ha
    have heq := (rg.hassoc (rep i hi_m) (rep j hj_m) (hrep_na i hi_m) (hrep_na j hj_m)).mpr ha
    have := congrArg Fin.val heq
    rw [hrep_r i hi_m, hrep_r j hj_m] at this
    omega
  -- Construct `SlotData`
  let canon : Fin 5 → Jet := fun k =>
    if h0 : (rg.r k).val = 0 then (rg.hk k).ex
    else clsG ((rg.r k).val - 1) (by have := hrm k; omega)
  have hcanon0 : ∀ k : Fin 5, (rg.r k).val = 0 → canon k = (rg.hk k).ex := fun k h0 => by
    dsimp only [canon]; rw [dite_eq_left h0]
  have hcanonP : ∀ k : Fin 5, ∀ hpos : 0 < (rg.r k).val,
      canon k = clsG ((rg.r k).val - 1) (by have := hrm k; omega) := fun k hpos => by
    dsimp only [canon]; rw [dite_eq_right (by omega)]
  let sd : SlotData Crt (word M) := {
    hk := rg.hk
    canon := canon
    hcanon := fun k => by
      cases h : rg.hk k with
      | unit hno =>
        have h0 : (rg.r k).val = 0 := (rg.hr0 k).mpr (by rw [h]; exact id)
        simp [HelperKind.CanonProp, hcanon0 k h0, h, HelperKind.ex]
      | aff G com _ _ _ _ =>
        have h0 : (rg.r k).val = 0 := (rg.hr0 k).mpr (by rw [h]; exact id)
        simp [HelperKind.CanonProp, hcanon0 k h0, h, HelperKind.ex]
      | nonaff G _ _ _ _ _ _ _ _ _ _ _ =>
        have hna : (rg.hk k).isNonaff := by rw [h]; trivial
        have hne : (rg.r k).val ≠ 0 := fun h0 => ((rg.hr0 k).mp h0) hna
        simp only [HelperKind.CanonProp, hcanonP k (by omega)]
        exact clsCommon ((rg.r k).val - 1) (by have := hrm k; omega) k (by omega)
    nonaffPhys := fun k hna => by
      have hne : (rg.r k).val ≠ 0 := fun h0 => ((rg.hr0 k).mp h0) hna
      have hpos : 0 < (rg.r k).val := by omega
      have hlt_k : (rg.r k).val - 1 < m := by have := hrm k; omega
      have hsp := clsSpec ((rg.r k).val - 1) hlt_k
      rw [hcanonP k hpos]
      exact ⟨clsPhys ((rg.r k).val - 1) hlt_k, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.2.2⟩
  }
  -- Heavy bitmask `hmask : ℕ` (`< 2^m`)
  let hmask : ℕ :=
    (List.range m).foldl (fun acc i =>
      if hi : i < m then (if IsHeavy (clsG i hi) then acc ||| (1 <<< i) else acc) else acc) 0
  have hmask_spec : hmask < 1 <<< m ∧
      ∀ i (hi_m : i < m), (((hmask >>> i) &&& 1) == 1) = true ↔ IsHeavy (clsG i hi_m) := by
    have hAux : ∀ t (ht : t ≤ m),
        let hm := (List.range t).foldl (fun acc i =>
          if hi : i < m then (if IsHeavy (clsG i hi) then acc ||| (1 <<< i) else acc) else acc) 0
        hm < 1 <<< t ∧
        ∀ i (hi_m : i < m),
          (((hm >>> i) &&& 1) == 1) = true ↔ (i < t ∧ IsHeavy (clsG i hi_m)) := by
      intro t
      induction t with
      | zero =>
        intro _; refine ⟨by simp, fun i _ => by simp⟩
      | succ t ih =>
        intro ht
        obtain ⟨hlt, hiff⟩ := ih (by omega)
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have ht_m : t < m := by omega
        simp only [ht_m, ↓reduceDIte]
        set prev := (List.range t).foldl (fun acc i =>
          if hi : i < m then (if IsHeavy (clsG i hi) then acc ||| (1 <<< i) else acc) else acc) 0
        split_ifs with hHvy
        · refine ⟨?_, fun i hi_m => ?_⟩
          · have hlt2 : prev < 2 ^ t := by simpa [Nat.shiftLeft_eq] using hlt
            have h1lt : 1 <<< t < 2 ^ (t + 1) := by
              rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
            have hlt_or : prev ||| (1 <<< t) < 2 ^ (t + 1) := by
              apply Nat.or_lt_two_pow
              · exact hlt2.trans (Nat.pow_lt_pow_right (by decide) (by omega))
              · exact h1lt
            simpa [Nat.shiftLeft_eq] using hlt_or
          · have htb : (((prev ||| (1 <<< t)) >>> i) &&& 1 == 1) = true ↔ (prev ||| (1 <<< t)).testBit i = true := by
              rw [beq_iff_eq, testBit_eq_true_iff_bit1]
            rw [htb, Nat.testBit_or, Bool.or_eq_true]
            have htp : prev.testBit i = true ↔ (((prev >>> i) &&& 1) == 1) = true := by
              rw [beq_iff_eq, testBit_eq_true_iff_bit1]
            rw [htp, hiff i hi_m]
            have ht1 : (1 <<< t).testBit i = true ↔ i = t := by
              rw [Nat.testBit_shiftLeft]
              by_cases heq : i = t
              · subst heq; simp
              · constructor
                · intro h
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                  have hpos : 0 < i - t := by omega
                  rcases Nat.exists_eq_succ_of_ne_zero (by omega : i - t ≠ 0) with ⟨d, hd⟩
                  rw [hd] at h; simp [Nat.testBit_succ] at h
                · intro h; exact (heq h).elim
            rw [ht1]
            constructor
            · rintro (⟨h1, h2⟩ | rfl)
              · exact ⟨by omega, h2⟩
              · exact ⟨by omega, hHvy⟩
            · rintro ⟨h1, h2⟩
              by_cases heq : i = t
              · exact Or.inr heq
              · exact Or.inl ⟨by omega, h2⟩
        · refine ⟨?_, fun i hi_m => ?_⟩
          · have hlt2 : prev < 2 ^ t := by simpa [Nat.shiftLeft_eq] using hlt
            have : prev < 2 ^ (t + 1) := hlt2.trans (Nat.pow_lt_pow_right (by decide) (by omega))
            simpa [Nat.shiftLeft_eq] using this
          · rw [hiff i hi_m]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
            · rintro ⟨h1, h2⟩
              by_cases heq : i = t
              · subst heq; exact (hHvy h2).elim
              · exact ⟨by omega, h2⟩
    obtain ⟨hlt, hiff⟩ := hAux m le_rfl
    exact ⟨hlt, fun i hi_m => by simpa [hi_m] using hiff i hi_m⟩
  -- Now split cleanly on `m = 0`, `m = 1`, or `2 ≤ m`!
  by_cases hm0 : m = 0
  · -- Branch `m = 0`: all 5 helpers are unit or affine (`p0_raw` + `5 * affineFee`)!
    have hr_all0 : ∀ k : Fin 5, (rg.r k).val = 0 := fun k => by have := hrm k; omega
    have hna0 : 5 - pop5 (nonaffMask part) = 5 := by
      rw [hnaCount]
      have : (List.finRange 5).filter (fun k => (rg.r k).val == 0) = List.finRange 5 :=
        List.filter_eq_self.mpr (fun k _ => beq_iff_eq.mpr (hr_all0 k))
      rw [this]; decide
    have hfit0 : (let (pc,dc,wc,oC,sC) := profParams .p0_raw; fastFitsAnyBook pc dc wc oC sC (5 * 3616189873447977) 0 0) = true := by
      have h := caseII_sound_fits_all
      simp only [Bool.and_eq_true] at h
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    obtain ⟨R, hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd .p0_raw
      (by decide) (fun h => by simp [profKilledSlot] at h) (fun h => by simp [profKilledSlot] at h)
      (fun h => by cases h) (fun _ h => by simp [profReqT1] at h)
      (fun _ h => by simp [profReqHvy] at h) (fun _ h => by simp [profReqD] at h)
      (fun _ h => by simp [profReq24] at h) (fun _ h => by simp [profReq26] at h) (fun h => by cases h)
    obtain ⟨P⟩ := union_slot_pieces F Crt hi rg.hk rg.r rg.hr0 part m hpart_len hbit hrm hnaCount
      clsG sd.canon hcanon0 hcanonP .p0_raw R hR [] (by simp [hm0]) (fun i hi_m => by omega)
    have hpart_nil : part = [] := List.eq_nil_of_length_eq_zero (by omega)
    have htot : sumBoxes (5 - pop5 (nonaffMask part)) (profKilledSlot .p0_raw) (part.zip []) =
        ⟨5 * 3616189873447977, 0, 0⟩ := by
      rw [hna0, hpart_nil]; rfl
    rw [htot] at P
    exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues P (fitsAnyBook_of_fast hfit0)
  · by_cases hm1 : m = 1
    · -- `m = 1`: single non-affine prime `G := clsG 0`, bitmask `smask := part[0]` (`1 ≤ smask ≤ 31`)!
      have h0m : 0 < m := by omega
      let G := clsG 0 h0m
      have hsp := clsSpec 0 h0m
      let smask := part[0]'(by omega)
      have hpart1 : part = [smask] := by
        cases hp : part with
        | nil => rw [hp] at hpart_len; simp at hpart_len; omega
        | cons a tl =>
          cases tl with
          | nil => simp [smask, hp]
          | cons _ _ => rw [hp] at hpart_len; simp at hpart_len; omega
      have hsm_pos : 1 ≤ smask := by
        have hb := hbit 0 h0m (rep 0 h0m)
        rw [hrep_r 0 h0m, beq_self_eq_true] at hb
        have hb1 : ((smask >>> (rep 0 h0m).val) &&& 1) = 1 := beq_iff_eq.mp hb
        by_contra h0; have : smask = 0 := by omega
        simp [this] at hb1
      have hsm_le31 : smask ≤ 31 := by
        dsimp only [smask, part, partOfRGS]; simp [smaskForPrime]; split_ifs <;> omega
      by_cases hsm31 : smask = 31
      · -- Case II (`smask = 31`, all 5 helpers share `G`)!
        have hcomAll : ∀ k : Fin 5, Common (evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)) G := by
          intro k
          have hrk : (rg.r k).val = 1 := by
            have hb := hbit 0 h0m k
            have hb1 : ((31 >>> k.val) &&& 1 == 1) = true := by fin_cases k <;> decide
            change ((smask >>> k.val) &&& 1 == 1) = ((rg.r k).val == 1) at hb
            rw [hsm31, hb1] at hb
            exact beq_iff_eq.mp hb.symm
          exact clsCommon 0 h0m k hrk
        exact close_caseII F Crt lo hi noPoleBlock noPoleProd residues (clsPhys 0 h0m) hcomAll
          hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.2
      · -- Case I-1 (`1 ≤ smask ≤ 30`)!
        have hsm30 : smask ≤ 30 := by omega
        have hI1 := List.all_eq_true.mp caseI1_all_ok smask
          (List.mem_map.mpr ⟨smask - 1, List.mem_range.mpr (by omega), by omega⟩)
        unfold checkCaseI1One at hI1
        dsimp only at hI1
        have hna_eq : 5 - pop5 (nonaffMask part) = pop5 (31 - smask) := by
          have hna_sm : nonaffMask part = smask := by simp [nonaffMask, hpart1]
          rw [hna_sm]
          have : ∀ s ∈ (List.range 30).map (· + 1), 5 - pop5 s = pop5 (31 - s) := by decide +kernel
          exact this smask (List.mem_map.mpr ⟨smask - 1, List.mem_range.mpr (by omega), by omega⟩)
        have hcls_close (pid : ProfId) (hkill : profKilledSlot pid = none)
            (hnotC2 : pid ≠ .p8_all5_mid ∧ pid ≠ .p9_all5_a3s1 ∧ pid ≠ .p10_all5_a2s1 ∧
              pid ≠ .p10b_all5_a2s25 ∧ pid ≠ .p9b_all5_a3s9 ∧ pid ≠ .p9b2_all5_a3s12 ∧ pid ≠ .p9c_all5_a3s15)
            (hnot37 : pid ≠ .pC_h0_3700_234_26)
            (hT1 : (profReqT1 pid &&& smask) = profReqT1 pid)
            (hHvy : (profReqHvy pid &&& smask) = profReqHvy pid ∧ (profReqHvy pid ≠ 0 → IsHeavy G))
            (hD : (profReqD pid &&& smask) = profReqD pid ∧ (profReqD pid ≠ 0 → isD (jetDegree G) (seedDegree G)))
            (h24 : (profReq24 pid &&& smask) = profReq24 pid ∧ (profReq24 pid ≠ 0 → is24 (jetDegree G) (seedDegree G)))
            (h26 : (profReq26 pid &&& smask) = profReq26 pid ∧ (profReq26 pid ≠ 0 → is26 (jetDegree G) (seedDegree G)))
            {f e v : ℕ} (P : NormalPiece F Crt (zeroSet F G) f e v)
            (hfit : let (pc,dc,wc,oC,sC) := profParams pid;
              fastFitsAnyBook pc dc wc oC sC (pop5 (31 - smask) * 3616189873447977 + f) e v = true) :
            Γ.card ≤ 274817704529640950 := by
          have hk_of_bit (k : Fin 5) {req : ℕ} (hsub : (req &&& smask) = req) (hk : ((req >>> k.val) &&& 1) == 1) :
              (sd.hk k).isNonaff ∧ sd.canon k = G := by
            have hbs := bit_of_sub hsub k hk
            have hrk : (rg.r k).val = 1 := by
              have := hbit 0 h0m k
              change ((smask >>> k.val) &&& 1 == 1) = ((rg.r k).val == 1) at this
              rw [beq_iff_eq.mpr hbs] at this
              exact beq_iff_eq.mp this.symm
            have hna : (sd.hk k).isNonaff := by
              change (rg.hk k).isNonaff; by_contra hno; have := (rg.hr0 k).mpr hno; omega
            exact ⟨hna, by dsimp only [sd]; rw [hcanonP k (by omega)]; simp [G, hrk]⟩
          obtain ⟨R, hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd pid hnotC2
            (fun h => by rw [hkill] at h; cases h) (fun h => by rw [hkill] at h; cases h)
            (fun h => by subst h; simp [profKilledSlot] at hkill)
            (fun k hk => (hk_of_bit k hT1 hk).1)
            (fun k hk => by
              have ⟨hna, hcg⟩ := hk_of_bit k hHvy.1 hk
              have hne0 : profReqHvy pid ≠ 0 := fun h0 => by rw [h0] at hk; simp at hk
              exact ⟨hna, hcg ▸ hHvy.2 hne0⟩)
            (fun k hk => by
              have ⟨hna, hcg⟩ := hk_of_bit k hD.1 hk
              have hne0 : profReqD pid ≠ 0 := fun h0 => by rw [h0] at hk; simp at hk
              exact ⟨hna, hcg ▸ hD.2 hne0⟩)
            (fun k hk => by
              have ⟨hna, hcg⟩ := hk_of_bit k h24.1 hk
              have hne0 : profReq24 pid ≠ 0 := fun h0 => by rw [h0] at hk; simp at hk
              exact ⟨hna, hcg ▸ h24.2 hne0⟩)
            (fun k hk => by
              have ⟨hna, hcg⟩ := hk_of_bit k h26.1 hk
              have hne0 : profReq26 pid ≠ 0 := fun h0 => by rw [h0] at hk; simp at hk
              exact ⟨hna, hcg ▸ h26.2 hne0⟩)
            (fun h => (hnot37 h).elim)
          obtain ⟨Pall⟩ := union_slot_pieces F Crt hi rg.hk rg.r rg.hr0 part m hpart_len hbit hrm hnaCount
            clsG sd.canon hcanon0 hcanonP pid R hR [⟨f, e, v⟩] (by simp [hm1])
            (fun i hi_m => by
              have hi0 : i = 0 := by omega
              subst hi0
              exact ⟨P⟩)
          have htot : sumBoxes (5 - pop5 (nonaffMask part)) (profKilledSlot pid) (part.zip [⟨f, e, v⟩]) =
              ⟨pop5 (31 - smask) * 3616189873447977 + f, e, v⟩ := by
            rw [hna_eq, hkill, hpart1]
            simp [sumBoxes, RescueTables.isKilledSlot]
          rw [htot] at Pall
          exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues Pall (fitsAnyBook_of_fast hfit)
        by_cases hsm1 : smask = 1
        · -- `smask = 1`: kill `H_0` using `p1_killH0`!
          simp only [hsm1, beq_self_eq_true, ↓reduceIte] at hI1
          have hr0_eq : (rg.r 0).val = 1 := by
            have := hbit 0 h0m 0; change ((smask >>> 0) &&& 1 == 1) = ((rg.r 0).val == 1) at this
            rw [hsm1] at this; exact beq_iff_eq.mp (by simpa using this.symm)
          have hna0 : (sd.hk 0).isNonaff := by change (rg.hk 0).isNonaff; by_contra h; have := (rg.hr0 0).mpr h; omega
          have hav01 : ∃ Q ∈ evaluated Crt (word M) (helperBank 1).shape (helperCutoff 1 M.overhead.toNat), ¬ sd.canon 0 ∣ Q := by
            dsimp only [sd]; rw [hcanonP 0 (by omega)]; simp only [hr0_eq, Nat.sub_self]
            exact clsAvoidsH 0 h0m 1 (by change (((31 - smask) >>> 1) &&& 1) = 1; rw [hsm1]; decide)
          obtain ⟨R, hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd .p1_killH0
            (by decide) (fun _ => ⟨hna0, hav01, fun h => by cases h⟩)
            (fun h => by simp [profKilledSlot] at h) (fun h => by cases h)
            (fun _ h => by simp [profReqT1] at h) (fun _ h => by simp [profReqHvy] at h)
            (fun _ h => by simp [profReqD] at h) (fun _ h => by simp [profReq24] at h)
            (fun _ h => by simp [profReq26] at h) (fun h => by cases h)
          have hP4 : Nonempty (NormalPiece F Crt
              (Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0))
              (4 * 3616189873447977) 0 0) := by
            have hAffK (k : Fin 5) (hk0 : k ≠ 0) :
                Nonempty (NormalPiece F Crt (zeroSet F (R.slot k).out.exception) 3616189873447977 0 0) := by
              have hrk0 : (rg.r k).val = 0 := by
                have hb := hbit 0 h0m k; change ((smask >>> k.val) &&& 1 == 1) = ((rg.r k).val == 1) at hb
                have hbit0 : ((1 >>> k.val) &&& 1 == 1) = false := by fin_cases k <;> first | exact (hk0 rfl).elim | decide
                rw [hsm1, hbit0] at hb
                have hne1 : (rg.r k).val ≠ 1 := by simpa using hb.symm
                have := hrm k; omega
              rw [(hR k).2 (by simp [profKilledSlot]; intro h; exact hk0 (Fin.ext h.symm))]
              dsimp only [sd]; rw [hcanon0 k hrk0]
              have hnna := (rg.hr0 k).mp hrk0
              cases hkk : rg.hk k with
              | unit _ => simp [HelperKind.ex, zeroSet_one_empty]; exact ⟨(NormalPiece.empty F Crt).mono Subset.rfl (Nat.zero_le _) le_rfl le_rfl⟩
              | aff G' _ p' sl' jd1' sd56' =>
                simp only [HelperKind.ex]
                have hcard := Band2295.Wide.affine_roots F (filter_subset _ Γ) (hi.trans (by decide))
                  p' sl' jd1' sd56' (fun γ hγ => (mem_filter.mp hγ).2)
                have hfee : Band2295.Wide.affineFee = 3616189873447977 := by decide
                exact ⟨NormalPiece.ofCard F Crt (hfee ▸ hcard)⟩
              | nonaff _ _ _ _ _ _ _ _ _ _ _ _ => rw [hkk] at hnna; exact (hnna trivial).elim
            obtain ⟨P1⟩ := hAffK 1 (by decide)
            obtain ⟨P2⟩ := hAffK 2 (by decide)
            obtain ⟨P3⟩ := hAffK 3 (by decide)
            obtain ⟨P4⟩ := hAffK 4 (by decide)
            refine ⟨((P1.union P2).union (P3.union P4)).mono ?_ (by omega) (by simp) (by simp)⟩
            intro γ hγ; simp only [mem_filter] at hγ
            obtain ⟨hγΓ, k, hk⟩ := hγ
            fin_cases k <;> dsimp only at hk
            · change jetAt (R.slot 0).out.exception (M.label γ) (F.scalar γ) = 0 at hk
              rw [(hR 0).1 rfl, ← eval_toJet, map_one, map_one] at hk; exact (one_ne_zero hk).elim
            · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hγΓ, hk⟩))
            · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hγΓ, hk⟩))
            · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hγΓ, hk⟩))
            · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγΓ, hk⟩))
          obtain ⟨P4⟩ := hP4
          exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues P4
            (fitsAnyBook_of_fast (by simpa [hsm1, pop5, profParams] using hI1))
        · by_cases hsm2 : smask = 2
          · -- `smask = 2`: kill `H_1` using `p2_killH1`!
            simp only [hsm2, beq_self_eq_true, ↓reduceIte] at hI1
            have hr1_eq : (rg.r 1).val = 1 := by
              have := hbit 0 h0m 1; change ((smask >>> 1) &&& 1 == 1) = ((rg.r 1).val == 1) at this
              rw [hsm2] at this; exact beq_iff_eq.mp (by simpa using this.symm)
            have hna1 : (sd.hk 1).isNonaff := by change (rg.hk 1).isNonaff; by_contra h; have := (rg.hr0 1).mpr h; omega
            have hav12 : ∃ Q ∈ evaluated Crt (word M) (helperBank 2).shape (helperCutoff 2 M.overhead.toNat), ¬ sd.canon 1 ∣ Q := by
              dsimp only [sd]; rw [hcanonP 1 (by omega)]; simp only [hr1_eq, Nat.sub_self]
              exact clsAvoidsH 0 h0m 2 (by change (((31 - smask) >>> 2) &&& 1) = 1; rw [hsm2]; decide)
            obtain ⟨R, hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd .p2_killH1
              (by decide) (fun h => by simp [profKilledSlot] at h)
              (fun _ => ⟨hna1, hav12, fun h => (h rfl).elim⟩) (fun h => by cases h)
              (fun _ h => by simp [profReqT1] at h) (fun _ h => by simp [profReqHvy] at h)
              (fun _ h => by simp [profReqD] at h) (fun _ h => by simp [profReq24] at h)
              (fun _ h => by simp [profReq26] at h) (fun h => by cases h)
            have hAffK (k : Fin 5) (hk1 : k ≠ 1) :
                Nonempty (NormalPiece F Crt (zeroSet F (R.slot k).out.exception) 3616189873447977 0 0) := by
              have hrk0 : (rg.r k).val = 0 := by
                have hb := hbit 0 h0m k; change ((smask >>> k.val) &&& 1 == 1) = ((rg.r k).val == 1) at hb
                have hbit0 : ((2 >>> k.val) &&& 1 == 1) = false := by fin_cases k <;> first | exact (hk1 rfl).elim | decide
                rw [hsm2, hbit0] at hb
                have hne1' : (rg.r k).val ≠ 1 := by simpa using hb.symm
                have := hrm k; omega
              rw [(hR k).2 (by simp [profKilledSlot]; intro h; exact hk1 (Fin.ext h.symm))]
              dsimp only [sd]; rw [hcanon0 k hrk0]
              have hnna := (rg.hr0 k).mp hrk0
              cases hkk : rg.hk k with
              | unit _ => simp [HelperKind.ex, zeroSet_one_empty]; exact ⟨(NormalPiece.empty F Crt).mono Subset.rfl (Nat.zero_le _) le_rfl le_rfl⟩
              | aff G' _ p' sl' jd1' sd56' =>
                simp only [HelperKind.ex]
                have hcard := Band2295.Wide.affine_roots F (filter_subset _ Γ) (hi.trans (by decide))
                  p' sl' jd1' sd56' (fun γ hγ => (mem_filter.mp hγ).2)
                have hfee : Band2295.Wide.affineFee = 3616189873447977 := by decide
                exact ⟨NormalPiece.ofCard F Crt (hfee ▸ hcard)⟩
              | nonaff _ _ _ _ _ _ _ _ _ _ _ _ => rw [hkk] at hnna; exact (hnna trivial).elim
            obtain ⟨P0⟩ := hAffK 0 (by decide)
            obtain ⟨P2⟩ := hAffK 2 (by decide)
            obtain ⟨P3⟩ := hAffK 3 (by decide)
            obtain ⟨P4⟩ := hAffK 4 (by decide)
            let Pall : NormalPiece F Crt
                (Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0))
                (4 * 3616189873447977) 0 0 :=
              ((P0.union P2).union (P3.union P4)).mono (fun γ hγ => by
                simp only [mem_filter] at hγ
                obtain ⟨hγΓ, k, hk⟩ := hγ
                fin_cases k <;> dsimp only at hk
                · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hγΓ, hk⟩))
                · change jetAt (R.slot 1).out.exception (M.label γ) (F.scalar γ) = 0 at hk
                  rw [(hR 1).1 rfl, ← eval_toJet, map_one, map_one] at hk; exact (one_ne_zero hk).elim
                · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hγΓ, hk⟩))
                · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hγΓ, hk⟩))
                · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγΓ, hk⟩)))
                (by omega) (by simp) (by simp)
            exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues Pall
              (fitsAnyBook_of_fast (by simpa [hsm2, pop5, profParams] using hI1))
          · -- `smask ≥ 3`: split on `31 - smask ≤ 3` (solo!) vs `4 ≤ 31 - smask` (non-solo!)
            have hne1 : (smask == 1) = false := beq_false_of_ne hsm1
            have hne2 : (smask == 2) = false := beq_false_of_ne hsm2
            simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hI1
            by_cases ham3 : 31 - smask ≤ 3
            · -- Solo Case I-1 (`amask ∈ {1, 2, 3}`)
              simp only [ham3, ↓reduceIte] at hI1
              have ham : 31 - smask = 1 ∨ 31 - smask = 2 ∨ 31 - smask = 3 := by omega
              have hsm_sub : 31 - (31 - smask) = smask := by omega
              obtain ⟨iv, hiv_mem, hiva, hivslo, hivshi, ⟨Piv⟩⟩ :=
                piece_of_solo F Crt lo hi noPoleBlock residues (clsPhys 0 h0m) hsp.1 hsp.2.1
                  hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.2 (31 - smask) ham
                  (by rw [hsm_sub]; exact clsSmax 0 h0m) (clsAvoidsH 0 h0m)
              have hiv_app : iv ∈ soloLightIvls (31 - smask) ++ soloHeavyIvls (31 - smask) smask := by
                by_cases hh : IsHeavy (clsG 0 h0m)
                · simp only [hh, ↓reduceIte, hsm_sub] at hiv_mem; exact List.mem_append_right _ hiv_mem
                · simp only [hh, ↓reduceIte] at hiv_mem; exact List.mem_append_left _ hiv_mem
              have hiv_ok := List.all_eq_true.mp hI1 iv hiv_app
              obtain ⟨pid, hpid_mem, hfit⟩ := List.any_eq_true.mp hiv_ok
              obtain ⟨hpid_solo, hpid_cond⟩ := List.mem_filter.mp hpid_mem
              simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hpid_cond
              obtain ⟨⟨⟨⟨⟨hk_none, hT1⟩, hHvy_c⟩, hD_c⟩, h24_c⟩, h26_c⟩ := hpid_cond
              have hnotAll := List.all_eq_true.mp soundProfs_notC2 pid (List.mem_append_right _ hpid_solo)
              simp only [decide_eq_true_eq] at hnotAll
              have hPairMem : (31 - smask, smask) ∈ ([(1, 30), (2, 29), (3, 28)] : List (ℕ × ℕ)) := by
                rcases ham with h | h | h
                · have hsm : smask = 30 := by omega
                  simp [hsm]
                · have hsm : smask = 29 := by omega
                  simp [hsm]
                · have hsm : smask = 28 := by omega
                  simp [hsm]
              have hFl := flags_of_soloIvl hPairMem hiv_app hiva hivslo
              have h2_G : 2 ≤ jetDegree G := hsp.2.2.1
              have h7_G : jetDegree G ≤ 7 := hsp.2.2.2.1
              have hh_eq : decide (heavyMinOf iv.a ≤ iv.slo) = true → IsHeavy G := by
                intro hmin
                have hmin' : heavyMinOf (jetDegree G) ≤ seedDegree G := by
                  rw [← hiva]; exact (of_decide_eq_true hmin).trans hivslo
                have : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨
                       jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
                rcases this with h | h | h | h | h | h
                · exact Or.inl ⟨by omega, by simpa [h, heavyMinOf] using hmin'⟩
                · exact Or.inr (Or.inl ⟨by omega, by simpa [h, heavyMinOf] using hmin'⟩)
                · exact Or.inr (Or.inr (Or.inl ⟨by omega, by simpa [h, heavyMinOf] using hmin'⟩))
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by simpa [h, heavyMinOf] using hmin'⟩)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by simpa [h, heavyMinOf] using hmin'⟩))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hsp.2.2.2.2.1⟩))))
              exact hcls_close pid hk_none
                ⟨hnotAll.1, hnotAll.2.1, hnotAll.2.2.1, hnotAll.2.2.2.1, hnotAll.2.2.2.2.1, hnotAll.2.2.2.2.2.1, hnotAll.2.2.2.2.2.2.1⟩
                hnotAll.2.2.2.2.2.2.2 hT1
                ⟨by split_ifs at hHvy_c; · exact beq_iff_eq.mp hHvy_c
                    · simp [beq_iff_eq.mp hHvy_c], fun hne0 => by
                  split_ifs at hHvy_c with hh
                  · exact hh_eq hh
                  · exact (hne0 (beq_iff_eq.mp hHvy_c)).elim⟩
                ⟨by split_ifs at hD_c; · exact beq_iff_eq.mp hD_c
                    · simp [beq_iff_eq.mp hD_c], fun hne0 => by
                  split_ifs at hD_c with hf
                  · exact hFl.1 hf
                  · exact (hne0 (beq_iff_eq.mp hD_c)).elim⟩
                ⟨by split_ifs at h24_c; · exact beq_iff_eq.mp h24_c
                    · simp [beq_iff_eq.mp h24_c], fun hne0 => by
                  split_ifs at h24_c with hf
                  · exact hFl.2.1 hf
                  · exact (hne0 (beq_iff_eq.mp h24_c)).elim⟩
                ⟨by split_ifs at h26_c; · exact beq_iff_eq.mp h26_c
                    · simp [beq_iff_eq.mp h26_c], fun hne0 => by
                  split_ifs at h26_c with hf
                  · exact hFl.2.2 hf
                  · exact (hne0 (beq_iff_eq.mp h26_c)).elim⟩
                Piv hfit
            · -- Non-solo Case I-1 (`4 ≤ 31 - smask`)
              simp only [ham3, ↓reduceIte, Bool.and_eq_true] at hI1
              have h2_G : 2 ≤ jetDegree G := hsp.2.2.1
              have h7_G : jetDegree G ≤ 7 := hsp.2.2.2.1
              by_cases hHvy : IsHeavy G
              · have ha_mem : jetDegree G ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) := by
                  have : jetDegree G = 2 ∨ jetDegree G = 3 ∨ jetDegree G = 4 ∨
                         jetDegree G = 5 ∨ jetDegree G = 6 ∨ jetDegree G = 7 := by omega
                  rcases this with h | h | h | h | h | h <;> simp [h]
                have hmin : heavyMinOf (jetDegree G) ≤ smaxMask smask (jetDegree G) :=
                  (heavyMinOf_le_seedDegree hsp.2.2.1 hsp.2.2.2.1 hHvy).trans (clsSmax 0 h0m)
                have hHok := List.all_eq_true.mp hI1.2 (jetDegree G) ha_mem
                simp only [hmin, ↓reduceIte] at hHok
                obtain ⟨pid, hpid_mem, hfit⟩ := List.any_eq_true.mp hHok
                obtain ⟨hpid_ns, hpid_cond⟩ := List.mem_filter.mp hpid_mem
                simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hpid_cond
                obtain ⟨⟨hk_none, hT1⟩, hHvy_sub⟩ := hpid_cond
                have hnotAll := List.all_eq_true.mp soundProfs_notC2 pid (List.mem_append_left _ hpid_ns)
                simp only [decide_eq_true_eq] at hnotAll
                have hreq0 := List.all_eq_true.mp soundNonSoloProfs_req0 pid hpid_ns
                simp only [decide_eq_true_eq] at hreq0
                obtain ⟨Ph⟩ := piece_of_heavy F Crt lo hi noPoleBlock residues hsp.1 hsp.2.1
                  hsp.2.2.1 hsp.2.2.2.1 hHvy smask hsm_pos hsm30 (clsSmax 0 h0m)
                  false false false false (by omega) (clsAvoidsH 0 h0m)
                  (fun h => by cases h) (fun h => by simp at h) (fun h => by simp at h)
                  (fun h => by simp at h) (fun h => by simp at h)
                exact hcls_close pid hk_none
                  ⟨hnotAll.1, hnotAll.2.1, hnotAll.2.2.1, hnotAll.2.2.2.1, hnotAll.2.2.2.2.1, hnotAll.2.2.2.2.2.1, hnotAll.2.2.2.2.2.2.1⟩
                  hnotAll.2.2.2.2.2.2.2 hT1 ⟨hHvy_sub, fun _ => hHvy⟩
                  ⟨by simp [hreq0.1], fun h => (h hreq0.1).elim⟩
                  ⟨by simp [hreq0.2.1], fun h => (h hreq0.2.1).elim⟩
                  ⟨by simp [hreq0.2.2], fun h => (h hreq0.2.2).elim⟩
                  Ph hfit
              · obtain ⟨Pl⟩ := piece_of_light F Crt lo hi noPoleBlock residues (clsPhys 0 h0m)
                  hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.2 hHvy
                  (31 - smask) (by omega) (by omega) false false false (clsAvoidsH 0 h0m)
                  (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
                exact hcls_close .p0_raw rfl (by decide) (by decide) (by simp [profReqT1])
                  ⟨by simp [profReqHvy], fun h => (h rfl).elim⟩ ⟨by simp [profReqD], fun h => (h rfl).elim⟩
                  ⟨by simp [profReq24], fun h => (h rfl).elim⟩ ⟨by simp [profReq26], fun h => (h rfl).elim⟩
                  Pl hI1.1
    · -- Branch `2 ≤ m` (Case I-2: Non-Solo, Solo, & Special Split)!
      have hm2 : 2 ≤ m := by omega
      have hpart_mem : part ∈ allPartitions := rgs_mem_allPartitions (rg.r 0) (rg.r 1) (rg.r 2) (rg.r 3) (rg.r 4) rg.hrgs hm2
      have hsm_bds := allPartitions_sm_bounds hpart_mem
      -- Pair-bank exclusions across all `m` classes (`W4`, `D4`, `P4_20`)
      have hW4_pair : ∀ x (hx : x ∈ List.range m) y (hy : y ∈ List.range m), x ≠ y →
          (∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
            (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179720 M.overhead.toNat 401 - 1), ¬ clsG x (List.mem_range.mp hx) ∣ Q) ∨
          (∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
            (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179720 M.overhead.toNat 401 - 1), ¬ clsG y (List.mem_range.mp hy) ∣ Q) := by
        intro x hx y hy hne
        have hxm := List.mem_range.mp hx; have hym := List.mem_range.mp hy
        have sx := clsSpec x hxm; have sy := clsSpec y hym
        have hwx : 257491 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys x hxm).raw := by
          dsimp only [clsPhys]; have := sx.2.2.2.2.2.2.2; have := Nat.mul_le_mul_right 128746 sx.2.2.1; omega
        have hwy : 257491 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys y hym).raw := by
          dsimp only [clsPhys]; have := sy.2.2.2.2.2.2.2; have := Nat.mul_le_mul_right 128746 sy.2.2.1; omega
        exact PairBanks.avoiding_W4 lo hi Crt (word M) (clsPhys x hxm) (clsPhys y hym)
          sx.1.irreducible sy.1.irreducible (clsCoprime x y hxm hym hne)
          (by omega) (by omega) (usesSeed_of_sd1 sx.2.2.2.2.1) (usesSeed_of_sd1 sy.2.2.2.2.1)
          (by omega) (by omega) (by have := sx.2.2.2.2.1; have := sy.2.2.2.2.1; omega)
      have hD4_pair : ∀ x (hx : x ∈ List.range m) y (hy : y ∈ List.range m), x ≠ y →
          (∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
            (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179720 M.overhead.toNat 555 - 1), ¬ clsG x (List.mem_range.mp hx) ∣ Q) ∨
          (∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
            (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179720 M.overhead.toNat 555 - 1), ¬ clsG y (List.mem_range.mp hy) ∣ Q) := by
        intro x hx y hy hne
        have hxm := List.mem_range.mp hx; have hym := List.mem_range.mp hy
        have sx := clsSpec x hxm; have sy := clsSpec y hym
        have hwx : 257491 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys x hxm).raw := by
          dsimp only [clsPhys]; have := sx.2.2.2.2.2.2.2; have := Nat.mul_le_mul_right 128746 sx.2.2.1; omega
        have hwy : 257491 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys y hym).raw := by
          dsimp only [clsPhys]; have := sy.2.2.2.2.2.2.2; have := Nat.mul_le_mul_right 128746 sy.2.2.1; omega
        exact PairBanks.avoiding_D4 lo hi Crt (word M) (clsPhys x hxm) (clsPhys y hym)
          sx.1.irreducible sy.1.irreducible (clsCoprime x y hxm hym hne)
          (by omega) (by omega) (usesSeed_of_sd1 sx.2.2.2.2.1) (usesSeed_of_sd1 sy.2.2.2.2.1)
          (by omega) (by omega) (by have := sx.2.2.2.2.1; have := sy.2.2.2.2.1; omega)
      have hP4_pair : ∀ x (hx : x ∈ List.range m) y (hy : y ∈ List.range m), x ≠ y →
          (∃ Q ∈ evaluated Crt (word M) HelperForbid.reqP4_20.bank.shape
            (Lower6960.HelperSource.cutoffCount HelperForbid.reqP4_20.bank.shape 179720 M.overhead.toNat 20 - 1), ¬ clsG x (List.mem_range.mp hx) ∣ Q) ∨
          (∃ Q ∈ evaluated Crt (word M) HelperForbid.reqP4_20.bank.shape
            (Lower6960.HelperSource.cutoffCount HelperForbid.reqP4_20.bank.shape 179720 M.overhead.toNat 20 - 1), ¬ clsG y (List.mem_range.mp hy) ∣ Q) := by
        intro x hx y hy hne
        have hxm := List.mem_range.mp hx; have hym := List.mem_range.mp hy
        have sx := clsSpec x hxm; have sy := clsSpec y hym
        have hwx : 257491 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys x hxm).raw := by
          dsimp only [clsPhys]; have := sx.2.2.2.2.2.2.2; have := Nat.mul_le_mul_right 128746 sx.2.2.1; omega
        have hwy : 257491 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys y hym).raw := by
          dsimp only [clsPhys]; have := sy.2.2.2.2.2.2.2; have := Nat.mul_le_mul_right 128746 sy.2.2.1; omega
        exact HelperForbid.avoiding_P4_20 lo hi Crt (word M) (clsPhys x hxm) (clsPhys y hym)
          sx.1.irreducible sy.1.irreducible (clsCoprime x y hxm hym hne)
          (by omega) (by omega) (usesSeed_of_sd1 sx.2.2.2.2.1) (usesSeed_of_sd1 sy.2.2.2.2.1)
          (by omega) (by omega) (by have := sx.2.2.2.2.1; have := sy.2.2.2.2.1; omega)
      have hRangeNe : List.range m ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
      obtain ⟨f_pw4, hfpw4_mem, hW4_av⟩ := exists_atMostOne_fail (List.range m) hRangeNe
        (fun i => if hi : i < m then ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
          (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179720 M.overhead.toNat 401 - 1), ¬ clsG i hi ∣ Q else True)
        (fun x hx y hy hne => by
          have hxm := List.mem_range.mp hx; have hym := List.mem_range.mp hy
          simp only [hxm, hym, ↓reduceDIte]; exact hW4_pair x hx y hy hne)
      obtain ⟨f_pd4, hfpd4_mem, hD4_av⟩ := exists_atMostOne_fail (List.range m) hRangeNe
        (fun i => if hi : i < m then ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
          (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179720 M.overhead.toNat 555 - 1), ¬ clsG i hi ∣ Q else True)
        (fun x hx y hy hne => by
          have hxm := List.mem_range.mp hx; have hym := List.mem_range.mp hy
          simp only [hxm, hym, ↓reduceDIte]; exact hD4_pair x hx y hy hne)
      obtain ⟨f_p4, hfp4_mem, hP4_av⟩ := exists_atMostOne_fail (List.range m) hRangeNe
        (fun i => if hi : i < m then ∃ Q ∈ evaluated Crt (word M) HelperForbid.reqP4_20.bank.shape
          (Lower6960.HelperSource.cutoffCount HelperForbid.reqP4_20.bank.shape 179720 M.overhead.toNat 20 - 1), ¬ clsG i hi ∣ Q else True)
        (fun x hx y hy hne => by
          have hxm := List.mem_range.mp hx; have hym := List.mem_range.mp hy
          simp only [hxm, hym, ↓reduceDIte]; exact hP4_pair x hx y hy hne)
      have hW4_of : ∀ i (hi_m : i < m), i ≠ f_pw4 →
          ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
            (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179720 M.overhead.toNat 401 - 1), ¬ clsG i hi_m ∣ Q := fun i hi_m hne => by
        have h := hW4_av i (List.mem_range.mpr hi_m) hne; simp only [hi_m, ↓reduceDIte] at h; exact h
      have hD4_of : ∀ i (hi_m : i < m), i ≠ f_pd4 →
          ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
            (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179720 M.overhead.toNat 555 - 1), ¬ clsG i hi_m ∣ Q := fun i hi_m hne => by
        have h := hD4_av i (List.mem_range.mpr hi_m) hne; simp only [hi_m, ↓reduceDIte] at h; exact h
      have hP4_of : ∀ i (hi_m : i < m), i ≠ f_p4 →
          ∃ Q ∈ evaluated Crt (word M) HelperForbid.reqP4_20.bank.shape
            (Lower6960.HelperSource.cutoffCount HelperForbid.reqP4_20.bank.shape 179720 M.overhead.toNat 20 - 1), ¬ clsG i hi_m ∣ Q := fun i hi_m hne => by
        have h := hP4_av i (List.mem_range.mpr hi_m) hne; simp only [hi_m, ↓reduceDIte] at h; exact h
      -- Heavy-pair exclusions (`PW5H`, `PD5H`) when `2 ≤ pop5 hmask`
      let hIdxs := (List.range m).filter (fun i => ((hmask >>> i) &&& 1) == 1)
      let lIdxs := (List.range m).filter (fun i => ((hmask >>> i) &&& 1) == 0)
      have hIdxs_ne : 2 ≤ pop5 hmask → hIdxs ≠ [] := by
        intro h2 hnil
        have hlt32 : hmask < 32 := hmask_spec.1.trans_le (by
          have hm5 : m ≤ 5 := by
            dsimp only [m, max5]
            have := (rg.r 0).isLt; have := (rg.r 1).isLt; have := (rg.r 2).isLt
            have := (rg.r 3).isLt; have := (rg.r 4).isLt; omega
          have : 1 <<< m = 2 ^ m := by rw [Nat.shiftLeft_eq, one_mul]
          rw [this]; exact Nat.pow_le_pow_right (by decide) hm5)
        have hpop_eq : pop5 hmask = 0 := by
          have hbit0 : ∀ k < 5, (hmask >>> k) &&& 1 = 0 := by
            intro k hk5
            by_cases hkm : k < m
            · by_contra hne
              have hle1 : (hmask >>> k) &&& 1 ≤ 1 := Nat.and_le_right
              have h1 : (hmask >>> k) &&& 1 = 1 := by omega
              have hmem : k ∈ hIdxs := List.mem_filter.mpr ⟨List.mem_range.mpr hkm, beq_iff_eq.mpr h1⟩
              rw [hnil] at hmem; cases hmem
            · have hlt2m : hmask < 2 ^ m := by simpa [Nat.shiftLeft_eq] using hmask_spec.1
              have : hmask >>> k = 0 := Nat.shiftRight_eq_zero _ _ (hlt2m.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [this]
          unfold pop5
          rw [hbit0 0 (by decide), hbit0 1 (by decide), hbit0 2 (by decide), hbit0 3 (by decide), hbit0 4 (by decide)]
        omega
      have hW5_ex : ∃ f_pw5, (2 ≤ pop5 hmask → f_pw5 ∈ hIdxs ∧
          ∀ i (hi_m : i < m), (((hmask >>> i) &&& 1) == 1) = true → i ≠ f_pw5 →
            ∃ Q ∈ evaluated Crt (word M) RescueSrc.bankPW5H.shape
              (Lower6960.HelperSource.cutoffCount RescueSrc.bankPW5H.shape 179720 M.overhead.toNat 450 - 1), ¬ clsG i hi_m ∣ Q) := by
        by_cases h25 : 2 ≤ pop5 hmask
        · obtain ⟨f, hf, hav⟩ := exists_atMostOne_fail hIdxs (hIdxs_ne h25)
            (fun i => if hi : i < m then ∃ Q ∈ evaluated Crt (word M) RescueSrc.bankPW5H.shape
              (Lower6960.HelperSource.cutoffCount RescueSrc.bankPW5H.shape 179720 M.overhead.toNat 450 - 1), ¬ clsG i hi ∣ Q else True)
            (fun x hx y hy hne => by
              have hxf := List.mem_filter.mp hx; have hyf := List.mem_filter.mp hy
              have hxm := List.mem_range.mp hxf.1; have hym := List.mem_range.mp hyf.1
              simp only [hxm, hym, ↓reduceDIte]
              have sx := clsSpec x hxm; have sy := clsSpec y hym
              exact RescueSrc.avoiding_PW5H_heavy lo hi Crt (word M) (clsPhys x hxm) (clsPhys y hym)
                sx.1.irreducible sy.1.irreducible (clsCoprime x y hxm hym hne)
                (by omega) (by omega) (usesSeed_of_sd1 sx.2.2.2.2.1) (usesSeed_of_sd1 sy.2.2.2.2.1)
                ((hmask_spec.2 x hxm).mp hxf.2) ((hmask_spec.2 y hym).mp hyf.2)
                sx.2.2.2.2.2.2.1 sy.2.2.2.2.2.2.1)
          exact ⟨f, fun _ => ⟨hf, fun i hi_m hih hne => by
            have h := hav i (List.mem_filter.mpr ⟨List.mem_range.mpr hi_m, hih⟩) hne
            simp only [hi_m, ↓reduceDIte] at h; exact h⟩⟩
        · exact ⟨0, fun h => (h25 h).elim⟩
      have hD5_ex : ∃ f_pd5, (2 ≤ pop5 hmask → f_pd5 ∈ hIdxs ∧
          ∀ i (hi_m : i < m), (((hmask >>> i) &&& 1) == 1) = true → i ≠ f_pd5 →
            ∃ Q ∈ evaluated Crt (word M) RescueSrc.bankPD5H.shape
              (Lower6960.HelperSource.cutoffCount RescueSrc.bankPD5H.shape 179720 M.overhead.toNat 600 - 1), ¬ clsG i hi_m ∣ Q) := by
        by_cases h25 : 2 ≤ pop5 hmask
        · obtain ⟨f, hf, hav⟩ := exists_atMostOne_fail hIdxs (hIdxs_ne h25)
            (fun i => if hi : i < m then ∃ Q ∈ evaluated Crt (word M) RescueSrc.bankPD5H.shape
              (Lower6960.HelperSource.cutoffCount RescueSrc.bankPD5H.shape 179720 M.overhead.toNat 600 - 1), ¬ clsG i hi ∣ Q else True)
            (fun x hx y hy hne => by
              have hxf := List.mem_filter.mp hx; have hyf := List.mem_filter.mp hy
              have hxm := List.mem_range.mp hxf.1; have hym := List.mem_range.mp hyf.1
              simp only [hxm, hym, ↓reduceDIte]
              have sx := clsSpec x hxm; have sy := clsSpec y hym
              exact RescueSrc.avoiding_PD5H_heavy lo hi Crt (word M) (clsPhys x hxm) (clsPhys y hym)
                sx.1.irreducible sy.1.irreducible (clsCoprime x y hxm hym hne)
                (by omega) (by omega) (usesSeed_of_sd1 sx.2.2.2.2.1) (usesSeed_of_sd1 sy.2.2.2.2.1)
                ((hmask_spec.2 x hxm).mp hxf.2) ((hmask_spec.2 y hym).mp hyf.2)
                sx.2.2.2.2.2.2.1 sy.2.2.2.2.2.2.1)
          exact ⟨f, fun _ => ⟨hf, fun i hi_m hih hne => by
            have h := hav i (List.mem_filter.mpr ⟨List.mem_range.mpr hi_m, hih⟩) hne
            simp only [hi_m, ↓reduceDIte] at h; exact h⟩⟩
        · exact ⟨0, fun h => (h25 h).elim⟩
      obtain ⟨f_pw5, hW5⟩ := hW5_ex
      obtain ⟨f_pd5, hD5⟩ := hD5_ex
      -- Adjust `f_pw4'`, `f_pd4'` when `2 ≤ pop5 hmask` to match `CaseI2Fast`!
      let f_pw4' := if 2 ≤ pop5 hmask ∧ (((hmask >>> f_pw4) &&& 1) == 1) = true ∧ f_pw4 ≠ f_pw5 then m else f_pw4
      let f_pd4' := if 2 ≤ pop5 hmask ∧ (((hmask >>> f_pd4) &&& 1) == 1) = true ∧ f_pd4 ≠ f_pd5 then m else f_pd4
      have hfpw_cond : if 2 ≤ pop5 hmask then
          f_pw5 ∈ (List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 1) ∧
          f_pw4' ∈ f_pw5 :: part.length :: (List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 0)
          else f_pw4' < part.length := by
        rw [hpart_len]
        split_ifs with h25
        · refine ⟨(hW5 h25).1, ?_⟩
          by_cases hih : (((hmask >>> f_pw4) &&& 1) == 1) = true
          · by_cases heq : f_pw4 = f_pw5
            · have : f_pw4' = f_pw5 := by dsimp only [f_pw4']; rw [ite_eq_right (by intro h; exact h.2.2 heq)]; exact heq
              rw [this]; exact List.mem_cons_self ..
            · have : f_pw4' = m := by dsimp only [f_pw4']; rw [ite_eq_left ⟨h25, hih, heq⟩]
              rw [this]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · have h0 : (((hmask >>> f_pw4) &&& 1) == 0) = true := by
              have hle1 : ((hmask >>> f_pw4) &&& 1) ≤ 1 := Nat.and_le_right
              have hne1 : ((hmask >>> f_pw4) &&& 1) ≠ 1 := fun h => hih (beq_iff_eq.mpr h)
              exact beq_iff_eq.mpr (by omega)
            have : f_pw4' = f_pw4 := by dsimp only [f_pw4']; rw [ite_eq_right (by intro h; exact hih h.2.1)]
            rw [this]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hfpw4_mem, h0⟩))
        · have : f_pw4' = f_pw4 := by dsimp only [f_pw4']; rw [ite_eq_right (by intro h; exact h25 h.1)]
          rw [this]; exact List.mem_range.mp hfpw4_mem
      have hfpd_cond : if 2 ≤ pop5 hmask then
          f_pd5 ∈ (List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 1) ∧
          f_pd4' ∈ f_pd5 :: part.length :: (List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 0)
          else f_pd4' < part.length := by
        rw [hpart_len]
        split_ifs with h25
        · refine ⟨(hD5 h25).1, ?_⟩
          by_cases hih : (((hmask >>> f_pd4) &&& 1) == 1) = true
          · by_cases heq : f_pd4 = f_pd5
            · have : f_pd4' = f_pd5 := by dsimp only [f_pd4']; rw [ite_eq_right (by intro h; exact h.2.2 heq)]; exact heq
              rw [this]; exact List.mem_cons_self ..
            · have : f_pd4' = m := by dsimp only [f_pd4']; rw [ite_eq_left ⟨h25, hih, heq⟩]
              rw [this]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · have h0 : (((hmask >>> f_pd4) &&& 1) == 0) = true := by
              have hle1 : ((hmask >>> f_pd4) &&& 1) ≤ 1 := Nat.and_le_right
              have hne1 : ((hmask >>> f_pd4) &&& 1) ≠ 1 := fun h => hih (beq_iff_eq.mpr h)
              exact beq_iff_eq.mpr (by omega)
            have : f_pd4' = f_pd4 := by dsimp only [f_pd4']; rw [ite_eq_right (by intro h; exact hih h.2.1)]
            rw [this]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hfpd4_mem, h0⟩))
        · have : f_pd4' = f_pd4 := by dsimp only [f_pd4']; rw [ite_eq_right (by intro h; exact h25 h.1)]
          rw [this]; exact List.mem_range.mp hfpd4_mem
      -- Note: for any `i < m` where `¬(2 ≤ pop5 hmask ∧ i heavy ∧ i ≠ f_pw5)`, `i ≠ f_pw4' → i ≠ f_pw4`!
      have hW4_of' (i : ℕ) (hi_m : i < m) (hcond : ¬(2 ≤ pop5 hmask ∧ (((hmask >>> i) &&& 1) == 1) = true ∧ i ≠ f_pw5))
          (hne : i ≠ f_pw4') :
          ∃ Q ∈ evaluated Crt (word M) PairBanks.reqW4.bank.shape
            (Lower6960.HelperSource.cutoffCount PairBanks.reqW4.bank.shape 179720 M.overhead.toNat 401 - 1), ¬ clsG i hi_m ∣ Q := by
        apply hW4_of i hi_m
        intro heq; subst heq
        have : f_pw4' = i := by dsimp only [f_pw4']; rw [ite_eq_right hcond]
        exact hne this.symm
      have hD4_of' (i : ℕ) (hi_m : i < m) (hcond : ¬(2 ≤ pop5 hmask ∧ (((hmask >>> i) &&& 1) == 1) = true ∧ i ≠ f_pd5))
          (hne : i ≠ f_pd4') :
          ∃ Q ∈ evaluated Crt (word M) PairBanks.reqD4.bank.shape
            (Lower6960.HelperSource.cutoffCount PairBanks.reqD4.bank.shape 179720 M.overhead.toNat 555 - 1), ¬ clsG i hi_m ∣ Q := by
        apply hD4_of i hi_m
        intro heq; subst heq
        have : f_pd4' = i := by dsimp only [f_pd4']; rw [ite_eq_right hcond]
        exact hne this.symm
      let pw5' := if 2 ≤ pop5 hmask then f_pw5 else 0
      let pd5' := if 2 ≤ pop5 hmask then f_pd5 else 0
      by_cases hns : hasSoloPrime part hmask f_pw4' f_pd4' pw5' pd5' = false
      · -- **CASE I-2 NON-SOLO** (ALL 171 PARTITIONS via `CaseI2Verify.allPartitions_fast_ok`!)
        have hFastOk := allPartitions_fast_ok part hpart_mem
        have hPiece_i : ∀ i (hi_m : i < m),
            ∃ tb ∈ (nonSoloCandsNoP4 part hmask f_pw4' f_pd4' pw5' pd5')[i]'(by simp [nonSoloCandsNoP4, hpart_len, hi_m]),
              (6 ≤ tb.tag → 6 ≤ jetDegree (clsG i hi_m)) ∧ tb.flags = 0 ∧
              Nonempty (NormalPiece F Crt (zeroSet F (clsG i hi_m)) tb.box.f tb.box.e tb.box.v) := by
          intro i hi_m
          have hsp := clsSpec i hi_m
          obtain ⟨hsm1, hsm30⟩ := hsm_bds (part[i]'(by omega)) (List.getElem_mem (by omega))
          simp only [nonSoloCandsNoP4, List.getElem_map, List.getElem_zip, List.getElem_range]
          by_cases hih : (((hmask >>> i) &&& 1) == 1) = true
          · -- Heavy class `i`!
            have hHvy : IsHeavy (clsG i hi_m) := (hmask_spec.2 i hi_m).mp hih
            have hmin : heavyMinOf (jetDegree (clsG i hi_m)) ≤ smaxMask (part[i]'(by omega)) (jetDegree (clsG i hi_m)) :=
              (heavyMinOf_le_seedDegree hsp.2.2.1 hsp.2.2.2.1 hHvy).trans (clsSmax i hi_m)
            simp only [hih, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hu5 : (decide (2 ≤ pop5 hmask) && (i != pw5' || i != pd5')) = true
            · simp only [hu5, ↓reduceIte]
              have hu5' := Bool.and_eq_true_iff.mp hu5
              have h25 : 2 ≤ pop5 hmask := of_decide_eq_true hu5'.1
              have hor : i ≠ f_pw5 ∨ i ≠ f_pd5 := by
                have := hu5'.2; simp only [pw5', pd5', h25, ↓reduceIte, Bool.or_eq_true, bne_iff_ne] at this; exact this
              have hnotSolo_i : ¬(31 - part[i]'(by omega) ≤ 3 ∧ (i != pw5') = false ∧ (i != pd5') = false) := by
                rintro ⟨_, h1, h2⟩
                simp only [pw5', pd5', h25, ↓reduceIte, bne_eq_false_iff_eq] at h1 h2
                rcases hor with h | h <;> exact h (by assumption)
              obtain ⟨Ph⟩ := piece_of_heavy F Crt lo hi noPoleBlock residues hsp.1 hsp.2.1
                hsp.2.2.1 hsp.2.2.2.1 hHvy (part[i]'(by omega)) hsm1 hsm30 (clsSmax i hi_m)
                false (i != pw5') (i != pd5') true hnotSolo_i (clsAvoidsH i hi_m)
                (fun h => by cases h)
                (fun h => by
                  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.true_and, Bool.or_eq_false_iff] at h
                  have := h.1; rw [h.2.1] at this; cases this)
                (fun h => by
                  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.true_and, Bool.or_eq_false_iff] at h
                  have := h.1; rw [h.2.2] at this; cases this)
                (fun h => by
                  have hne : i ≠ f_pw5 := by
                    have h1 := (Bool.and_eq_true_iff.mp h).1
                    simpa [pw5', h25] using h1
                  exact (hW5 h25).2 i hi_m hih hne)
                (fun h => by
                  have hne : i ≠ f_pd5 := by
                    have h1 := (Bool.and_eq_true_iff.mp h).1
                    simpa [pd5', h25] using h1
                  exact (hD5 h25).2 i hi_m hih hne)
              let r := heavyLookup (31 - part[i]'(by omega)) false (i != pw5') (i != pd5') true (jetDegree (clsG i hi_m)) (smaxMask (part[i]'(by omega)) (jetDegree (clsG i hi_m)))
              refine ⟨⟨jetDegree (clsG i hi_m), ⟨r.fee, r.eStop, r.vStop⟩, 0⟩, ?_, fun h => h, rfl, ⟨Ph⟩⟩
              refine List.mem_filterMap.mpr ⟨jetDegree (clsG i hi_m), ?_, by simp [hmin, r]⟩
              have : jetDegree (clsG i hi_m) = 2 ∨ jetDegree (clsG i hi_m) = 3 ∨ jetDegree (clsG i hi_m) = 4 ∨
                     jetDegree (clsG i hi_m) = 5 ∨ jetDegree (clsG i hi_m) = 6 ∨ jetDegree (clsG i hi_m) = 7 := by omega
              rcases this with h | h | h | h | h | h <;> simp [h]
            · simp only [hu5, Bool.false_eq_true, ↓reduceIte]
              have hnotSolo_i : ¬(31 - part[i]'(by omega) ≤ 3 ∧ (i != f_pw4') = false ∧ (i != f_pd4') = false) := by
                rintro ⟨h3, h1, h2⟩
                have hf1 : (i == f_pw4') = true := by simpa [bne] using h1
                have hf2 : (i == f_pd4') = true := by simpa [bne] using h2
                have hu_ok : (!decide (2 ≤ pop5 hmask) || ((i == pw5') && (i == pd5'))) = true := by
                  by_cases h25 : 2 ≤ pop5 hmask
                  · have hnot : ¬((i != pw5' || i != pd5') = true) :=
                      fun h => hu5 (by rw [Bool.and_eq_true]; exact ⟨decide_eq_true h25, h⟩)
                    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hnot
                    rw [← hnot.1, ← hnot.2]; simp [h25]
                  · simp [h25]
                have hzip : (part[i]'(by omega), i) ∈ part.zip (List.range part.length) := by
                  have hzi : i < (part.zip (List.range part.length)).length := by simp [hpart_len, hi_m]
                  have := List.getElem_mem hzi; simpa [List.getElem_zip] using this
                have hany : hasSoloPrime part hmask f_pw4' f_pd4' pw5' pd5' = true := by
                  unfold hasSoloPrime
                  refine List.any_eq_true.mpr ⟨(part[i]'(by omega), i), hzip, ?_⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨⟨⟨⟨hih, hf1⟩, hf2⟩, hu_ok⟩, h3⟩
                rw [hns] at hany; cases hany
              have hnc_w : ¬(2 ≤ pop5 hmask ∧ (((hmask >>> i) &&& 1) == 1) = true ∧ i ≠ f_pw5) := by
                rintro ⟨h25, _, hne⟩; exact hu5 (by simp [pw5', h25, hne])
              have hnc_d : ¬(2 ≤ pop5 hmask ∧ (((hmask >>> i) &&& 1) == 1) = true ∧ i ≠ f_pd5) := by
                rintro ⟨h25, _, hne⟩; exact hu5 (by simp [pd5', h25, hne])
              obtain ⟨Ph⟩ := piece_of_heavy F Crt lo hi noPoleBlock residues hsp.1 hsp.2.1
                hsp.2.2.1 hsp.2.2.2.1 hHvy (part[i]'(by omega)) hsm1 hsm30 (clsSmax i hi_m)
                false (i != f_pw4') (i != f_pd4') false hnotSolo_i (clsAvoidsH i hi_m)
                (fun h => by cases h)
                (fun h => hW4_of' i hi_m hnc_w (bne_iff_ne.mp (by simpa using h)))
                (fun h => hD4_of' i hi_m hnc_d (bne_iff_ne.mp (by simpa using h)))
                (fun h => by simp at h) (fun h => by simp at h)
              let r := heavyLookup (31 - part[i]'(by omega)) false (i != f_pw4') (i != f_pd4') false (jetDegree (clsG i hi_m)) (smaxMask (part[i]'(by omega)) (jetDegree (clsG i hi_m)))
              refine ⟨⟨jetDegree (clsG i hi_m), ⟨r.fee, r.eStop, r.vStop⟩, 0⟩, ?_, fun h => h, rfl, ⟨Ph⟩⟩
              refine List.mem_filterMap.mpr ⟨jetDegree (clsG i hi_m), ?_, by simp [hmin, r]⟩
              have : jetDegree (clsG i hi_m) = 2 ∨ jetDegree (clsG i hi_m) = 3 ∨ jetDegree (clsG i hi_m) = 4 ∨
                     jetDegree (clsG i hi_m) = 5 ∨ jetDegree (clsG i hi_m) = 6 ∨ jetDegree (clsG i hi_m) = 7 := by omega
              rcases this with h | h | h | h | h | h <;> simp [h]
          · -- Light class `i`!
            have hnH : ¬ IsHeavy (clsG i hi_m) := fun h => hih ((hmask_spec.2 i hi_m).mpr h)
            simp only [hih, Bool.not_false, ↓reduceIte]
            have hnc_w : ¬(2 ≤ pop5 hmask ∧ (((hmask >>> i) &&& 1) == 1) = true ∧ i ≠ f_pw5) := fun ⟨_, h, _⟩ => hih h
            have hnc_d : ¬(2 ≤ pop5 hmask ∧ (((hmask >>> i) &&& 1) == 1) = true ∧ i ≠ f_pd5) := fun ⟨_, h, _⟩ => hih h
            obtain ⟨Pl⟩ := piece_of_light F Crt lo hi noPoleBlock residues (clsPhys i hi_m)
              hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.2 hnH
              (31 - part[i]'(by omega)) (by omega) (by omega) false (i != f_pw4') (i != f_pd4')
              (clsAvoidsH i hi_m) (fun h => by cases h)
              (fun h => hW4_of' i hi_m hnc_w (bne_iff_ne.mp h))
              (fun h => hD4_of' i hi_m hnc_d (bne_iff_ne.mp h))
            exact ⟨⟨0, ⟨(lightLookup (31 - part[i]'(by omega)) false (i != f_pw4') (i != f_pd4')).fee, 0, 0⟩, 0⟩,
              List.mem_singleton_self _, fun h => by dsimp only at h; omega, rfl, ⟨Pl⟩⟩
        let tbOf : ∀ i, i < m → TagBox := fun i hi_m => Classical.choose (hPiece_i i hi_m)
        have htbSpec := fun i hi_m => Classical.choose_spec (hPiece_i i hi_m)
        let xs : List TagBox := (List.range m).attach.map (fun ⟨i, hi⟩ => tbOf i (List.mem_range.mp hi))
        have hxlen : xs.length = m := by simp [xs]
        have hxs_get : ∀ i (hi_m : i < m), xs[i]'(by omega) = tbOf i hi_m := by
          intro i hi_m; simp [xs]
        obtain ⟨pid, hpid_mem, hclose⟩ := exists_prof_of_checkPartFast part hsm_bds hFastOk hmask
          (by simpa [hpart_len] using hmask_spec.1) f_pw4' f_pd4' f_pw5 f_pd5 hfpw_cond hfpd_cond hns
          xs (by omega) (fun i h1 h2 => by
            have hi_m : i < m := by omega
            rw [hxs_get i hi_m]; exact (htbSpec i hi_m).1)
        obtain ⟨hpid_ns, hallow⟩ := List.mem_filter.mp hpid_mem
        have hnotAll := List.all_eq_true.mp soundProfs_notC2 pid (List.mem_append_left _ hpid_ns)
        simp only [decide_eq_true_eq] at hnotAll
        have hreq0 := List.all_eq_true.mp soundNonSoloProfs_req0 pid hpid_ns
        simp only [decide_eq_true_eq] at hreq0
        exact close_from_profCloses F Crt lo hi noPoleBlock noPoleProd residues rg m rfl part rfl
          hmask hmask_spec.1 clsG sd hcanon0 hcanonP rfl hmask_spec.2 xs hxlen
          (fun i hi_m => by rw [hxs_get i hi_m]; exact (htbSpec i hi_m).2.2.2)
          (fun i hi_m => by rw [hxs_get i hi_m]; exact (htbSpec i hi_m).2.1)
          (fun i hi_m => by
            rw [hxs_get i hi_m, (htbSpec i hi_m).2.2.1]
            exact ⟨fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩)
          pid ⟨hnotAll.1, hnotAll.2.1, hnotAll.2.2.1, hnotAll.2.2.2.1, hnotAll.2.2.2.2.1, hnotAll.2.2.2.2.2.1, hnotAll.2.2.2.2.2.2.1⟩
          hnotAll.2.2.2.2.2.2.2 ⟨by simp [hreq0.1], by simp [hreq0.2.1], by simp [hreq0.2.2]⟩ hallow hclose
      · -- **CASE I-2 SOLO** (`hasSoloPrime = true` → `part ∈ soloPartitions`!)
        have hhs_true : hasSoloPrime part hmask f_pw4' f_pd4' pw5' pd5' = true := by
          cases h : hasSoloPrime part hmask f_pw4' f_pd4' pw5' pd5'
          · exact (hns h).elim
          · rfl
        have hsolo_part : part ∈ soloPartitions :=
          solo_part_mem_soloPartitions part hpart_mem hmask f_pw4' f_pd4' pw5' pd5' hhs_true
        -- Extract the unique solo class index `i_solo < m`!
        unfold hasSoloPrime at hhs_true
        obtain ⟨⟨sm_s, i_s⟩, hzip_s, hcond_s⟩ := List.any_eq_true.mp hhs_true
        obtain ⟨i_solo, hj_s, hjeq_s⟩ := List.mem_iff_getElem.mp hzip_s
        simp only [List.length_zip, List.length_range, min_self, List.getElem_zip, List.getElem_range] at hj_s hjeq_s
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjeq_s
        have his_m : i_solo < m := by omega
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond_s
        obtain ⟨⟨⟨⟨hs_ih, hs_w4⟩, hs_d4⟩, hs_u5⟩, hs_am3⟩ := hcond_s
        -- Note `i_solo = f_pw4' = f_pd4'` (and `= f_pw5 = f_pd5` when `2 ≤ pop5 hmask`), so `f_pw = f_pd = i_solo`!
        have hs_w4_orig : f_pw4 = i_solo := by
          by_cases h25 : 2 ≤ pop5 hmask
          · simp only [h25, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hs_u5
            have hpw5 : i_solo = f_pw5 := by simpa [pw5', h25] using hs_u5.1
            by_cases hcond : 2 ≤ pop5 hmask ∧ (((hmask >>> f_pw4) &&& 1) == 1) = true ∧ f_pw4 ≠ f_pw5
            · have : f_pw4' = m := by dsimp only [f_pw4']; rw [ite_eq_left hcond]
              omega
            · have : f_pw4' = f_pw4 := by dsimp only [f_pw4']; rw [ite_eq_right hcond]
              omega
          · have : f_pw4' = f_pw4 := by dsimp only [f_pw4']; rw [ite_eq_right (by intro h; exact h25 h.1)]
            omega
        have hs_d4_orig : f_pd4 = i_solo := by
          by_cases h25 : 2 ≤ pop5 hmask
          · simp only [h25, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hs_u5
            by_cases hcond : 2 ≤ pop5 hmask ∧ (((hmask >>> f_pd4) &&& 1) == 1) = true ∧ f_pd4 ≠ f_pd5
            · have : f_pd4' = m := by dsimp only [f_pd4']; rw [ite_eq_left hcond]
              omega
            · have : f_pd4' = f_pd4 := by dsimp only [f_pd4']; rw [ite_eq_right hcond]
              omega
          · have : f_pd4' = f_pd4 := by dsimp only [f_pd4']; rw [ite_eq_right (by intro h; exact h25 h.1)]
            omega
        have hs_w5_eq : 2 ≤ pop5 hmask → f_pw5 = i_solo := fun h25 => by
          simp only [h25, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hs_u5
          simpa [pw5', h25] using hs_u5.1.symm
        have hs_d5_eq : 2 ≤ pop5 hmask → f_pd5 = i_solo := fun h25 => by
          simp only [h25, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hs_u5
          simpa [pd5', h25] using hs_u5.2.symm
        -- Check the unique 2-interval special split: `part = [1, 28] ∧ hmask = 3 ∧ G₁ has (a = 2, s = 26)`!
        by_cases hSpec : part = [1, 28] ∧ hmask = 3 ∧ jetDegree (clsG i_solo his_m) = 2 ∧ seedDegree (clsG i_solo his_m) = 26
        · -- **SPECIAL SPLIT (`part = [1, 28], hmask = 3, a₁ = 2, s₁ = 26`)**!
          obtain ⟨hp128, hhm3, ha1_2, hs1_26⟩ := hSpec
          have hm_2 : m = 2 := by rw [← hpart_len, hp128]; rfl
          have hi_solo_1 : i_solo = 1 := by
            have h0 : ¬(31 - part[0]'(by omega) ≤ 3) := by simp [hp128]
            have : i_solo = 0 ∨ i_solo = 1 := by omega
            rcases this with rfl | rfl
            · exact (h0 hs_am3).elim
            · rfl
          have h0m : 0 < m := by omega
          have h1m : 1 < m := by omega
          have hsp0 := clsSpec 0 h0m
          have hsp1 := clsSpec 1 h1m
          have ha1 : jetDegree (clsG 1 h1m) = 2 := by simpa [hi_solo_1] using ha1_2
          have hs1 : seedDegree (clsG 1 h1m) = 26 := by simpa [hi_solo_1] using hs1_26
          have hHvy0 : IsHeavy (clsG 0 h0m) := (hmask_spec.2 0 h0m).mp (by rw [hhm3]; decide)
          have h25 : 2 ≤ pop5 hmask := by rw [hhm3]; decide
          have h0_w5 := (hW5 h25).2 0 h0m (by rw [hhm3]; decide) (by rw [hs_w5_eq h25, hi_solo_1]; decide)
          have h0_d5 := (hD5 h25).2 0 h0m (by rw [hhm3]; decide) (by rw [hs_d5_eq h25, hi_solo_1]; decide)
          have h0_avH : ∀ k : Fin 5, (((30 : ℕ) >>> k.val) &&& 1) = 1 →
              ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ clsG 0 h0m ∣ Q := fun k hk =>
            clsAvoidsH 0 h0m k (by simpa [hp128] using hk)
          have h1_avH : ∀ k : Fin 5, (((3 : ℕ) >>> k.val) &&& 1) = 1 →
              ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ clsG 1 h1m ∣ Q := fun k hk =>
            clsAvoidsH 1 h1m k (by simpa [hp128] using hk)
          -- Extract all 7 certified specs from `specialSplit_specs_valid` and all 10 arithmetic fits from `specialSplit_holds`
          have hSS := specialSplit_specs_valid
          simp only [Bool.and_eq_true] at hSS
          obtain ⟨⟨⟨⟨⟨⟨hS1, hS2⟩, hS3⟩, hS4⟩, hS5⟩, hS6⟩, hS7⟩ := hSS
          have hSH := specialSplit_holds
          unfold specialSplit_ok at hSH
          simp only [Bool.and_eq_true] at hSH
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hF1, hF2⟩, hF3⟩, hF4⟩, hF5⟩, hF6⟩, hF7⟩, hF8⟩, hF9⟩, hF10⟩ := hSH
          -- Piece for class 1 (`a = 2, s = 26`, norm idx 121):
          have hP1_ne : Nonempty (NormalPiece F Crt (zeroSet F (clsG 1 h1m)) 2250283105683282 217 3404) :=
            piece_of_normMem F Crt lo hi noPoleBlock residues hsp1.1 hsp1.2.1 hsp1.2.2.1 _ hS1
              (by dsimp; omega) (by dsimp; omega) (fun sid _ hsid => by
                rcases Bool.or_eq_true_iff.mp hsid with hst | hso
                · exact avoids_stageAllowed hi Crt (word M) 3 false false false false h1_avH
                    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
                    (fun h => by cases h) (fun h => by cases h) hst
                · have hso' : soloAllowed 3 2 26 sid = true := by simpa using hso
                  exact avoids_soloAllowed lo hi Crt (word M) (clsPhys 1 h1m) hsp1.1 hsp1.2.1
                    hsp1.2.2.1 hsp1.2.2.2.1 hsp1.2.2.2.2.1 hsp1.2.2.2.2.2.2.2 3 2 26 ha1 (by omega) h1_avH
                    (by omega) hso' (fun h => by subst h; simp [soloAllowed] at hso')
                    (fun h => by subst h; simp [soloAllowed] at hso'))
          obtain ⟨P1⟩ := hP1_ne
          -- Helper to close either `pC_h0H_234_26` or `pC_h0_3700_234_26` given `P0`!
          have hStage0 : ∀ sid, stageAllowed 30 false true true true sid = true →
              ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
                (Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179720 M.overhead.toNat (stageOfId sid).2 - 1), ¬ clsG 0 h0m ∣ Q := fun sid hsid =>
            avoids_stageAllowed hi Crt (word M) 30 false true true true h0_avH
              (fun h => by cases h) (fun h => by simp at h) (fun h => by simp at h)
              (fun _ => h0_w5) (fun _ => h0_d5) hsid
          have hExtraPiece (e : NormalEntry) (heok : e.ok = true)
              (hids : e.ids = [.h0 1, .hR 2, .hR 3, .hR 4, .w5, .d5])
              (ha_le : jetDegree (clsG 0 h0m) ≤ e.a) (hs_le : seedDegree (clsG 0 h0m) ≤ e.s) :
              Nonempty (NormalPiece F Crt (zeroSet F (clsG 0 h0m)) e.fee e.eStop e.vStop) := by
            apply normal_piece_of_spec F Crt e.toSpec heok lo hi noPoleBlock residues hsp0.1 hsp0.2.1 ha_le hs_le
            intro st hst
            obtain ⟨sid, hsid, rfl⟩ := List.mem_map.mp hst
            rw [hids] at hsid
            exact hStage0 sid (by rcases List.mem_cons.mp hsid with rfl | h <;> first | decide | (
              rcases List.mem_cons.mp h with rfl | h <;> first | decide | (
              rcases List.mem_cons.mp h with rfl | h <;> first | decide | (
              rcases List.mem_cons.mp h with rfl | h <;> first | decide | (
              rcases List.mem_cons.mp h with rfl | h <;> first | decide | (
              rcases List.mem_cons.mp h with rfl | h <;> first | decide | cases h))))))
          have hp0_eq : part[0]'(by omega) = 1 := by simp [hp128]
          have hp1_eq : part[1]'(by omega) = 28 := by simp [hp128]
          have closeSpec (pid : ProfId) (hpid : pid = .pC_h0H_234_26 ∨ pid = .pC_h0_3700_234_26)
              (h37 : pid = .pC_h0_3700_234_26 → Shrunk Crt (word M) 0 3700 (clsG 0 h0m))
              {f0 e0 v0 : ℕ} (P0 : NormalPiece F Crt (zeroSet F (clsG 0 h0m)) f0 e0 v0)
              (hfit : let (pc,dc,wc,oC,sC) := profParams pid;
                fastFitsAnyBook pc dc wc oC sC (3616189873447977 + f0 + 2250283105683282) (e0 + 217) (v0 + 3404) = true) :
              Γ.card ≤ 274817704529640950 := by
            have hr0_1 : (rg.r 0).val = 1 := by
              have := hbit 0 h0m 0; rw [hp0_eq] at this; exact beq_iff_eq.mp (by simpa using this.symm)
            have hcanon0_eq : sd.canon 0 = clsG 0 h0m := by dsimp only [sd]; rw [hcanonP 0 (by omega)]; simp [hr0_1]
            have h234 (k : Fin 5) (hk : ((28 >>> k.val) &&& 1) == 1) : (sd.hk k).isNonaff ∧ sd.canon k = clsG 1 h1m := by
              have hrk : (rg.r k).val = 2 := by
                have := hbit 1 h1m k; rw [hp1_eq] at this
                rw [hk] at this; exact beq_iff_eq.mp this.symm
              exact ⟨by change (rg.hk k).isNonaff; by_contra h; have := (rg.hr0 k).mpr h; omega,
                     by dsimp only [sd]; rw [hcanonP k (by omega)]; simp [hrk]⟩
            obtain ⟨R, hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd pid
              (by rcases hpid with rfl | rfl <;> decide)
              (fun h => by rcases hpid with rfl | rfl <;> simp [profKilledSlot] at h)
              (fun h => by rcases hpid with rfl | rfl <;> simp [profKilledSlot] at h)
              (fun h => by rcases hpid with rfl | rfl <;> cases h)
              (fun _ h => by rcases hpid with rfl | rfl <;> simp [profReqT1] at h)
              (fun k hk => by
                rcases hpid with rfl | rfl
                · have hk0 : k = 0 := by fin_cases k <;> simp [profReqHvy] at hk ⊢
                  subst hk0
                  exact ⟨by change (rg.hk 0).isNonaff; by_contra h; have := (rg.hr0 0).mpr h; omega,
                         hcanon0_eq ▸ hHvy0⟩
                · simp [profReqHvy] at hk)
              (fun _ h => by rcases hpid with rfl | rfl <;> simp [profReqD] at h)
              (fun _ h => by rcases hpid with rfl | rfl <;> simp [profReq24] at h)
              (fun k hk => by
                have hk28 : ((28 >>> k.val) &&& 1) == 1 := by rcases hpid with rfl | rfl <;> exact hk
                obtain ⟨hna, hc⟩ := h234 k hk28
                exact ⟨hna, by rw [hc, ha1, hs1]; exact Or.inl ⟨rfl, le_rfl⟩⟩)
              (fun h => hcanon0_eq ▸ h37 h)
            obtain ⟨Pall⟩ := union_slot_pieces F Crt hi rg.hk rg.r rg.hr0 part m hpart_len hbit hrm hnaCount
              clsG sd.canon hcanon0 hcanonP pid R hR [⟨f0, e0, v0⟩, ⟨2250283105683282, 217, 3404⟩] (by simp [hm_2])
              (fun i hi_m => by
                have : i = 0 ∨ i = 1 := by omega
                rcases this with rfl | rfl
                · exact ⟨P0⟩
                · exact ⟨P1⟩)
            have htot : sumBoxes (5 - pop5 (nonaffMask part)) (profKilledSlot pid)
                (part.zip [⟨f0, e0, v0⟩, ⟨2250283105683282, 217, 3404⟩]) =
                ⟨3616189873447977 + f0 + 2250283105683282, e0 + 217, v0 + 3404⟩ := by
              have hna128 : 5 - pop5 (nonaffMask [1, 28]) = 1 := by decide
              rcases hpid with rfl | rfl <;> (
                rw [hp128, hna128]
                simp only [List.zip_cons_cons, List.zip_nil_left, sumBoxes, RescueTables.isKilledSlot,
                  profKilledSlot, Bool.false_eq_true, ↓reduceIte, Box.mk.injEq]
                omega)
            rw [htot] at Pall
            exact count_of_fitsAnyBook_pid R lo hi noPoleBlock noPoleProd residues Pall (fitsAnyBook_of_fast hfit)
          -- Dispatch all 10 `(jetDegree G₀, seedDegree G₀)` cases!
          have hs0_max : seedDegree (clsG 0 h0m) ≤ smaxMask 1 (jetDegree (clsG 0 h0m)) := by
            simpa [hp128] using clsSmax 0 h0m
          have hcom0 : Common (evaluated Crt (word M) (helperBank 0).shape (helperCutoff 0 M.overhead.toNat)) (clsG 0 h0m) := by
            have hr0_1 : (rg.r 0).val = 1 := by
              have := hbit 0 h0m 0; rw [hp0_eq] at this; exact beq_iff_eq.mp (by simpa using this.symm)
            exact clsCommon 0 h0m 0 hr0_1
          have h2_0 := hsp0.2.2.1
          have h7_0 := hsp0.2.2.2.1
          have hw_0 := hsp0.2.2.2.2.2.2.2
          have hdeg0 : jetDegree (clsG 0 h0m) = 2 ∨ jetDegree (clsG 0 h0m) = 3 ∨ jetDegree (clsG 0 h0m) = 4 ∨
                       jetDegree (clsG 0 h0m) = 5 ∨ jetDegree (clsG 0 h0m) = 6 ∨ jetDegree (clsG 0 h0m) = 7 := by omega
          rcases hdeg0 with ha0 | ha0 | ha0 | ha0 | ha0 | ha0
          · -- a0 = 2, s0 ≤ 52
            have hs52 : seedDegree (clsG 0 h0m) ≤ 52 := by rw [ha0, show smaxMask 1 2 = 52 by decide] at hs0_max; exact hs0_max
            by_cases hs29 : seedDegree (clsG 0 h0m) ≤ 29
            · obtain ⟨P0⟩ := hExtraPiece extraEntry_a2s29 extraEntry_a2s29_ok rfl (by dsimp [extraEntry_a2s29]; omega) (by dsimp [extraEntry_a2s29]; omega)
              exact closeSpec .pC_h0H_234_26 (Or.inl rfl) (fun h => by cases h) P0 hF1
            · obtain ⟨P0⟩ := piece_of_normMem F Crt lo hi noPoleBlock residues hsp0.1 hsp0.2.1 hsp0.2.2.1 _ hS2
                (by dsimp; omega) hs52 (fun sid _ hsid => hStage0 sid (by simpa using hsid))
              have hw2 : 257491 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys 0 h0m).raw := by
                dsimp only [clsPhys]; have := Nat.mul_le_mul_right 128746 h2_0; omega
              exact closeSpec .pC_h0_3700_234_26 (Or.inr rfl)
                (fun _ => HelperForbid.shr_a2s30_0 lo hi Crt (word M) (clsPhys 0 h0m) hcom0 hsp0.2.2.1 hw2 (by omega))
                P0 hF2
          · -- a0 = 3, s0 ≤ 50
            have hs50 : seedDegree (clsG 0 h0m) ≤ 50 := by rw [ha0, show smaxMask 1 3 = 50 by decide] at hs0_max; exact hs0_max
            by_cases hs24 : seedDegree (clsG 0 h0m) ≤ 24
            · obtain ⟨P0⟩ := hExtraPiece extraEntry_a3s24 extraEntry_a3s24_ok rfl (by dsimp [extraEntry_a3s24]; omega) (by dsimp [extraEntry_a3s24]; omega)
              exact closeSpec .pC_h0H_234_26 (Or.inl rfl) (fun h => by cases h) P0 hF3
            · obtain ⟨P0⟩ := piece_of_normMem F Crt lo hi noPoleBlock residues hsp0.1 hsp0.2.1 hsp0.2.2.1 _ hS3
                (by dsimp; omega) hs50 (fun sid _ hsid => hStage0 sid (by simpa using hsid))
              have hw3 : 386237 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys 0 h0m).raw := by
                dsimp only [clsPhys]; have := Nat.mul_le_mul_right 128746 (by omega : 3 ≤ jetDegree (clsG 0 h0m)); omega
              exact closeSpec .pC_h0_3700_234_26 (Or.inr rfl)
                (fun _ => shr_h0_3700_a3 lo hi Crt (word M) (clsPhys 0 h0m) hcom0 (by omega) hw3 (by omega))
                P0 hF4
          · -- a0 = 4, s0 ≤ 43
            have hs43 : seedDegree (clsG 0 h0m) ≤ 43 := by rw [ha0, show smaxMask 1 4 = 43 by decide] at hs0_max; exact hs0_max
            by_cases hs20 : seedDegree (clsG 0 h0m) ≤ 20
            · obtain ⟨P0⟩ := hExtraPiece extraEntry_a4s20 extraEntry_a4s20_ok rfl (by dsimp [extraEntry_a4s20]; omega) (by dsimp [extraEntry_a4s20]; omega)
              exact closeSpec .pC_h0H_234_26 (Or.inl rfl) (fun h => by cases h) P0 hF5
            · obtain ⟨P0⟩ := piece_of_normMem F Crt lo hi noPoleBlock residues hsp0.1 hsp0.2.1 hsp0.2.2.1 _ hS4
                (by dsimp; omega) hs43 (fun sid _ hsid => hStage0 sid (by simpa using hsid))
              have hw4 : 514983 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys 0 h0m).raw := by
                dsimp only [clsPhys]; have := Nat.mul_le_mul_right 128746 (by omega : 4 ≤ jetDegree (clsG 0 h0m)); omega
              exact closeSpec .pC_h0_3700_234_26 (Or.inr rfl)
                (fun _ => HelperForbid.shr_a4s21_0 lo hi Crt (word M) (clsPhys 0 h0m) hcom0 (by omega) hw4 (by omega))
                P0 hF6
          · -- a0 = 5, s0 ≤ 34
            have hs34 : seedDegree (clsG 0 h0m) ≤ 34 := by rw [ha0, show smaxMask 1 5 = 34 by decide] at hs0_max; exact hs0_max
            by_cases hs11 : seedDegree (clsG 0 h0m) ≤ 11
            · obtain ⟨P0⟩ := hExtraPiece extraEntry_a5s11 extraEntry_a5s11_ok rfl (by dsimp [extraEntry_a5s11]; omega) (by dsimp [extraEntry_a5s11]; omega)
              exact closeSpec .pC_h0H_234_26 (Or.inl rfl) (fun h => by cases h) P0 hF7
            · obtain ⟨P0⟩ := piece_of_normMem F Crt lo hi noPoleBlock residues hsp0.1 hsp0.2.1 hsp0.2.2.1 _ hS5
                (by dsimp; omega) hs34 (fun sid _ hsid => hStage0 sid (by simpa using hsid))
              have hw5 : 643729 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys 0 h0m).raw := by
                dsimp only [clsPhys]; have := Nat.mul_le_mul_right 128746 (by omega : 5 ≤ jetDegree (clsG 0 h0m)); omega
              exact closeSpec .pC_h0_3700_234_26 (Or.inr rfl)
                (fun _ => shr_h0_3700_a5 lo hi Crt (word M) (clsPhys 0 h0m) hcom0 (by omega) hw5 (by omega))
                P0 hF8
          · -- a0 = 6, 7 ≤ s0 ≤ 22
            have hs22 : seedDegree (clsG 0 h0m) ≤ 22 := by rw [ha0, show smaxMask 1 6 = 22 by decide] at hs0_max; exact hs0_max
            have hs7 : 7 ≤ seedDegree (clsG 0 h0m) := by
              have := heavyMinOf_le_seedDegree hsp0.2.2.1 hsp0.2.2.2.1 hHvy0; simpa [ha0, heavyMinOf] using this
            obtain ⟨P0⟩ := piece_of_normMem F Crt lo hi noPoleBlock residues hsp0.1 hsp0.2.1 hsp0.2.2.1 _ hS6
              (by dsimp; omega) hs22 (fun sid _ hsid => hStage0 sid (by simpa using hsid))
            have hw6 : 772475 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys 0 h0m).raw := by
              dsimp only [clsPhys]; have := Nat.mul_le_mul_right 128746 (by omega : 6 ≤ jetDegree (clsG 0 h0m)); omega
            exact closeSpec .pC_h0_3700_234_26 (Or.inr rfl)
              (fun _ => shr_h0_3700_a6 lo hi Crt (word M) (clsPhys 0 h0m) hcom0 (by omega) hw6 hs7)
              P0 hF9
          · -- a0 = 7, 1 ≤ s0 ≤ 6
            have hs6 : seedDegree (clsG 0 h0m) ≤ 6 := by rw [ha0, show smaxMask 1 7 = 6 by decide] at hs0_max; exact hs0_max
            obtain ⟨P0⟩ := piece_of_earlyMem F Crt lo hi noPoleBlock residues hsp0.1 hsp0.2.1 hsp0.2.2.1 _ hS7
              (by dsimp; omega) hs6 (fun sid _ hsid => hStage0 sid (by simpa using hsid))
            have hw7 : 901221 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys 0 h0m).raw := by
              dsimp only [clsPhys]; have := Nat.mul_le_mul_right 128746 (by omega : 7 ≤ jetDegree (clsG 0 h0m)); omega
            exact closeSpec .pC_h0_3700_234_26 (Or.inr rfl)
              (fun _ => shr_h0_3700_a7 lo hi Crt (word M) (clsPhys 0 h0m) hcom0 (by omega) hw7 hsp0.2.2.2.2.1)
              P0 hF10
        · -- **GENERAL CASE I-2 SOLO** (`caseI2_solo_ok` + `exists_prof_of_checkBBox`!)
          have hSoloOk := List.all_eq_true.mp caseI2_solo_ok part hsolo_part
          unfold checkPartSolo at hSoloOk
          dsimp only at hSoloOk
          have h1 := List.all_eq_true.mp hSoloOk hmask (List.mem_range.mpr (by simpa [hpart_len] using hmask_spec.1))
          have h2 := List.all_eq_true.mp h1 f_p4 (by simpa [hpart_len] using hfp4_mem)
          have h3 := List.all_eq_true.mp h2 i_solo (List.mem_range.mpr (by omega))
          have h4 := List.all_eq_true.mp h3 i_solo (List.mem_range.mpr (by omega))
          have hHasSolo : hasSoloPrime part hmask i_solo i_solo i_solo i_solo = true := by
            unfold hasSoloPrime
            have hzip : (part[i_solo]'(by omega), i_solo) ∈ part.zip (List.range part.length) := by
              have hzi : i_solo < (part.zip (List.range part.length)).length := by simp [hpart_len, his_m]
              have := List.getElem_mem hzi; simpa [List.getElem_zip] using this
            refine List.any_eq_true.mpr ⟨(part[i_solo]'(by omega), i_solo), hzip, ?_⟩
            simp [hs_ih, hs_am3]
          simp only [hHasSolo, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
          let skip26 := decide (part = [1, 28]) && decide (hmask = 3)
          have hPiece_s : ∀ i (hi_m : i < m),
              ∃ tb ∈ (soloCandidates part hmask f_p4 i_solo i_solo skip26)[i]'(by simp [soloCandidates, hpart_len, hi_m]),
                (6 ≤ tb.tag → 6 ≤ jetDegree (clsG i hi_m)) ∧
                (((tb.flags &&& 1) != 0 → isD (jetDegree (clsG i hi_m)) (seedDegree (clsG i hi_m))) ∧
                 ((tb.flags &&& 2) != 0 → is24 (jetDegree (clsG i hi_m)) (seedDegree (clsG i hi_m))) ∧
                 ((tb.flags &&& 4) != 0 → is26 (jetDegree (clsG i hi_m)) (seedDegree (clsG i hi_m)))) ∧
                Nonempty (NormalPiece F Crt (zeroSet F (clsG i hi_m)) tb.box.f tb.box.e tb.box.v) := by
            intro i hi_m
            have hsp := clsSpec i hi_m
            obtain ⟨hsm1, hsm30⟩ := hsm_bds (part[i]'(by omega)) (List.getElem_mem (by omega))
            simp only [soloCandidates, List.getElem_map, List.getElem_zip, List.getElem_range]
            by_cases hih : (((hmask >>> i) &&& 1) == 1) = true
            · simp only [hih, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hHvy : IsHeavy (clsG i hi_m) := (hmask_spec.2 i hi_m).mp hih
              by_cases heq_s : i = i_solo
              · subst i
                have hcond_solo : (!(i_solo != i_solo) && !(i_solo != i_solo) && decide (31 - part[i_solo]'(by omega) ≤ 3)) = true := by
                  simp [hs_am3]
                simp only [hcond_solo, ↓reduceIte]
                have ham : 31 - part[i_solo]'(by omega) = 1 ∨ 31 - part[i_solo]'(by omega) = 2 ∨ 31 - part[i_solo]'(by omega) = 3 := by omega
                have hsm_sub : 31 - (31 - part[i_solo]'(by omega)) = part[i_solo]'(by omega) := by omega
                obtain ⟨iv, hiv_mem, hiva, hivslo, hivshi, ⟨Piv⟩⟩ :=
                  piece_of_solo F Crt lo hi noPoleBlock residues (clsPhys i_solo his_m) hsp.1 hsp.2.1
                    hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.2 (31 - part[i_solo]'(by omega)) ham
                    (by rw [hsm_sub]; exact clsSmax i_solo his_m) (clsAvoidsH i_solo his_m)
                simp only [hHvy, ↓reduceIte, hsm_sub] at hiv_mem
                have hPairMem : (31 - part[i_solo]'(by omega), part[i_solo]'(by omega)) ∈ ([(1, 30), (2, 29), (3, 28)] : List (ℕ × ℕ)) := by
                  rcases ham with h | h | h
                  · have hsm : part[i_solo]'(by omega) = 30 := by omega
                    simp [hsm]
                  · have hsm : part[i_solo]'(by omega) = 29 := by omega
                    simp [hsm]
                  · have hsm : part[i_solo]'(by omega) = 28 := by omega
                    simp [hsm]
                have hFl := flags_of_soloIvl hPairMem (List.mem_append_right _ hiv_mem) hiva hivslo
                have hnotSkip : (skip26 && iv.a == 2 && iv.slo == 26 && iv.shi == 26 && iv.kind == .norm) = false := by
                  by_contra htr
                  have htr' : (skip26 && iv.a == 2 && iv.slo == 26 && iv.shi == 26 && iv.kind == .norm) = true := by
                    cases h : (skip26 && iv.a == 2 && iv.slo == 26 && iv.shi == 26 && iv.kind == .norm)
                    · exact (htr h).elim
                    · rfl
                  simp only [skip26, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htr'
                  exact hSpec ⟨htr'.1.1.1.1.1, htr'.1.1.1.1.2, by omega, by omega⟩
                refine ⟨⟨iv.a, ⟨iv.fee, iv.eStop, iv.vStop⟩, iv.flags⟩,
                  List.mem_filterMap.mpr ⟨iv, hiv_mem, by simp [hnotSkip]⟩,
                  fun h => by dsimp only at h; omega, hFl, ⟨Piv⟩⟩
              · -- Heavy class `i ≠ i_solo`: avoids `W4` and `D4` (if `!use5`) OR `PW5H` and `PD5H` (if `use5`)!
                have hne_b : (i != i_solo) = true := bne_iff_ne.mpr heq_s
                have hcond_f : (!(i != i_solo) && !(i != i_solo) && decide (31 - part[i]'(by omega) ≤ 3)) = false := by
                  simp [hne_b]
                simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
                have hmin : heavyMinOf (jetDegree (clsG i hi_m)) ≤ smaxMask (part[i]'(by omega)) (jetDegree (clsG i hi_m)) :=
                  (heavyMinOf_le_seedDegree hsp.2.2.1 hsp.2.2.2.1 hHvy).trans (clsSmax i hi_m)
                obtain ⟨Ph⟩ := piece_of_heavy F Crt lo hi noPoleBlock residues hsp.1 hsp.2.1
                  hsp.2.2.1 hsp.2.2.2.1 hHvy (part[i]'(by omega)) hsm1 hsm30 (clsSmax i hi_m)
                  (i != f_p4) (i != i_solo) (i != i_solo) (decide (2 ≤ pop5 hmask))
                  (by simp [hne_b]) (clsAvoidsH i hi_m)
                  (fun h => hP4_of i hi_m (bne_iff_ne.mp h))
                  (fun h => hW4_of i hi_m (by rw [hs_w4_orig]; exact heq_s))
                  (fun h => hD4_of i hi_m (by rw [hs_d4_orig]; exact heq_s))
                  (fun h => by
                    have h25 : 2 ≤ pop5 hmask := by
                      simp only [hne_b, Bool.true_and, Bool.or_self, Bool.and_true, decide_eq_true_eq] at h; exact h
                    exact (hW5 h25).2 i hi_m hih (by rw [hs_w5_eq h25]; exact heq_s))
                  (fun h => by
                    have h25 : 2 ≤ pop5 hmask := by
                      simp only [hne_b, Bool.true_and, Bool.or_self, Bool.and_true, decide_eq_true_eq] at h; exact h
                    exact (hD5 h25).2 i hi_m hih (by rw [hs_d5_eq h25]; exact heq_s))
                let r := heavyLookup (31 - part[i]'(by omega)) (i != f_p4) (i != i_solo) (i != i_solo) (decide (2 ≤ pop5 hmask)) (jetDegree (clsG i hi_m)) (smaxMask (part[i]'(by omega)) (jetDegree (clsG i hi_m)))
                refine ⟨⟨jetDegree (clsG i hi_m), ⟨r.fee, r.eStop, r.vStop⟩, 0⟩, ?_, fun h => h,
                  ⟨fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩, ⟨Ph⟩⟩
                refine List.mem_filterMap.mpr ⟨jetDegree (clsG i hi_m), ?_, by simp [hmin, r]⟩
                have : jetDegree (clsG i hi_m) = 2 ∨ jetDegree (clsG i hi_m) = 3 ∨ jetDegree (clsG i hi_m) = 4 ∨
                       jetDegree (clsG i hi_m) = 5 ∨ jetDegree (clsG i hi_m) = 6 ∨ jetDegree (clsG i hi_m) = 7 := by omega
                rcases this with h | h | h | h | h | h <;> simp [h]
            · -- Light class `i` (`i ≠ i_solo` since `i_solo` is heavy!): avoids `W4` and `D4`!
              have hnH : ¬ IsHeavy (clsG i hi_m) := fun h => hih ((hmask_spec.2 i hi_m).mpr h)
              simp only [hih, Bool.not_false, ↓reduceIte]
              obtain ⟨Pl⟩ := piece_of_light F Crt lo hi noPoleBlock residues (clsPhys i hi_m)
                hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.2 hnH
                (31 - part[i]'(by omega)) (by omega) (by omega) (i != f_p4) (i != i_solo) (i != i_solo)
                (clsAvoidsH i hi_m)
                (fun h => hP4_of i hi_m (bne_iff_ne.mp h))
                (fun h => hW4_of i hi_m (by rw [hs_w4_orig]; exact bne_iff_ne.mp h))
                (fun h => hD4_of i hi_m (by rw [hs_d4_orig]; exact bne_iff_ne.mp h))
              exact ⟨⟨0, ⟨(lightLookup (31 - part[i]'(by omega)) (i != f_p4) (i != i_solo) (i != i_solo)).fee, 0, 0⟩, 0⟩,
                List.mem_singleton_self _, fun h => by dsimp only at h; omega,
                ⟨fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩, ⟨Pl⟩⟩
          let tbOf : ∀ i, i < m → TagBox := fun i hi_m => Classical.choose (hPiece_s i hi_m)
          have htbSpec := fun i hi_m => Classical.choose_spec (hPiece_s i hi_m)
          let xs : List TagBox := (List.range m).attach.map (fun ⟨i, hi⟩ => tbOf i (List.mem_range.mp hi))
          have hxlen : xs.length = m := by simp [xs]
          have hxs_get : ∀ i (hi_m : i < m), xs[i]'(by omega) = tbOf i hi_m := fun i hi_m => by simp [xs]
          obtain ⟨pid, hpid_mem, hclose⟩ := exists_prof_of_checkBBox 20 _ _ part _ h4 xs
            (by simp [soloCandidates, hpart_len, hxlen])
            (fun i h1 h2 => by
              have hi_m : i < m := by omega
              rw [hxs_get i hi_m]; exact (htbSpec i hi_m).1)
          obtain ⟨hpid_solo, hallow⟩ := List.mem_filter.mp hpid_mem
          have hnotAll := List.all_eq_true.mp soundProfs_notC2 pid (List.mem_append_right _ hpid_solo)
          simp only [decide_eq_true_eq] at hnotAll
          have hreqS := List.all_eq_true.mp (List.all_eq_true.mp soloPartitions_reqSub part hsolo_part) pid hpid_solo
          simp only [decide_eq_true_eq] at hreqS
          exact close_from_profCloses F Crt lo hi noPoleBlock noPoleProd residues rg m rfl part rfl
            hmask hmask_spec.1 clsG sd hcanon0 hcanonP rfl hmask_spec.2 xs hxlen
            (fun i hi_m => by rw [hxs_get i hi_m]; exact (htbSpec i hi_m).2.2.2)
            (fun i hi_m => by rw [hxs_get i hi_m]; exact (htbSpec i hi_m).2.1)
            (fun i hi_m => by rw [hxs_get i hi_m]; exact (htbSpec i hi_m).2.2.1)
            pid ⟨hnotAll.1, hnotAll.2.1, hnotAll.2.2.1, hnotAll.2.2.2.1, hnotAll.2.2.2.2.1, hnotAll.2.2.2.2.2.1, hnotAll.2.2.2.2.2.2.1⟩
            hnotAll.2.2.2.2.2.2.2 hreqS hallow hclose

end
end Koala6971.Band2295.NearModel
