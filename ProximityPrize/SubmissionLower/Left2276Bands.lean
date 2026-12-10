import ProximityPrize.SubmissionLower.Left2276Lower
import ProximityPrize.SubmissionLower.Left2276Fat
import ProximityPrize.SubmissionLower.Left2276Orders
import ProximityPrize.SubmissionLower.R6966ProofLowTierWeight

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

/-!
# LeftBank 2256-2276 Band Partition, Allowances, and Retained-Cost Bounds

Defines all 55 retained bands (`Band2276 := Fin 55`) under Option A (`z = z4`),
proves exact `allocWeight2276` (`390` on Band 0), `LowTierWeight` on Bands `1` and `40`,
`choose_band_2276` from `RetainedShape2276`, and `retained_cost_2276` via `fatPrice2276`
(plus uncontracted Bank 12 on Band 44 = `(28, 28, 3, 1)`).
-/

namespace Koala6974.Left2276Bands

open K1_13 (Shape InBox FatEligible)
open K1_13_8 (Valid zeroShape)
open P3_6_8 (shapeSum shapeSum_empty)
open Koala6974.Left2276Base (anchorBox2276)
open Koala6974.Left2276Lower (lowerCap2276)
open Koala6974.Left2276Fat (fatPrice2276)
open Koala6974.Left2276Orders (RetainedShape2276)
open scoped BigOperators

abbrev Band2276 := Fin 55

def bandSpecNat : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | 1 => (1, 1, 3, 1)
  | 2 => (2, 2, 3, 1)
  | 3 => (3, 3, 3, 1)
  | 4 => (4, 4, 3, 1)
  | 5 => (5, 5, 3, 1)
  | 6 => (6, 6, 3, 1)
  | 7 => (7, 7, 3, 1)
  | 8 => (8, 8, 3, 1)
  | 9 => (9, 9, 3, 1)
  | 10 => (2, 2, 4, 1)
  | 11 => (3, 3, 4, 1)
  | 12 => (4, 4, 4, 1)
  | 13 => (5, 13, 4, 1)
  | 14 => (10, 20, 3, 1)
  | 15 => (21, 27, 3, 1)
  | 16 => (14, 25, 4, 1)
  | 17 => (2, 9, 5, 1)
  | 18 => (10, 16, 5, 1)
  | 19 => (17, 22, 5, 1)
  | 20 => (2, 10, 6, 1)
  | 21 => (11, 19, 6, 1)
  | 22 => (2, 4, 6, 2)
  | 23 => (5, 7, 6, 2)
  | 24 => (8, 10, 6, 2)
  | 25 => (11, 12, 6, 2)
  | 26 => (13, 14, 6, 2)
  | 27 => (15, 16, 6, 2)
  | 28 => (17, 18, 6, 2)
  | 29 => (19, 19, 6, 2)
  | 30 => (3, 9, 7, 1)
  | 31 => (10, 14, 7, 1)
  | 32 => (3, 5, 7, 2)
  | 33 => (6, 8, 7, 2)
  | 34 => (9, 10, 7, 2)
  | 35 => (11, 11, 7, 2)
  | 36 => (12, 12, 7, 2)
  | 37 => (13, 13, 7, 2)
  | 38 => (14, 14, 7, 2)
  | 39 => (3, 6, 8, 1)
  | 40 => (3, 3, 8, 2)
  | 41 => (4, 6, 8, 2)
  | 42 => (7, 7, 8, 1)
  | 43 => (7, 7, 8, 2)
  | 44 => (28, 28, 3, 1)
  | 45 => (26, 26, 4, 1)
  | 46 => (23, 23, 5, 1)
  | 47 => (20, 20, 6, 1)
  | 48 => (20, 20, 6, 2)
  | 49 => (15, 15, 7, 1)
  | 50 => (15, 15, 7, 2)
  | 51 => (8, 8, 8, 1)
  | 52 => (9, 9, 8, 1)
  | 53 => (8, 8, 8, 2)
  | 54 => (9, 9, 8, 2)
  | _ => (0, 0, 0, 0)

def bandSpec (k : Band2276) : ℕ × ℕ × ℕ × ℕ := bandSpecNat k.val

def bandLo (k : Band2276) : ℕ := (bandSpec k).1
def bandHi (k : Band2276) : ℕ := (bandSpec k).2.1
def bandJ  (k : Band2276) : ℕ := (bandSpec k).2.2.1
def bandT  (k : Band2276) : ℕ := (bandSpec k).2.2.2

def start2276 (k : Band2276) : Shape := ⟨bandLo k, bandJ k, bandT k⟩

def reserveNat : ℕ → ℕ
  | 0 => 0
  | 1 => 2005997289105975
  | 2 => 2005997289105975
  | 3 => 2005997289105975
  | 4 => 2310562587758376
  | 5 => 2622421778380117
  | 6 => 2943709655888119
  | 7 => 3276561015199300
  | 8 => 3623110651230580
  | 9 => 3985493358898881
  | 10 => 4586338481507146
  | 11 => 4586338481507146
  | 12 => 4586338481507146
  | 13 => 11958166683790157
  | 14 => 9627237217532635
  | 15 => 15649503552147523
  | 16 => 25396142936956880
  | 17 => 15437565930048104
  | 18 => 26293889996414778
  | 19 => 36855104098731930
  | 20 => 24966200589430195
  | 21 => 44856671172918288
  | 22 => 45967009352066679
  | 23 => 62219053623531829
  | 24 => 85756213067648949
  | 25 => 101833694871235382
  | 26 => 118299709424393512
  | 27 => 135222570164464778
  | 28 => 152670590528790618
  | 29 => 161612883519218206
  | 30 => 31206404086071587
  | 31 => 44839921729416702
  | 32 => 85648208119126769
  | 33 => 110146853915652319
  | 34 => 133775741563455697
  | 35 => 145705998039609891
  | 36 => 157724848523489330
  | 37 => 169840832194761693
  | 38 => 182062488233094659
  | 39 => 37135987244636623
  | 40 => 139711793705749796
  | 41 => 139711793705749850
  | 42 => 37135987244636623
  | 43 => 145388738321313413
  | 44 => 950749521388194
  | 45 => 26803904816494470
  | 46 => 38762874180428072
  | 47 => 47234838606362620
  | 48 => 170712083954712476
  | 49 => 47644011601833664
  | 50 => 194398355818155910
  | 51 => 37135987244636623
  | 52 => 40401401562395276
  | 53 => 156759620830081454
  | 54 => 172588810527480821
  | _ => 0

def reserve2276 (k : Band2276) : ℕ := reserveNat k.val

def tiered2276 (k : Band2276) : Bool := decide (k.val = 1 ∨ k.val = 40)

abbrev budget2276 : ℕ := 274810727658679627

def factorCap2276 (top : ℕ) : ℕ := budget2276 - lowerCap2276 top

def allocWeight2276 (b j t : ℕ) : ℕ :=
  if 59 ≤ j ∨ 16 ≤ t then 390 else min (b + 4 * j) 390

def pricingWeight2276 (k : Band2276) (b j t : ℕ) : ℕ :=
  if k.val = 0 then allocWeight2276 b j t
  else if tiered2276 k then
    let Jrem := 61 - bandJ k
    4 * j + (if Jrem < 2 * j then Jrem else 0)
  else j

def pricingDenom2276 (k : Band2276) : ℕ :=
  if k.val = 0 then 390
  else if tiered2276 k then 5 * (61 - bandJ k)
  else 61 - bandJ k

def allowance2276 (k : Band2276) (top b j t : ℕ) : ℕ :=
  (factorCap2276 top - reserve2276 k) * pricingWeight2276 k b j t / pricingDenom2276 k

def fullCap2276 (top : ℕ) : Shape := ⟨146, 61, top⟩

def Fits2276 {n : ℕ} (top : ℕ) (a : Fin n → Shape) : Prop :=
  (∀ i, Valid (a i)) ∧ InBox (shapeSum a Finset.univ) (fullCap2276 top)

theorem denom_pos_2276 (k : Band2276) : 0 < pricingDenom2276 k := by
  fin_cases k <;> decide

theorem reserve_fits_2276 (top : ℕ) (ht : top ≤ 16) (k : Band2276) :
    reserve2276 k ≤ factorCap2276 top := by
  have hr : reserve2276 k ≤ 194398355818155910 := by fin_cases k <;> decide
  have hc : 194398355818155910 ≤ factorCap2276 top := by interval_cases top <;> decide +kernel
  exact hr.trans hc

theorem lowerCap2276_le_budget (top : ℕ) (ht : top ≤ 16) :
    lowerCap2276 top ≤ budget2276 := by
  interval_cases top <;> decide +kernel

theorem factorCap_mono_2276 {a b : ℕ} (h : a ≤ b) (hb : b ≤ 16) :
    factorCap2276 a ≤ factorCap2276 b := by
  have ha := h.trans hb
  interval_cases a <;> interval_cases b <;> first | omega | decide +kernel

theorem allowance_mono_2276 {a b w j t : ℕ} (k : Band2276) (h : a ≤ b) (hb : b ≤ 16) :
    allowance2276 k a w j t ≤ allowance2276 k b w j t :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (factorCap_mono_2276 h hb) _))

theorem pricingWeight_mono_b_2276 (k : Band2276) {b1 b2 j t : ℕ} (hb : b1 ≤ b2) :
    pricingWeight2276 k b1 j t ≤ pricingWeight2276 k b2 j t := by
  unfold pricingWeight2276
  split_ifs with h0
  · unfold allocWeight2276
    split_ifs
    · exact le_rfl
    · exact min_le_min_right 390 (Nat.add_le_add_right hb _)
  · exact le_rfl
  · exact le_rfl

theorem allowance_mono_b_2276 (k : Band2276) {top b1 b2 j t : ℕ} (hb : b1 ≤ b2) :
    allowance2276 k top b1 j t ≤ allowance2276 k top b2 j t :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (pricingWeight_mono_b_2276 k hb))

theorem allocWeight2276_sum_le {n top : ℕ} (htop : top ≤ 16) (a : Fin n → Shape)
    (hfits : Fits2276 top a) (pos : Finset (Fin n)) :
    (∑ i ∈ pos, allocWeight2276 (a i).b (a i).j (a i).t) ≤ 390 := by
  classical
  have hsb : (∑ i ∈ pos, (a i).b) ≤ 146 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ pos)).trans hfits.2.1
  have hsj : (∑ i ∈ pos, (a i).j) ≤ 61 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ pos)).trans hfits.2.2.1
  have hst : (∑ i ∈ pos, (a i).t) ≤ 16 :=
    ((Finset.sum_le_sum_of_subset (Finset.subset_univ pos)).trans hfits.2.2.2).trans htop
  by_cases hbig : ∃ i ∈ pos, 59 ≤ (a i).j ∨ 16 ≤ (a i).t
  · obtain ⟨i, hi, hcond⟩ := hbig
    have hsingle : pos = {i} := by
      ext m
      constructor
      · intro hm
        rw [Finset.mem_singleton]
        by_contra hne
        have hpair : {i, m} ⊆ pos := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hmt : 1 ≤ (a m).t := (hfits.1 m).1
        have hmj : 3 ≤ (a m).j := by have := (hfits.1 m).2.1; omega
        rcases hcond with hj59 | ht16
        · have hj2 := Finset.sum_le_sum_of_subset (f := fun x => (a x).j) hpair
          rw [Finset.sum_pair (Ne.symm hne)] at hj2
          omega
        · have ht2 := Finset.sum_le_sum_of_subset (f := fun x => (a x).t) hpair
          rw [Finset.sum_pair (Ne.symm hne)] at ht2
          omega
      · intro hm; rw [Finset.mem_singleton] at hm; exact hm ▸ hi
    rw [hsingle, Finset.sum_singleton]
    unfold allocWeight2276
    rw [ite_eq_left hcond]
  · push Not at hbig
    have hle : (∑ i ∈ pos, allocWeight2276 (a i).b (a i).j (a i).t) ≤
        ∑ i ∈ pos, ((a i).b + 4 * (a i).j) := by
      apply Finset.sum_le_sum
      intro i hi
      have hsm := hbig i hi
      unfold allocWeight2276
      rw [ite_eq_right (by omega)]
      exact Nat.min_le_left _ _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    omega

theorem pricingWeight2276_sum_le {n top : ℕ} (htop : top ≤ 16) (a : Fin n → Shape)
    (hfits : Fits2276 top a) (k : Band2276) (pos : Finset (Fin n))
    (hindex : (∑ i ∈ pos, (a i).j) ≤ 61 - bandJ k) :
    (∑ i ∈ pos, pricingWeight2276 k (a i).b (a i).j (a i).t) ≤ pricingDenom2276 k := by
  by_cases h0 : k.val = 0
  · simp only [pricingWeight2276, pricingDenom2276, h0, ↓reduceIte]
    exact allocWeight2276_sum_le htop a hfits pos
  · by_cases htier : tiered2276 k = true
    · simp only [pricingWeight2276, pricingDenom2276, h0, ↓reduceIte, htier]
      exact Research6966.LowTierWeight.total pos (fun i => (a i).j) hindex
    · simp only [pricingWeight2276, pricingDenom2276, h0, ↓reduceIte, Bool.eq_false_iff.mpr htier,
        Bool.false_eq_true]
      exact hindex

/-! ### Band Admission and Retained-Cost Accounting -/

def Admits2276 (k : Band2276) (r : Shape) : Prop :=
  if k.val = 0 then r = zeroShape
  else bandLo k ≤ r.b ∧ r.b ≤ bandHi k ∧ r.j = bandJ k ∧ r.t = bandT k

theorem admits_floor_2276 {k : Band2276} {r : Shape} (h : Admits2276 k r) :
    InBox (start2276 k) r := by
  unfold Admits2276 at h
  by_cases h0 : k.val = 0
  · rw [ite_eq_left h0] at h
    have hk : k = ⟨0, by decide⟩ := Fin.ext h0
    subst hk; subst h
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · rw [ite_eq_right h0] at h
    exact ⟨h.1, h.2.2.1.symm.le, h.2.2.2.symm.le⟩

theorem empty_admits_2276 : Admits2276 ⟨0, by decide⟩ zeroShape := rfl

private def bandIndexOf (b j t : ℕ) : ℕ :=
  if j = 3 then
    if b ≤ 9 then b
    else if b ≤ 20 then 14
    else if b ≤ 27 then 15
    else 44
  else if j = 4 then
    if b ≤ 4 then b + 8
    else if b ≤ 13 then 13
    else if b ≤ 25 then 16
    else 45
  else if j = 5 then
    if b ≤ 9 then 17
    else if b ≤ 16 then 18
    else if b ≤ 22 then 19
    else 46
  else if j = 6 then
    if t = 1 then
      if b ≤ 10 then 20
      else if b ≤ 19 then 21
      else 47
    else
      if b ≤ 4 then 22
      else if b ≤ 7 then 23
      else if b ≤ 10 then 24
      else if b ≤ 12 then 25
      else if b ≤ 14 then 26
      else if b ≤ 16 then 27
      else if b ≤ 18 then 28
      else if b ≤ 19 then 29
      else 48
  else if j = 7 then
    if t = 1 then
      if b ≤ 9 then 30
      else if b ≤ 14 then 31
      else 49
    else
      if b ≤ 5 then 32
      else if b ≤ 8 then 33
      else if b ≤ 10 then 34
      else if b ≤ 11 then 35
      else if b ≤ 12 then 36
      else if b ≤ 13 then 37
      else if b ≤ 14 then 38
      else 50
  else
    if t = 1 then
      if b ≤ 6 then 39
      else if b ≤ 7 then 42
      else if b ≤ 8 then 51
      else 52
    else
      if b ≤ 3 then 40
      else if b ≤ 6 then 41
      else if b ≤ 7 then 43
      else if b ≤ 8 then 53
      else 54

private def checkChooseBand : Bool :=
  (List.range 29).all fun b =>
  (List.range 9).all fun j =>
  (List.range 3).all fun t =>
    if 1 ≤ t ∧ 3 * t ≤ j ∧ j ≤ 2 * b + t ∧
       ((j = 3 ∧ b ≤ 28) ∨ (j = 4 ∧ b ≤ 26) ∨ (j = 5 ∧ b ≤ 23) ∨
        (j = 6 ∧ b ≤ 20) ∨ (j = 7 ∧ b ≤ 15) ∨ (j = 8 ∧ b ≤ 9)) then
      let idx := bandIndexOf b j t
      let sp := bandSpecNat idx
      decide (0 < idx ∧ idx < 55 ∧ sp.1 ≤ b ∧ b ≤ sp.2.1 ∧ j = sp.2.2.1 ∧ t = sp.2.2.2)
    else true

private theorem checkChooseBand_ok : checkChooseBand = true := by decide +kernel

theorem choose_band_2276 (r : Shape) (hret : RetainedShape2276 r) :
    ∃ k : Band2276, Admits2276 k r := by
  obtain ⟨hval, ht2, hj8, hstr, hcases⟩ := hret
  have hb28 : r.b < 29 := by rcases hcases with h | h | h | h | h | h <;> omega
  have hj9 : r.j < 9 := by omega
  have ht3 : r.t < 3 := by omega
  have h1 := List.all_eq_true.mp checkChooseBand_ok r.b (List.mem_range.mpr hb28)
  have h2 := List.all_eq_true.mp h1 r.j (List.mem_range.mpr hj9)
  have h3 := List.all_eq_true.mp h2 r.t (List.mem_range.mpr ht3)
  have hcond : 1 ≤ r.t ∧ 3 * r.t ≤ r.j ∧ r.j ≤ 2 * r.b + r.t ∧
      ((r.j = 3 ∧ r.b ≤ 28) ∨ (r.j = 4 ∧ r.b ≤ 26) ∨ (r.j = 5 ∧ r.b ≤ 23) ∨
       (r.j = 6 ∧ r.b ≤ 20) ∨ (r.j = 7 ∧ r.b ≤ 15) ∨ (r.j = 8 ∧ r.b ≤ 9)) :=
    ⟨hval.1, hval.2.1, hstr, hcases⟩
  rw [ite_eq_left hcond] at h3
  have hp := of_decide_eq_true h3
  refine ⟨⟨bandIndexOf r.b r.j r.t, hp.2.1⟩, ?_⟩
  unfold Admits2276
  rw [ite_eq_right (by omega : bandIndexOf r.b r.j r.t ≠ 0)]
  exact ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩

private def checkFatSingle : Bool :=
  (List.range 55).all fun idx =>
    if idx = 0 ∨ idx = 44 then true
    else
      let sp := bandSpecNat idx
      let lo := sp.1; let hi := sp.2.1; let sj := sp.2.2.1; let st := sp.2.2.2
      (List.range (hi + 1 - lo)).all fun d =>
        let b := lo + d
        if 1 ≤ st ∧ 3 * st ≤ sj ∧ sj ≤ 3 * b then
          decide (fatPrice2276 ⟨b, sj, st⟩ ≤ reserveNat idx)
        else true

private def checkFatPair : Bool :=
  (List.range 55).all fun idx =>
    let sp := bandSpecNat idx
    let lo := sp.1; let hi := sp.2.1; let sj := sp.2.2.1; let st := sp.2.2.2
    if st ≠ 2 then true
    else
      (List.range (hi + 1 - lo)).all fun d =>
        let b := lo + d
        (List.range b).all fun b1 =>
          (List.range sj).all fun j1 =>
            let b2 := b - b1; let j2 := sj - j1
            if 1 ≤ b1 ∧ 1 ≤ b2 ∧ 3 ≤ j1 ∧ 3 ≤ j2 ∧ j1 ≤ 3 * b1 ∧ j2 ≤ 3 * b2 then
              decide (fatPrice2276 ⟨b1, j1, 1⟩ + fatPrice2276 ⟨b2, j2, 1⟩ ≤ reserveNat idx)
            else true

private theorem checkFatSingle_ok : checkFatSingle = true := by decide +kernel
private theorem checkFatPair_ok : checkFatPair = true := by decide +kernel

private theorem bandHi_le_27 (k : Band2276) (h0 : k.val ≠ 0) (h44 : k.val ≠ 44) :
    bandHi k ≤ 27 ∧ bandJ k ≤ 8 := by
  fin_cases k <;> first | contradiction | decide

theorem retained_cost_2276 {n : ℕ} {a : Fin n → Shape} {cost : Fin n → ℕ}
    (ha : ∀ i, Valid (a i))
    {z : Finset (Fin n)} {k : Band2276}
    (hk : Admits2276 k (shapeSum a z))
    (hfat : ∀ i, FatEligible (a i) → cost i ≤ fatPrice2276 (a i))
    (h28 : ∀ i, a i = ⟨28, 3, 1⟩ → cost i ≤ 950749521388194) :
    (∑ i ∈ z, cost i) ≤ reserve2276 k := by
  classical
  by_cases h0 : k.val = 0
  · unfold Admits2276 at hk
    rw [ite_eq_left h0] at hk
    have hemp : z = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h1 : 1 ≤ (a i).t := (ha i).1
      have h2 : (a i).t ≤ (shapeSum a z).t :=
        Finset.single_le_sum (f := fun j => (a j).t) (fun _ _ => Nat.zero_le _) hi
      rw [hk] at h2
      change (a i).t ≤ 0 at h2
      omega
    rw [hemp, Finset.sum_empty]
    exact Nat.zero_le _
  · unfold Admits2276 at hk
    rw [ite_eq_right h0] at hk
    obtain ⟨hlo, hhi, hj, ht⟩ := hk
    have hcard_le : z.card ≤ (shapeSum a z).t := by
      have h1 : z.card = ∑ _i ∈ z, 1 := by simp
      rw [h1]
      exact Finset.sum_le_sum fun i _ => (ha i).1
    by_cases h44 : k.val = 44
    · have hk44 : k = ⟨44, by decide⟩ := Fin.ext h44
      subst hk44
      have hrb : (shapeSum a z).b = 28 := by change 28 ≤ _ at hlo; change _ ≤ 28 at hhi; omega
      have hrj : (shapeSum a z).j = 3 := hj
      have hrt : (shapeSum a z).t = 1 := ht
      have hcard1 : z.card = 1 := by
        have hpos : 0 < z.card := by
          by_contra hz0
          have hemp : z = ∅ := Finset.card_eq_zero.mp (by omega)
          have : (shapeSum a z).t = 0 := by simp [hemp, shapeSum_empty, zeroShape]
          omega
        omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hai : a i = ⟨28, 3, 1⟩ := by
        have hs : shapeSum a {i} = a i := by
          unfold shapeSum; simp only [Finset.sum_singleton]
        rw [hs] at hrb hrj hrt
        cases h : a i with | mk b j t =>
        simp only [h] at hrb hrj hrt
        subst hrb; subst hrj; subst hrt; rfl
      rw [Finset.sum_singleton]
      exact h28 i hai
    · obtain ⟨hhi27, hj8⟩ := bandHi_le_27 k h0 h44
      have hrt2 : (shapeSum a z).t ≤ 2 := by
        have : bandT k ≤ 2 := by fin_cases k <;> decide
        omega
      have hcard_pos : 0 < z.card := by
        have htpos : 1 ≤ bandT k := by fin_cases k <;> first | contradiction | decide
        by_contra hz0
        have hemp : z = ∅ := Finset.card_eq_zero.mp (by omega)
        have : (shapeSum a z).t = 0 := by simp [hemp, shapeSum_empty, zeroShape]
        omega
      have helig (i : Fin n) (hi : i ∈ z) : FatEligible (a i) := by
        have hb1 : (a i).b ≤ (shapeSum a z).b :=
          Finset.single_le_sum (f := fun j => (a j).b) (fun _ _ => Nat.zero_le _) hi
        have hj1 : (a i).j ≤ (shapeSum a z).j :=
          Finset.single_le_sum (f := fun j => (a j).j) (fun _ _ => Nat.zero_le _) hi
        exact ⟨by omega, by omega⟩
      have hsum_fat : (∑ i ∈ z, cost i) ≤ ∑ i ∈ z, fatPrice2276 (a i) :=
        Finset.sum_le_sum fun i hi => hfat i (helig i hi)
      refine hsum_fat.trans ?_
      have h12 : z.card = 1 ∨ z.card = 2 := by omega
      rcases h12 with hc1 | hc2
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
        rw [Finset.sum_singleton]
        have hs : shapeSum a {i} = a i := by
          unfold shapeSum; simp only [Finset.sum_singleton]
        rw [hs] at hlo hhi hj ht
        have hchk1 := List.all_eq_true.mp checkFatSingle_ok k.val (List.mem_range.mpr k.isLt)
        rw [ite_eq_right (by omega : ¬ (k.val = 0 ∨ k.val = 44))] at hchk1
        have hchk2 := List.all_eq_true.mp hchk1 ((a i).b - bandLo k)
          (List.mem_range.mpr (by change (a i).b - bandLo k < bandHi k + 1 - bandLo k; omega))
        have hb_eq : bandLo k + ((a i).b - bandLo k) = (a i).b := by omega
        have hv : 1 ≤ bandT k ∧ 3 * bandT k ≤ bandJ k ∧ bandJ k ≤ 3 * (bandLo k + ((a i).b - bandLo k)) := by
          have := ha i; rw [hb_eq, ← hj, ← ht]; exact ⟨this.1, this.2.1, this.2.2⟩
        dsimp only [bandLo, bandHi, bandJ, bandT, bandSpec] at hchk2 hv hb_eq hj ht ⊢
        rw [ite_eq_left hv] at hchk2
        have hle := of_decide_eq_true hchk2
        rw [hb_eq] at hle
        have hshape : a i = ⟨(a i).b, (bandSpecNat k.val).2.2.1, (bandSpecNat k.val).2.2.2⟩ := by
          cases h : a i with | mk b j t =>
          simp only [h] at hj ht ⊢; rw [hj, ht]
        rw [hshape]
        exact hle
      · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc2
        rw [Finset.sum_pair hij]
        have hsb : (shapeSum a {i, j}).b = (a i).b + (a j).b := by
          change (∑ m ∈ {i, j}, (a m).b) = _; exact Finset.sum_pair hij
        have hsj : (shapeSum a {i, j}).j = (a i).j + (a j).j := by
          change (∑ m ∈ {i, j}, (a m).j) = _; exact Finset.sum_pair hij
        have hst : (shapeSum a {i, j}).t = (a i).t + (a j).t := by
          change (∑ m ∈ {i, j}, (a m).t) = _; exact Finset.sum_pair hij
        have hti : (a i).t = 1 := by have := (ha i).1; have := (ha j).1; omega
        have htj : (a j).t = 1 := by have := (ha i).1; have := (ha j).1; omega
        have hst2 : bandT k = 2 := by omega
        have hchk1 := List.all_eq_true.mp checkFatPair_ok k.val (List.mem_range.mpr k.isLt)
        dsimp only [bandLo, bandHi, bandJ, bandT, bandSpec] at hchk1 hst2 hlo hhi hj ⊢
        rw [ite_eq_right (by omega : ¬ (bandSpecNat k.val).2.2.2 ≠ 2)] at hchk1
        set rb := (a i).b + (a j).b
        have hchk2 := List.all_eq_true.mp hchk1 (rb - (bandSpecNat k.val).1)
          (List.mem_range.mpr (by omega))
        have hb_eq : (bandSpecNat k.val).1 + (rb - (bandSpecNat k.val).1) = rb := by omega
        have hbi_pos : 1 ≤ (a i).b := by have := (ha i).1; have := (ha i).2.1; have := (ha i).2.2; omega
        have hbj_pos : 1 ≤ (a j).b := by have := (ha j).1; have := (ha j).2.1; have := (ha j).2.2; omega
        have hji3 : 3 ≤ (a i).j := by have := (ha i).2.1; omega
        have hjj3 : 3 ≤ (a j).j := by have := (ha j).2.1; omega
        have hchk3 := List.all_eq_true.mp hchk2 (a i).b (List.mem_range.mpr (by omega))
        have hchk4 := List.all_eq_true.mp hchk3 (a i).j (List.mem_range.mpr (by omega))
        have hcond : 1 ≤ (a i).b ∧ 1 ≤ (bandSpecNat k.val).1 + (rb - (bandSpecNat k.val).1) - (a i).b ∧
            3 ≤ (a i).j ∧ 3 ≤ (bandSpecNat k.val).2.2.1 - (a i).j ∧
            (a i).j ≤ 3 * (a i).b ∧
            (bandSpecNat k.val).2.2.1 - (a i).j ≤ 3 * ((bandSpecNat k.val).1 + (rb - (bandSpecNat k.val).1) - (a i).b) := by
          rw [hb_eq]
          have h1 := (ha i).2.2; have h2 := (ha j).2.2
          have hbj_eq : rb - (a i).b = (a j).b := by omega
          have hjj_eq : (bandSpecNat k.val).2.2.1 - (a i).j = (a j).j := by omega
          rw [hbj_eq, hjj_eq]
          exact ⟨hbi_pos, hbj_pos, hji3, hjj3, h1, h2⟩
        rw [ite_eq_left hcond] at hchk4
        have hle := of_decide_eq_true hchk4
        rw [hb_eq] at hle
        have hbj_eq : rb - (a i).b = (a j).b := by omega
        have hjj_eq : (bandSpecNat k.val).2.2.1 - (a i).j = (a j).j := by omega
        rw [hbj_eq, hjj_eq] at hle
        have hsi : a i = ⟨(a i).b, (a i).j, 1⟩ := by
          cases h : a i with | mk b j t => simp only [h] at hti ⊢; rw [hti]
        have hsj' : a j = ⟨(a j).b, (a j).j, 1⟩ := by
          cases h : a j with | mk b j t => simp only [h] at htj ⊢; rw [htj]
        rw [hsi, hsj']
        exact hle

end Koala6974.Left2276Bands
