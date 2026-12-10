import ProximityPrize.SubmissionLower.Left2276Bank12072Core
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 300000

namespace Left2276Bank12072.Rem

open Finset
open K1_13_2 (Flag cumulative cappedCount targetCount oldCount)
open Wide50EulerPrimary (cumI cumP cumulative_eq cappedCountI cappedCount_eq
  oldCountI oldCount_eq targetCountI targetCount_eq kernelLowerI)
open ExpandedTaper6970.RemFast (SP spv spAdd spSub spScale spDiff kMinN
  cpN cnN cumPN spv_add spv_sub spv_scale spv_cumPN spDiff_eq kMinN_eq
  cumNat cumNat_eq cumPrefixPN cumPrefixPN_eq oldPN spv_oldPN targetPN spv_targetPN
  kernelPN spv_kernelPN cappedPN spv_cappedPN)
open scoped BigOperators

def cumLead12 (d u : ℤ) : ℤ :=
  if d < 0 then 0 else TaperMoments.cumPrefix d.toNat u.toNat

theorem prefix_step12 (d u : ℤ) : cumLead12 d (u + 1) - cumLead12 d u = 24 * cumulative d u := by
  by_cases hd : d < 0
  · simp [cumLead12, cumulative, hd]
  by_cases hu : u < 0
  · have hx : (u + 1).toNat = 0 := by omega
    have hy : u.toNat = 0 := by omega
    simp [cumLead12, hd, hx, hy, cumulative, hu]
  · have hx : (u + 1).toNat = u.toNat + 1 := by omega
    have hdc : (d.toNat : ℤ) = d := by omega
    have huc : (u.toNat : ℤ) = u := by omega
    simp only [cumLead12, ite_eq_right hd, hx, TaperMoments.cumPrefix_succ, hdc, huc, add_sub_cancel_left]

theorem prefix_range12 (d u : ℤ) (n : ℕ) :
    24 * (∑ a ∈ range n, cumulative d (u - (a : ℤ))) =
      cumLead12 d (u + 1) - cumLead12 d (u + 1 - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ, mul_add, ih, ← prefix_step12]
      push_cast
      ring_nf

theorem capped12_range (d u : ℤ) (n : ℕ) (hu : u ≤ 5179) :
    24 * (∑ a ∈ range n, cappedCountI d (u - (a : ℤ)) 1726) =
      cumLead12 d (u + 1) - cumLead12 d (u + 1 - n) := by
  have h1 : ∀ a ∈ range n, cappedCountI d (u - (a : ℤ)) 1726 = cumulative d (u - (a : ℤ)) := by
    intro a _
    rw [← cappedCount_eq]
    exact capped12_eq_cum d (u - (a : ℤ)) (by omega)
  rw [sum_congr rfl h1, prefix_range12]

def activeFee12 (q a : ℕ) : ℤ := oldCountI (activeRowFlag12 q a)
def targetFee12 (q a : ℕ) : ℤ := targetCountI (rowFlag12 q a)

private theorem active_nonneg12 (q a : ℕ) : 0 ≤ activeFee12 q a := by
  rw [activeFee12, ← oldCount_eq, ← K1_13_2_2_3.proof K1_13_2_2_2.proof]
  positivity

private theorem target_nonneg12 (q a : ℕ) : 0 ≤ targetFee12 q a := by
  rw [targetFee12, ← targetCount_eq, ← K1_13_2_2_4.proof K1_13_2_2_2.proof]
  positivity

theorem cell_le_active12 (q a : ℕ) : (remainderCell12 q a : ℤ) ≤ activeFee12 q a := by
  unfold remainderCell12
  dsimp only
  split
  · exact active_nonneg12 q a
  · have h := active_nonneg12 q a
    unfold activeFee12 at h ⊢
    omega

theorem cell_le_target12 (q a : ℕ) : (remainderCell12 q a : ℤ) ≤ targetFee12 q a := by
  have ht := target_nonneg12 q a
  unfold remainderCell12
  dsimp only
  split
  · exact ht
  · have hK : kernelLowerI (rowFlag12 q a) = oldCountI (rowFlag12 q a) - targetFee12 q a := by
      simp [kernelLowerI, targetFee12, rowFlag12]
    rw [hK]
    omega

def win12 (d u : ℤ) (n : ℕ) : ℤ := cumLead12 d (u + 1) - cumLead12 d (u + 1 - n)

def activeRun12 (q lo n : ℕ) : ℤ :=
  let d : ℤ := (min q (cap12 q) : ℕ)
  let u := if lo < 8994 then 24 * n * cumulative d 5179
    else win12 d (14172 - (lo : ℤ)) n
  u - win12 d (5178 - (lo : ℤ)) n

def targetRun12 (q lo n : ℕ) : ℤ :=
  let d : ℤ := (min q (cap12 q) : ℕ)
  let bal := 8993 - (q : ℤ) + d
  if bal < 0 then 0 else
    let rem := min d (bal / 4) + 1
    let u := 14172 - (q : ℤ) - (lo : ℤ)
    let v := 5178 - (lo : ℤ)
    win12 d u n - win12 (d - rem) (u - 3 * rem) n -
      win12 d v n + win12 (d - rem) v n

theorem activeRun12_eq (q lo n : ℕ) (h : lo + n ≤ 8994 ∨ 8994 ≤ lo) :
    24 * (∑ a ∈ range n, activeFee12 q (lo + a)) = activeRun12 q lo n := by
  let d : ℤ := (min q (cap12 q) : ℕ)
  have hrow (a : ℕ) :
      activeFee12 q (lo + a) = cappedCountI d (min 5179 (14172 - (lo : ℤ) - (a : ℤ))) 1726 -
        cappedCountI d (5178 - (lo : ℤ) - (a : ℤ)) 1726 := by
    unfold activeFee12 oldCountI activeRowFlag12 rowFlag12
    dsimp only
    have hU : (8993 : ℤ) - (((lo + a : ℕ) : ℤ) - 5179) = 14172 - (lo : ℤ) - (a : ℤ) := by
      push_cast; ring
    have hL : -(((lo + a : ℕ) : ℤ) - 5179) - 1 = 5178 - (lo : ℤ) - (a : ℤ) := by
      push_cast; ring
    rw [hU, hL, min_eq_right (by omega : (5178 : ℤ) - (lo : ℤ) - (a : ℤ) ≤
      min 5179 (14172 - (lo : ℤ) - (a : ℤ)))]
  simp_rw [hrow]
  unfold activeRun12 win12
  dsimp only
  rw [sum_sub_distrib, mul_sub, capped12_range d (5178 - (lo : ℤ)) n (by omega)]
  by_cases hx : lo < 8994
  · rw [ite_eq_left hx]
    have hi (a : ℕ) (ha : a ∈ range n) :
        cappedCountI d (min 5179 (14172 - (lo : ℤ) - (a : ℤ))) 1726 = cumulative d 5179 := by
      have ha' := mem_range.mp ha
      rw [min_eq_left (by omega : (5179 : ℤ) ≤ 14172 - (lo : ℤ) - (a : ℤ)), ← cappedCount_eq]
      exact capped12_eq_cum d 5179 (by decide)
    rw [sum_congr rfl hi]
    simp only [sum_const, card_range, nsmul_eq_mul]
    dsimp only [d]; ring
  · rw [ite_eq_right hx]
    have hi (a : ℕ) : min (5179 : ℤ) (14172 - (lo : ℤ) - (a : ℤ)) =
        14172 - (lo : ℤ) - (a : ℤ) := min_eq_right (by omega)
    simp_rw [hi]
    rw [capped12_range d (14172 - (lo : ℤ)) n (by omega)]

theorem targetRun12_eq (q lo n : ℕ) :
    24 * (∑ a ∈ range n, targetFee12 q (lo + a)) = targetRun12 q lo n := by
  let d : ℤ := (min q (cap12 q) : ℕ)
  let bal : ℤ := 8993 - (q : ℤ) + d
  let rem : ℤ := min d (bal / 4) + 1
  let u : ℤ := 14172 - (q : ℤ) - (lo : ℤ)
  let v : ℤ := 5178 - (lo : ℤ)
  have hmain (a : ℕ) :
      targetFee12 q (lo + a) = if bal < 0 then 0 else
        cumulative d (u - (a : ℤ)) - cumulative (d - rem) (u - 3 * rem - (a : ℤ)) -
          cumulative d (v - (a : ℤ)) + cumulative (d - rem) (v - (a : ℤ)) := by
    have hB : (rowFlag12 q (lo + a)).order - 1 - (rowFlag12 q (lo + a)).lower +
        (rowFlag12 q (lo + a)).degree = bal := by simp only [rowFlag12]; dsimp [bal, d]; ring
    have hU : (rowFlag12 q (lo + a)).order - 1 = u - (a : ℤ) := by
      simp only [rowFlag12]; dsimp [u]; ring
    have hV : (rowFlag12 q (lo + a)).lower - 1 = v - (a : ℤ) := by
      simp only [rowFlag12]; dsimp [v]; ring
    unfold targetFee12 targetCountI
    dsimp only
    rw [hB, hU, hV]
    by_cases hb : bal < 0
    · simp only [ite_eq_left hb]
    · simp only [ite_eq_right hb, ← cumulative_eq]
      change cumulative d (u - (a : ℤ)) - cumulative (d - rem) (u - (a : ℤ) - 3 * rem) -
          cumulative d (v - (a : ℤ)) + cumulative (d - rem) (v - (a : ℤ)) = _
      rw [show u - (a : ℤ) - 3 * rem = u - 3 * rem - (a : ℤ) by ring]
  simp_rw [hmain]
  change _ = if bal < 0 then 0 else
    win12 d u n - win12 (d - rem) (u - 3 * rem) n - win12 d v n + win12 (d - rem) v n
  by_cases hb : bal < 0
  · simp only [ite_eq_left hb, sum_const_zero, mul_zero]
  · simp only [ite_eq_right hb, sum_add_distrib, sum_sub_distrib, mul_add, mul_sub, prefix_range12, win12]

def remainderChunk12 (lo n : ℕ) : ℕ :=
  TaperBudget.sumRange (fun q => remainderRow12 (lo + q)) n

theorem remainderChunk12_add (lo a b : ℕ) :
    remainderChunk12 lo (a + b) = remainderChunk12 lo a + remainderChunk12 (lo + a) b := by
  simp only [remainderChunk12, TaperBudget.sumRange_eq, Finset.sum_range_add, Nat.add_assoc]

theorem remainderChunk12_plateau : remainderChunk12 5179 (10542 - 5179) = 0 := by
  rw [remainderChunk12, TaperBudget.sumRange_eq]
  apply Finset.sum_eq_zero
  intro q hq
  have hq' := Finset.mem_range.mp hq
  have h : 5179 ≤ 5179 + q ∧ 5179 + q < 10542 := by omega
  simp [remainderRow12, h]

theorem remainderChunk12_zero_lo (n : ℕ) :
    remainderChunk12 0 n = TaperBudget.sumRange remainderRow12 n := by
  unfold remainderChunk12
  have h : (fun q => remainderRow12 (0 + q)) = remainderRow12 := by funext q; rw [Nat.zero_add]
  rw [h]

abbrev Run := ℕ × ℕ
abbrev RunRow := ℕ × List Run

def span : List Run → ℕ
  | [] => 0
  | (n, _) :: tail => n + span tail

def valid12 : ℕ → List Run → Bool
  | _, [] => true
  | lo, (n, m) :: tail =>
      (m != 0 || decide (lo + n ≤ 8994 ∨ 8994 ≤ lo)) && valid12 (lo + n) tail

def alternateFee12 (q a : ℕ) : ℕ :=
  let F := rowFlag12 q a
  (oldCountI F - kernelLowerI { F with degree := F.degree - valuePower12 q a }).toNat

theorem cell_le_alternate12 (q a : ℕ) : remainderCell12 q a ≤ alternateFee12 q a := by
  unfold remainderCell12 alternateFee12
  dsimp only
  split
  · exact Nat.zero_le _
  · omega

def selectRun12 (q lo n m : ℕ) : ℤ :=
  if m = 0 then activeRun12 q lo n else
  if m = 2 then targetRun12 q lo n else
  24 * ((TaperBudget.sumRange (fun j => alternateFee12 q (lo + j)) n : ℕ) : ℤ)

def replay12 : ℕ → ℕ → List Run → ℤ
  | _, _, [] => 0
  | q, lo, (n, m) :: tail => selectRun12 q lo n m + replay12 q (lo + n) tail

theorem selectRun12_le (q lo n m : ℕ) (h : m = 0 → lo + n ≤ 8994 ∨ 8994 ≤ lo) :
    24 * (∑ a ∈ range n, (remainderCell12 q (lo + a) : ℤ)) ≤ selectRun12 q lo n m := by
  unfold selectRun12
  split
  · rename_i hm
    rw [← activeRun12_eq q lo n (h hm)]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => cell_le_active12 q (lo + a)) (by decide)
  · split
    · rw [← targetRun12_eq]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => cell_le_target12 q (lo + a)) (by decide)
    · rw [TaperBudget.sumRange_eq, Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun a _ => by exact_mod_cast cell_le_alternate12 q (lo + a)) (by decide)

theorem replay12_le (q lo : ℕ) (runs : List Run) (h : valid12 lo runs = true) :
    24 * (∑ a ∈ range (span runs), (remainderCell12 q (lo + a) : ℤ)) ≤ replay12 q lo runs := by
  induction runs generalizing lo with
  | nil => simp [span, replay12]
  | cons entry tail ih =>
      obtain ⟨n, m⟩ := entry
      simp only [valid12, Bool.and_eq_true] at h
      have hc : m = 0 → lo + n ≤ 8994 ∨ 8994 ≤ lo := by intro hm; subst m; simpa using h.1
      simp only [span, sum_range_add, mul_add, replay12, ← Nat.add_assoc lo n]
      exact add_le_add (selectRun12_le q lo n m hc) (ih (lo + n) h.2)

theorem certifyRow12 (q bill : ℕ) (runs : List Run)
    (hlen : span runs = 14173 - q) (hv : valid12 0 runs = true)
    (hpaid : replay12 q 0 runs ≤ 24 * (bill : ℤ)) : remainderRow12 q ≤ bill := by
  unfold remainderRow12
  split
  · exact Nat.zero_le _
  · have h := replay12_le q 0 runs hv
    rw [hlen] at h
    simp only [TaperBudget.sumRange_eq, ← Nat.cast_sum, Nat.zero_add] at h ⊢
    omega

def batchCost12 : List RunRow → ℕ
  | [] => 0
  | (bill, _) :: tail => bill + batchCost12 tail

-- Fast pure-Nat kernel verifier (reusing RemFast.cumNat & cumPrefixPN!)
def cap12N (q : ℕ) : ℕ :=
  cond (Nat.blt q 10542) 5179 (Nat.div (Nat.sub 401808 (Nat.mul 27 q)) 25)

theorem cap12N_eq (q : ℕ) : cap12N q = cap12 q := by
  unfold cap12N cap12
  by_cases h : q < 10542
  · rw [ite_eq_left h]; simp [Nat.blt_eq, h]
  · rw [ite_eq_right h]; simp [Nat.blt_eq, h]; rfl

def deg12N (q : ℕ) : ℕ := kMinN q (cap12N q)

theorem deg12N_eq (q : ℕ) : deg12N q = min q (cap12 q) := by
  rw [deg12N, kMinN_eq, cap12N_eq]

def cumLeadPN (d : ℕ) (u : ℤ) : SP :=
  match u with
  | Int.ofNat n => cumPrefixPN d n
  | Int.negSucc _ => (0, 0)

theorem spv_cumLeadPN (d : ℕ) (u : ℤ) : spv (cumLeadPN d u) = cumLead12 (d : ℤ) u := by
  unfold cumLeadPN cumLead12
  rw [ite_eq_right (by omega : ¬ (d : ℤ) < 0)]
  cases u with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]
    exact (cumPrefixPN_eq d n).symm
  | negSucc k =>
    have h0 : (Int.negSucc k).toNat = 0 := rfl
    rw [h0, Int.toNat_natCast, ← TaperMoments.cumulative_prefix d 0]
    simp [spv]

def winPN (d : ℕ) (u : ℤ) (n : ℕ) : SP :=
  spSub (cumLeadPN d (u + 1)) (cumLeadPN d (u + 1 - n))

theorem spv_winPN (d : ℕ) (u : ℤ) (n : ℕ) : spv (winPN d u n) = win12 (d : ℤ) u n := by
  unfold winPN win12
  rw [spv_sub, spv_cumLeadPN, spv_cumLeadPN]

-- Pure-Nat window: winNat d a b n = win12 d (a - b) n where u + 1 = (a + 1) - b
def winNat (d uPlus1 subB n : ℕ) : SP :=
  spSub
    (cond (Nat.ble subB uPlus1) (cumPrefixPN d (Nat.sub uPlus1 subB)) (0, 0))
    (cond (Nat.ble (Nat.add subB n) uPlus1) (cumPrefixPN d (Nat.sub uPlus1 (Nat.add subB n))) (0, 0))

private theorem spv_cumPrefixOpt (d x y : ℕ) :
    spv (cond (Nat.ble y x) (cumPrefixPN d (Nat.sub x y)) (0, 0)) =
      cumLead12 (d : ℤ) ((x : ℤ) - (y : ℤ)) := by
  by_cases h : y ≤ x
  · rw [Nat.ble_eq_true_of_le h]
    have e : (x : ℤ) - (y : ℤ) = ((Nat.sub x y : ℕ) : ℤ) := by simp only [Nat.sub_eq]; omega
    rw [e, ← spv_cumLeadPN]; rfl
  · have hb : Nat.ble y x = false := by
      cases e : Nat.ble y x with
      | true => exact absurd (Nat.le_of_ble_eq_true e) h
      | false => rfl
    rw [hb]
    have e : ∃ k, (x : ℤ) - (y : ℤ) = Int.negSucc k := ⟨y - x - 1, by omega⟩
    obtain ⟨k, hk⟩ := e
    rw [hk, ← spv_cumLeadPN]; rfl

theorem spv_winNat (d x y n : ℕ) :
    spv (winNat d x y n) = win12 (d : ℤ) ((x : ℤ) - (y : ℤ) - 1) n := by
  unfold winNat win12
  rw [spv_sub, spv_cumPrefixOpt, spv_cumPrefixOpt]
  have e1 : (x : ℤ) - (y : ℤ) - 1 + 1 = (x : ℤ) - (y : ℤ) := by ring
  have e2 : (x : ℤ) - ((Nat.add y n : ℕ) : ℤ) = (x : ℤ) - (y : ℤ) - (n : ℤ) := by
    simp only [Nat.add_eq]; push_cast; ring
  rw [e1, e2]

def winNatSub (d r x y n : ℕ) : SP :=
  cond (Nat.ble r d) (winNat (Nat.sub d r) x y n) (0, 0)

theorem spv_winNatSub (d r x y n : ℕ) :
    spv (winNatSub d r x y n) = win12 ((d : ℤ) - (r : ℤ)) ((x : ℤ) - (y : ℤ) - 1) n := by
  unfold winNatSub
  by_cases h : r ≤ d
  · rw [Nat.ble_eq_true_of_le h]
    have e : (d : ℤ) - (r : ℤ) = ((Nat.sub d r : ℕ) : ℤ) := by simp only [Nat.sub_eq]; omega
    rw [e]; exact spv_winNat (Nat.sub d r) x y n
  · have hb : Nat.ble r d = false := by
      cases e : Nat.ble r d with
      | true => exact absurd (Nat.le_of_ble_eq_true e) h
      | false => rfl
    rw [hb]
    unfold win12 cumLead12
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]; rfl

def activeRunF12 (d lo n : ℕ) : SP :=
  let u := cond (Nat.blt lo 8994)
    (spScale (Nat.mul 24 n) (cumNat d 5179))
    (winNat d 14173 lo n)
  spSub u (winNat d 5179 lo n)

theorem spv_activeRunF12 (q lo n : ℕ) :
    spv (activeRunF12 (deg12N q) lo n) = activeRun12 q lo n := by
  unfold activeRunF12 activeRun12
  rw [deg12N_eq, spv_sub, spv_winNat]
  have hv : ((5179 : ℕ) : ℤ) - (lo : ℤ) - 1 = 5178 - (lo : ℤ) := by ring
  rw [hv]
  congr 1
  by_cases h : lo < 8994
  · rw [ite_eq_left h, Nat.blt_eq.mpr h, Bool.cond_true]
    rw [spv_scale, cumNat_eq, spv_cumPN, ← Wide50EulerPrimary.cumulative_eq]
    simp only [Nat.mul_eq]; push_cast; ring
  · have hb : Nat.blt lo 8994 = false := Bool.eq_false_iff.mpr (fun he => h (Nat.blt_eq.mp he))
    rw [ite_eq_right h, hb, Bool.cond_false, spv_winNat]
    have hu : ((14173 : ℕ) : ℤ) - (lo : ℤ) - 1 = 14172 - (lo : ℤ) := by ring
    rw [hu]

def targetRunF12 (q d lo n : ℕ) : SP :=
  cond (Nat.blt (Nat.add 8993 d) q) (0, 0)
    (let rem := Nat.add (kMinN d (Nat.div (Nat.sub (Nat.add 8993 d) q) 4)) 1
     let qa := Nat.add q lo
     spAdd
       (spSub (spSub (winNat d 14173 qa n) (winNatSub d rem 14173 (Nat.add qa (Nat.mul 3 rem)) n))
              (winNat d 5179 lo n))
       (winNatSub d rem 5179 lo n))

theorem spv_targetRunF12 (q lo n : ℕ) :
    spv (targetRunF12 q (deg12N q) lo n) = targetRun12 q lo n := by
  unfold targetRunF12 targetRun12
  rw [deg12N_eq]
  set d := min q (cap12 q)
  by_cases hlt : 8993 + d < q
  · have hblt : Nat.blt (Nat.add 8993 d) q = true := Nat.blt_eq.mpr hlt
    rw [hblt, Bool.cond_true, ite_eq_left (by omega)]; rfl
  · have hblt : Nat.blt (Nat.add 8993 d) q = false :=
      Bool.eq_false_iff.mpr (fun he => hlt (Nat.blt_eq.mp he))
    rw [hblt, Bool.cond_false, ite_eq_right (by omega)]
    set rem := Nat.add (kMinN d (Nat.div (Nat.sub (Nat.add 8993 d) q) 4)) 1
    have hrem : min (d : ℤ) ((8993 - (q : ℤ) + (d : ℤ)) / 4) + 1 = (rem : ℤ) := by
      dsimp only [rem]; rw [kMinN_eq]
      have hdiv : (8993 - (q : ℤ) + (d : ℤ)) / 4 = (((8993 + d - q) / 4 : ℕ) : ℤ) := by omega
      change min (d : ℤ) ((8993 - (q : ℤ) + (d : ℤ)) / 4) + 1 =
        ((min d ((8993 + d - q) / 4) + 1 : ℕ) : ℤ)
      rw [hdiv]; omega
    rw [hrem, spv_add, spv_sub, spv_sub, spv_winNat, spv_winNatSub, spv_winNat, spv_winNatSub]
    have e1 : ((14173 : ℕ) : ℤ) - ((Nat.add q lo : ℕ) : ℤ) - 1 = 14172 - (q : ℤ) - (lo : ℤ) := by
      simp only [Nat.add_eq]; push_cast; ring
    have e2 : ((14173 : ℕ) : ℤ) - ((Nat.add (Nat.add q lo) (Nat.mul 3 rem) : ℕ) : ℤ) - 1 =
        14172 - (q : ℤ) - (lo : ℤ) - 3 * (rem : ℤ) := by
      simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
    have e3 : ((5179 : ℕ) : ℤ) - (lo : ℤ) - 1 = 5178 - (lo : ℤ) := by ring
    rw [e1, e2, e3]

-- Pure-Nat alternateFee12 (no cap subtraction needed since u <= 5179 < 5181!)
private theorem spv_capped12Nat (d u : ℕ) (hu : u ≤ 5179) :
    spv (cumNat d u) = spv (cappedPN (d : ℤ) (u : ℤ) 1726) := by
  rw [spv_cappedPN, ← cappedCount_eq, capped12_eq_cum (d : ℤ) (u : ℤ) (by omega),
      Wide50EulerPrimary.cumulative_eq, ← spv_cumPN, cumNat_eq]

def oldNatLo12 (d a : ℕ) : SP :=
  cond (Nat.ble a 5178) (cumNat d (Nat.sub 5178 a)) (0, 0)

private theorem spv_oldNat12 (d a : ℕ) (ord : ℤ) :
    spv (spSub (cumNat d 5179) (oldNatLo12 d a)) =
      spv (oldPN ⟨(d : ℤ), -((a : ℤ) - 5179), 5179, 1726, ord⟩) := by
  unfold oldPN oldNatLo12
  dsimp only
  rw [spv_sub, spv_sub, spv_capped12Nat d 5179 (by decide)]
  congr 1
  have hm : min (5179 : ℤ) (-((a : ℤ) - 5179) - 1) = 5178 - (a : ℤ) := by omega
  rw [hm]
  by_cases ha : a ≤ 5178
  · rw [Nat.ble_eq_true_of_le ha]
    have ea : 5178 - (a : ℤ) = ((Nat.sub 5178 a : ℕ) : ℤ) := by simp only [Nat.sub_eq]; omega
    rw [ea]; exact spv_capped12Nat d (Nat.sub 5178 a) (by simp only [Nat.sub_eq]; omega)
  · have hb : Nat.ble a 5178 = false := by
      cases e : Nat.ble a 5178 with
      | true => exact absurd (Nat.le_of_ble_eq_true e) ha
      | false => rfl
    rw [hb]
    unfold cappedPN
    rw [ite_eq_right (by decide : ¬ (1726 : ℤ) < 0)]
    have e1 : ∃ k, 5178 - (a : ℤ) = Int.negSucc k := ⟨a - 5179, by omega⟩
    have e2 : ∃ k, 5178 - (a : ℤ) - 3 * (1726 + 1) = Int.negSucc k := ⟨a + 2, by omega⟩
    obtain ⟨k1, hk1⟩ := e1; obtain ⟨k2, hk2⟩ := e2
    unfold cumPN; rw [hk2, hk1]
    generalize ((d : ℤ) - 1726 - 1) = d1
    cases d1 <;> rfl

private theorem cumPN_of_sub_le12 (d x y : ℕ) :
    cumPN (d : ℤ) ((x : ℤ) - (y : ℤ)) = cond (Nat.ble y x) (cumNat d (Nat.sub x y)) (0, 0) := by
  by_cases h : y ≤ x
  · rw [Nat.ble_eq_true_of_le h]
    have e : (x : ℤ) - (y : ℤ) = ((Nat.sub x y : ℕ) : ℤ) := by simp only [Nat.sub_eq]; omega
    rw [e, cumNat_eq]; rfl
  · have hb : Nat.ble y x = false := by
      cases e : Nat.ble y x with
      | true => exact absurd (Nat.le_of_ble_eq_true e) h
      | false => rfl
    rw [hb]
    have e : ∃ k, (x : ℤ) - (y : ℤ) = Int.negSucc k := ⟨y - x - 1, by omega⟩
    obtain ⟨k, hk⟩ := e; unfold cumPN; rw [hk]; rfl

private theorem cumPN_of_sub2_le12 (d r x y : ℕ) :
    cumPN ((d : ℤ) - (r : ℤ)) ((x : ℤ) - (y : ℤ)) =
      cond (Nat.ble r d && Nat.ble y x) (cumNat (Nat.sub d r) (Nat.sub x y)) (0, 0) := by
  by_cases hd : r ≤ d
  · rw [Nat.ble_eq_true_of_le hd, Bool.true_and]
    have ed : (d : ℤ) - (r : ℤ) = ((Nat.sub d r : ℕ) : ℤ) := by simp only [Nat.sub_eq]; omega
    rw [ed]; exact cumPN_of_sub_le12 (Nat.sub d r) x y
  · have hb : Nat.ble r d = false := by
      cases e : Nat.ble r d with
      | true => exact absurd (Nat.le_of_ble_eq_true e) hd
      | false => rfl
    rw [hb, Bool.false_and]
    have ed : ∃ k, (d : ℤ) - (r : ℤ) = Int.negSucc k := ⟨r - d - 1, by omega⟩
    obtain ⟨k, hk⟩ := ed; unfold cumPN; rw [hk]; rfl

def targetNat12R2 (d' a _rem qa hasD dr r3 : ℕ) : SP :=
  spAdd (spSub (spSub
    (cond (Nat.ble qa 14172) (cumNat d' (Nat.sub 14172 qa)) (0, 0))
    (cond (Nat.beq hasD 1 && Nat.ble (Nat.add qa r3) 14172)
      (cumNat dr (Nat.sub 14172 (Nat.add qa r3))) (0, 0)))
    (cond (Nat.ble a 5178) (cumNat d' (Nat.sub 5178 a)) (0, 0)))
    (cond (Nat.beq hasD 1 && Nat.ble a 5178) (cumNat dr (Nat.sub 5178 a)) (0, 0))

def targetNat12R (q d' a rem : ℕ) : SP :=
  targetNat12R2 d' a rem (Nat.add q a) (cond (Nat.ble rem d') 1 0) (Nat.sub d' rem) (Nat.mul 3 rem)

def targetNat12 (q d' a : ℕ) : SP :=
  cond (Nat.blt (Nat.add 8993 d') q) (0, 0)
    (targetNat12R q d' a (Nat.add (kMinN d' (Nat.div (Nat.sub (Nat.add 8993 d') q) 4)) 1))

theorem targetNat12_eq (q d' a : ℕ) :
    targetNat12 q d' a =
      targetPN ⟨(d' : ℤ), -((a : ℤ) - 5179), 5179, 1726, 8994 - (q : ℤ) - ((a : ℤ) - 5179)⟩ := by
  unfold targetNat12 targetPN
  dsimp only
  have hcond : (8994 - (q : ℤ) - ((a : ℤ) - 5179) - 1 - -((a : ℤ) - 5179) + (d' : ℤ)) =
      8993 - (q : ℤ) + (d' : ℤ) := by ring
  rw [hcond]
  by_cases hlt : 8993 + d' < q
  · have hblt : Nat.blt (Nat.add 8993 d') q = true := Nat.blt_eq.mpr hlt
    rw [hblt, Bool.cond_true, ite_eq_left (by omega)]
  · have hblt : Nat.blt (Nat.add 8993 d') q = false :=
      Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
    rw [hblt, Bool.cond_false, ite_eq_right (by omega)]
    set rem : ℕ := Nat.add (kMinN d' (Nat.div (Nat.sub (Nat.add 8993 d') q) 4)) 1
    have hrem : min (d' : ℤ) ((8993 - (q : ℤ) + (d' : ℤ)) / 4) + 1 = (rem : ℤ) := by
      dsimp only [rem]; rw [kMinN_eq]
      have hdiv : (8993 - (q : ℤ) + (d' : ℤ)) / 4 = (((8993 + d' - q) / 4 : ℕ) : ℤ) := by omega
      change min (d' : ℤ) ((8993 - (q : ℤ) + (d' : ℤ)) / 4) + 1 =
        ((min d' ((8993 + d' - q) / 4) + 1 : ℕ) : ℤ)
      rw [hdiv]; omega
    rw [hrem]
    unfold targetNat12R targetNat12R2
    have hhas : Nat.beq (cond (Nat.ble rem d') 1 0) 1 = Nat.ble rem d' := by
      cases Nat.ble rem d' <;> rfl
    rw [hhas]
    have e2 : 8994 - (q : ℤ) - ((a : ℤ) - 5179) - 1 - 3 * (rem : ℤ) =
        ((14172 : ℕ) : ℤ) - ((Nat.add (Nat.add q a) (Nat.mul 3 rem) : ℕ) : ℤ) := by
      simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
    have e1 : 8994 - (q : ℤ) - ((a : ℤ) - 5179) - 1 = ((14172 : ℕ) : ℤ) - ((Nat.add q a : ℕ) : ℤ) := by
      simp only [Nat.add_eq]; push_cast; ring
    have e3 : -((a : ℤ) - 5179) - 1 = ((5178 : ℕ) : ℤ) - (a : ℤ) := by push_cast; ring
    rw [e2, e1, e3, cumPN_of_sub_le12, cumPN_of_sub2_le12, cumPN_of_sub_le12, cumPN_of_sub2_le12]

def altFNat12D (q d : ℕ) (oldHi : SP) (a d' : ℕ) : ℕ :=
  spDiff (spSub (spSub oldHi (oldNatLo12 d a))
    (spSub (spSub (cumNat d' 5179) (oldNatLo12 d' a)) (targetNat12 q d' a)))

def altFNat12V (q d : ℕ) (oldHi : SP) (a vp : ℕ) : ℕ :=
  cond (Nat.beq vp 0) (spDiff (targetNat12 q d a)) (altFNat12D q d oldHi a (Nat.sub d vp))

def altFNat12 (q d : ℕ) (oldHi : SP) (a : ℕ) : ℕ :=
  altFNat12V q d oldHi a
    (cond (Nat.ble 10542 q) (kMinN d (Nat.sub (Nat.add 8994 d) (Nat.add q (Nat.mul 4 a)))) 0)

theorem altFNat12_eq (q a : ℕ) :
    altFNat12 q (deg12N q) (cumNat (deg12N q) 5179) a = alternateFee12 q a := by
  have hvp : cond (Nat.ble 10542 q)
      (kMinN (deg12N q) (Nat.sub (Nat.add 8994 (deg12N q)) (Nat.add q (Nat.mul 4 a)))) 0 =
      valuePower12 q a := by
    unfold valuePower12; rw [deg12N_eq]
    by_cases hq : 10542 ≤ q
    · rw [ite_eq_left hq, Nat.ble_eq_true_of_le hq, kMinN_eq]; rfl
    · have hb : Nat.ble 10542 q = false := by
        cases e : Nat.ble 10542 q with
        | true => exact absurd (Nat.le_of_ble_eq_true e) hq
        | false => rfl
      rw [ite_eq_right hq, hb]; rfl
  have hvle : valuePower12 q a ≤ deg12N q := by
    unfold valuePower12; rw [deg12N_eq]
    by_cases hq : 10542 ≤ q
    · rw [ite_eq_left hq]; exact Nat.min_le_left _ _
    · rw [ite_eq_right hq]; exact Nat.zero_le _
  unfold altFNat12 altFNat12V
  rw [hvp]
  set d := deg12N q
  set vp := valuePower12 q a
  have hd : d = min q (cap12 q) := deg12N_eq q
  have hF : rowFlag12 q a = ⟨(d : ℤ), -((a : ℤ) - 5179), 5179, 1726, 8994 - (q : ℤ) - ((a : ℤ) - 5179)⟩ := by
    simp [rowFlag12, hd]
  have hF' : { rowFlag12 q a with degree := (rowFlag12 q a).degree - vp } =
      ⟨((Nat.sub d vp : ℕ) : ℤ), -((a : ℤ) - 5179), 5179, 1726, 8994 - (q : ℤ) - ((a : ℤ) - 5179)⟩ := by
    rw [hF]; simp only [Nat.sub_eq, Nat.cast_sub hvle]
  have hK' : kernelLowerI { rowFlag12 q a with degree := (rowFlag12 q a).degree - vp } =
      spv (spSub (spSub (cumNat (Nat.sub d vp) 5179) (oldNatLo12 (Nat.sub d vp) a))
        (targetNat12 q (Nat.sub d vp) a)) := by
    rw [← spv_kernelPN, hF']
    unfold kernelPN
    have hcond : (((Nat.sub d vp : ℕ) : ℤ) < 0 || (5179 : ℤ) < 0 || (1726 : ℤ) < 0) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [ite_eq_right (by rw [hcond]; decide), spv_sub, spv_sub, ← spv_oldNat12, ← targetNat12_eq]
  have hO : oldCountI (rowFlag12 q a) = spv (spSub (cumNat d 5179) (oldNatLo12 d a)) := by
    rw [← spv_oldPN, hF, ← spv_oldNat12]
  by_cases hvp0 : vp = 0
  · rw [hvp0, Nat.beq_refl, Bool.cond_true, spDiff_eq]
    unfold alternateFee12
    dsimp only
    rw [hO, hK', hvp0]
    have hs : Nat.sub d 0 = d := Nat.sub_zero d
    rw [hs]; simp only [spv_sub]; ring_nf
  · have hb : Nat.beq vp 0 = false := Bool.eq_false_iff.mpr (fun h => hvp0 (Nat.eq_of_beq_eq_true h))
    rw [hb, Bool.cond_false]
    unfold altFNat12D alternateFee12
    dsimp only
    rw [spDiff_eq, spv_sub, hO, hK']

def sumAltF12 (q d : ℕ) (oldHi : SP) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.add (sumAltF12 q d oldHi lo n) (altFNat12 q d oldHi (Nat.add lo n))

theorem sumAltF12_eq (q lo n : ℕ) :
    sumAltF12 q (deg12N q) (cumNat (deg12N q) 5179) lo n =
      TaperBudget.sumRange (fun j => alternateFee12 q (lo + j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumAltF12, TaperBudget.sumRange, ih, altFNat12_eq, Nat.add_eq]

def selectRunF12 (q d : ℕ) (oldHi : SP) (lo n m : ℕ) : SP :=
  cond (Nat.beq m 0) (activeRunF12 d lo n)
    (cond (Nat.beq m 2) (targetRunF12 q d lo n)
      (Nat.mul 24 (sumAltF12 q d oldHi lo n), 0))

theorem spv_selectRunF12 (q lo n m : ℕ) :
    spv (selectRunF12 q (deg12N q) (cumNat (deg12N q) 5179) lo n m) = selectRun12 q lo n m := by
  unfold selectRunF12 selectRun12
  by_cases hm0 : m = 0
  · subst hm0; rw [Nat.beq_refl, Bool.cond_true, ite_eq_left rfl, spv_activeRunF12]
  · have hb0 : Nat.beq m 0 = false := Bool.eq_false_iff.mpr (fun h => hm0 (Nat.eq_of_beq_eq_true h))
    rw [hb0, Bool.cond_false, ite_eq_right hm0]
    by_cases hm2 : m = 2
    · subst hm2; rw [Nat.beq_refl, Bool.cond_true, ite_eq_left rfl, spv_targetRunF12]
    · have hb2 : Nat.beq m 2 = false := Bool.eq_false_iff.mpr (fun h => hm2 (Nat.eq_of_beq_eq_true h))
      rw [hb2, Bool.cond_false, ite_eq_right hm2]
      unfold spv
      rw [sumAltF12_eq]
      simp only [Nat.mul_eq, Nat.cast_zero, sub_zero, Nat.cast_mul, Nat.cast_ofNat]

def replayF12 (q d : ℕ) (oldHi : SP) : ℕ → List Run → SP
  | _, [] => (0, 0)
  | lo, (n, m) :: tail => spAdd (selectRunF12 q d oldHi lo n m) (replayF12 q d oldHi (Nat.add lo n) tail)

theorem spv_replayF12 (q lo : ℕ) (runs : List Run) :
    spv (replayF12 q (deg12N q) (cumNat (deg12N q) 5179) lo runs) = replay12 q lo runs := by
  induction runs generalizing lo with
  | nil => rfl
  | cons entry tail ih =>
      obtain ⟨n, m⟩ := entry
      simp only [replayF12, replay12, spv_add, spv_selectRunF12, ih, Nat.add_eq]

def verifyRowF12 (q bill : ℕ) (runs : List Run) : Bool :=
  let d := deg12N q
  let oldHi := cumNat d 5179
  let r := replayF12 q d oldHi 0 runs
  Nat.beq (span runs) (Nat.sub 14173 q) &&
    valid12 0 runs &&
    Nat.ble r.1 (Nat.add r.2 (Nat.mul 24 bill))

def verifyBatchF12 : ℕ → List RunRow → Bool
  | _, [] => true
  | q, (bill, runs) :: tail => verifyRowF12 q bill runs && verifyBatchF12 (Nat.add q 1) tail

theorem verifyBatchF12_sound (lo : ℕ) (data : List RunRow) (h : verifyBatchF12 lo data = true) :
    remainderChunk12 lo data.length ≤ batchCost12 data := by
  induction data generalizing lo with
  | nil => simp [remainderChunk12, TaperBudget.sumRange, batchCost12]
  | cons qs rest ih =>
      obtain ⟨bill, runs⟩ := qs
      simp only [verifyBatchF12, Bool.and_eq_true] at h
      have hrow := h.1
      unfold verifyRowF12 at hrow
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hrow
      have hpaid : replay12 lo 0 runs ≤ 24 * (bill : ℤ) := by
        rw [← spv_replayF12]
        unfold spv
        omega
      have he := certifyRow12 lo bill runs hrow.1.1 hrow.1.2 hpaid
      have hr := ih (lo + 1) h.2
      simp only [List.length_cons, batchCost12]
      rw [Nat.add_comm rest.length 1, remainderChunk12_add]
      have hs : remainderChunk12 lo 1 = remainderRow12 lo := by
        simp only [remainderChunk12, TaperBudget.sumRange, Nat.add_zero, Nat.zero_add]
      rw [hs]
      change remainderRow12 lo + remainderChunk12 (lo + 1) rest.length ≤ bill + batchCost12 rest
      omega

theorem joinRemainder12 (lo a b mid len x y z : ℕ)
    (hm : lo + a = mid) (hl : a + b = len) (hz : x + y = z)
    (hx : remainderChunk12 lo a ≤ x) (hy : remainderChunk12 mid b ≤ y) :
    remainderChunk12 lo len ≤ z := by
  rw [← hl, remainderChunk12_add, hm, ← hz]
  exact Nat.add_le_add hx hy

end Left2276Bank12072.Rem
