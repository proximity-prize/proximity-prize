import ProximityPrize.SubmissionLower.Z6970ExpandedRemainderCompute
import ProximityPrize.SubmissionLower.Wide50EulerPrimaryFamily
set_option Elab.async false

-- merged module Z6970ExpandedRemainderPrefix
section Merged_Z6970ExpandedRemainderPrefix

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

namespace ExpandedTaper6970
open Finset
open K1_13_2 (Flag cumulative cappedCount targetCount oldCount)
open Wide50EulerPrimary (cumI cumP cumulative_eq cappedCountI cappedCount_eq
  oldCountI oldCount_eq targetCountI targetCount_eq kernelLowerI)
open scoped BigOperators

def cumLead (d u : ℤ) : ℤ :=
  if d < 0 then 0 else TaperMoments.cumPrefix d.toNat u.toNat


theorem prefix_step (d u : ℤ) : cumLead d (u+1) - cumLead d u = 24 * cumulative d u := by
  by_cases hd : d < 0
  · simp [cumLead,cumulative,hd]
  by_cases hu : u < 0
  · have hx : (u+1).toNat = 0 := by omega
    have hy : u.toNat = 0 := by omega
    simp [cumLead,hd,hx,hy,cumulative,hu]
  · have hx : (u+1).toNat = u.toNat+1 := by omega
    have hdc : (d.toNat : ℤ) = d := by omega
    have huc : (u.toNat : ℤ) = u := by omega
    simp only [cumLead,if_neg hd,hx,TaperMoments.cumPrefix_succ,hdc,huc,add_sub_cancel_left]

theorem prefix_range (d u : ℤ) (n : ℕ) :
    24 * (∑ a ∈ range n, cumulative d (u-(a : ℤ))) =
      cumLead d (u+1)-cumLead d (u+1-n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ,mul_add,ih,← prefix_step]
      push_cast
      ring_nf

def cappedPrefix (d u : ℤ) : ℤ := cumLead d u - cumLead (d-501) (u-1503)

theorem capped_prefix_range (d u : ℤ) (n : ℕ) :
    24 * (∑ a ∈ range n, cappedCountI d (u-(a : ℤ)) 500) =
      cappedPrefix d (u+1)-cappedPrefix d (u+1-n) := by
  simp only [← cappedCount_eq, cappedCount, show ¬ (500 : ℤ) < 0 by decide, if_false]
  rw [sum_sub_distrib,mul_sub,prefix_range]
  have h (a : ℕ) : u-(a : ℤ)-3*(500+1) = u-1503-a := by ring
  simp_rw [h]
  rw [show d-500-1 = d-501 by ring]
  rw [prefix_range]
  unfold cappedPrefix
  ring_nf

def activeFee (q a : ℕ) : ℤ := oldCountI (activeRowFlag q a)
def targetFee (q a : ℕ) : ℤ := targetCountI (rowFlag q a)

private theorem active_nonneg (q a : ℕ) : 0 ≤ activeFee q a := by
  rw [activeFee,← oldCount_eq,← K1_13_2_2_3.proof K1_13_2_2_2.proof]
  positivity

private theorem target_nonneg (q a : ℕ) : 0 ≤ targetFee q a := by
  rw [targetFee,← targetCount_eq,← K1_13_2_2_4.proof K1_13_2_2_2.proof]
  positivity

theorem cell_le_active (q a : ℕ) : (remainderCell q a : ℤ) ≤ activeFee q a := by
  unfold remainderCell
  dsimp only
  split
  · exact active_nonneg q a
  · have h := active_nonneg q a
    unfold activeFee at h ⊢
    omega

theorem cell_le_target (q a : ℕ) : (remainderCell q a : ℤ) ≤ targetFee q a := by
  have ht := target_nonneg q a
  unfold remainderCell
  dsimp only
  split
  · exact ht
  · have hK : (kernelLowerI (rowFlag q a)) =
        oldCountI (rowFlag q a) - targetFee q a := by
      simp [kernelLowerI, targetFee, rowFlag]
    rw [hK]
    omega

def cappedWindow (d u : ℤ) (n : ℕ) : ℤ :=
  cappedPrefix d (u+1) - cappedPrefix d (u+1-n)

def targetWindow (d u : ℤ) (n : ℕ) : ℤ :=
  cumLead d (u+1) - cumLead d (u+1-n)

def activeRun (q lo n : ℕ) : ℤ :=
  let d : ℤ := (min q (cap q) : ℕ)
  let u := if lo < 3000 then 24 * n * cappedCountI d 1679 500
    else cappedWindow d (4678-(lo : ℤ)) n
  u - cappedWindow d (1678-(lo : ℤ)) n

def targetRun (q lo n : ℕ) : ℤ :=
  let d : ℤ := (min q (cap q) : ℕ)
  let bal := 2999-(q : ℤ)+d
  if bal < 0 then 0 else
    let rem := min d (bal/4)+1
    let u := 4678-(q : ℤ)-(lo : ℤ)
    let v := 1678-(lo : ℤ)
    targetWindow d u n - targetWindow (d-rem) (u-3*rem) n -
      targetWindow d v n + targetWindow (d-rem) v n

theorem activeRun_eq (q lo n : ℕ) (h : lo+n ≤ 3000 ∨ 3000 ≤ lo) :
    24 * (∑ a ∈ range n, activeFee q (lo+a)) = activeRun q lo n := by
  let d : ℤ := (min q (cap q) : ℕ)
  have hrow (a : ℕ) :
      activeFee q (lo+a) = cappedCountI d (min 1679 (4678-(lo : ℤ)-(a : ℤ))) 500 -
        cappedCountI d (1678-(lo : ℤ)-(a : ℤ)) 500 := by
    unfold activeFee oldCountI activeRowFlag rowFlag
    dsimp only
    have hU : (2999 : ℤ) - (((lo+a : ℕ) : ℤ)-1679) = 4678-(lo : ℤ)-(a : ℤ) := by
      push_cast; ring
    have hL : -(((lo+a : ℕ) : ℤ)-1679)-1 = 1678-(lo : ℤ)-(a : ℤ) := by
      push_cast; ring
    rw [hU,hL,min_eq_right (by omega : (1678 : ℤ)-(lo : ℤ)-(a : ℤ) ≤
      min 1679 (4678-(lo : ℤ)-(a : ℤ)))]
  simp_rw [hrow]
  unfold activeRun cappedWindow
  dsimp only
  rw [sum_sub_distrib,mul_sub,capped_prefix_range]
  by_cases hx : lo < 3000
  · rw [if_pos hx]
    have hi (a : ℕ) (ha : a ∈ range n) : min (1679 : ℤ) (4678-(lo : ℤ)-(a : ℤ)) = 1679 := by
      have ha' := mem_range.mp ha
      exact min_eq_left (by omega)
    rw [sum_congr rfl (fun a ha => congrArg (fun v => cappedCountI d v 500) (hi a ha))]
    simp only [sum_const,card_range,nsmul_eq_mul]
    ring_nf
    rfl
  · rw [if_neg hx]
    have hi (a : ℕ) : min (1679 : ℤ) (4678-(lo : ℤ)-(a : ℤ)) =
        4678-(lo : ℤ)-(a : ℤ) := min_eq_right (by omega)
    simp_rw [hi]
    rw [capped_prefix_range]

theorem targetRun_eq (q lo n : ℕ) :
    24 * (∑ a ∈ range n, targetFee q (lo+a)) = targetRun q lo n := by
  let d : ℤ := (min q (cap q) : ℕ)
  let bal : ℤ := 2999-(q : ℤ)+d
  let rem : ℤ := min d (bal/4)+1
  let u : ℤ := 4678-(q : ℤ)-(lo : ℤ)
  let v : ℤ := 1678-(lo : ℤ)
  have hmain (a : ℕ) :
      targetFee q (lo+a) = if bal < 0 then 0 else
        cumulative d (u-(a : ℤ)) - cumulative (d-rem) (u-3*rem-(a : ℤ)) -
          cumulative d (v-(a : ℤ)) + cumulative (d-rem) (v-(a : ℤ)) := by
    have hB : (rowFlag q (lo+a)).order-1-(rowFlag q (lo+a)).lower+(rowFlag q (lo+a)).degree = bal := by
      simp only [rowFlag]
      dsimp [bal,d]
      ring
    have hU : (rowFlag q (lo+a)).order-1 = u-(a : ℤ) := by
      simp only [rowFlag]
      dsimp [u]
      push_cast
      ring
    have hV : (rowFlag q (lo+a)).lower-1 = v-(a : ℤ) := by
      simp only [rowFlag]
      dsimp [v]
      push_cast
      ring
    unfold targetFee targetCountI
    dsimp only
    rw [hB,hU,hV]
    by_cases hb : bal < 0
    · simp only [if_pos hb]
    · simp only [if_neg hb, ← cumulative_eq]
      change cumulative d (u-(a : ℤ)) - cumulative (d-rem) (u-(a : ℤ)-3*rem) -
          cumulative d (v-(a : ℤ)) + cumulative (d-rem) (v-(a : ℤ)) = _
      rw [show u-(a : ℤ)-3*rem = u-3*rem-(a : ℤ) by ring]
  simp_rw [hmain]
  change _ = if bal < 0 then 0 else
    targetWindow d u n - targetWindow (d-rem) (u-3*rem) n -
      targetWindow d v n + targetWindow (d-rem) v n
  by_cases hb : bal < 0
  · simp only [if_pos hb,sum_const_zero,mul_zero]
  · simp only [if_neg hb,sum_add_distrib,sum_sub_distrib,mul_add,mul_sub,prefix_range,targetWindow]

end ExpandedTaper6970

end Merged_Z6970ExpandedRemainderPrefix

-- merged module Z6970ExpandedRemainderTable
section Merged_Z6970ExpandedRemainderTable

set_option Elab.async false
set_option autoImplicit false

namespace ExpandedTaper6970
open scoped BigOperators

def remainderChunk (lo n : ℕ) : ℕ :=
  TaperBudget.sumRange (fun q => remainderRow (lo+q)) n

theorem remainderChunk_add (lo a b : ℕ) :
    remainderChunk lo (a+b) = remainderChunk lo a + remainderChunk (lo+a) b := by
  simp only [remainderChunk, TaperBudget.sumRange_eq, Finset.sum_range_add, Nat.add_assoc]

theorem remainderChunk_plateau : remainderChunk 1679 (3514-1679) = 0 := by
  rw [remainderChunk, TaperBudget.sumRange_eq]
  apply Finset.sum_eq_zero
  intro q hq
  have hq' := Finset.mem_range.mp hq
  have h : 1679 ≤ 1679+q ∧ 1679+q < 3514 := by omega
  simp [remainderRow,h]

end ExpandedTaper6970

end Merged_Z6970ExpandedRemainderTable

-- merged module Z6970ExpandedRemainderRuns
section Merged_Z6970ExpandedRemainderRuns

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

namespace ExpandedTaper6970
open Finset
open scoped BigOperators

abbrev Run := ℕ × ℕ

def span : List Run → ℕ
  | [] => 0
  | (n,_)::tail => n + span tail

def valid : ℕ → List Run → Bool
  | _,[] => true
  | lo,(n,m)::tail =>
      (m != 0 || decide (lo+n ≤ 3000 ∨ 3000 ≤ lo)) && valid (lo+n) tail

def alternateFee (q a : ℕ) : ℕ :=
  let F := rowFlag q a
  (Wide50EulerPrimary.oldCountI F -
    Wide50EulerPrimary.kernelLowerI {F with degree := F.degree - valuePower q a}).toNat

theorem cell_le_alternate (q a : ℕ) : remainderCell q a ≤ alternateFee q a := by
  unfold remainderCell alternateFee
  dsimp only
  split
  · exact Nat.zero_le _
  · omega

def selectRun (q lo n m : ℕ) : ℤ :=
  if m = 0 then activeRun q lo n else
  if m = 2 then targetRun q lo n else
  24 * ((TaperBudget.sumRange (fun j => alternateFee q (lo+j)) n : ℕ) : ℤ)

def replay : ℕ → ℕ → List Run → ℤ
  | _,_,[] => 0
  | q,lo,(n,m)::tail => selectRun q lo n m + replay q (lo+n) tail

theorem selectRun_le (q lo n m : ℕ) (h : m=0 → lo+n ≤ 3000 ∨ 3000 ≤ lo) :
    24 * (∑ a ∈ range n, (remainderCell q (lo+a) : ℤ)) ≤ selectRun q lo n m := by
  unfold selectRun
  split
  · rename_i hm
    rw [← activeRun_eq q lo n (h hm)]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun a _ => cell_le_active q (lo+a)) (by decide)
  · split
    · rw [← targetRun_eq]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun a _ => cell_le_target q (lo+a)) (by decide)
    · rw [TaperBudget.sumRange_eq, Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => by
        exact_mod_cast cell_le_alternate q (lo+a)) (by decide)

theorem replay_le (q lo : ℕ) (runs : List Run) (h : valid lo runs = true) :
    24 * (∑ a ∈ range (span runs), (remainderCell q (lo+a) : ℤ)) ≤ replay q lo runs := by
  induction runs generalizing lo with
  | nil => simp [span,replay]
  | cons entry tail ih =>
      obtain ⟨n,m⟩ := entry
      simp only [valid, Bool.and_eq_true] at h
      have hc : m=0 → lo+n ≤ 3000 ∨ 3000 ≤ lo := by
        intro hm
        subst m
        simpa using h.1
      simp only [span,sum_range_add,mul_add,replay,← Nat.add_assoc lo n]
      exact add_le_add (selectRun_le q lo n m hc) (ih (lo+n) h.2)

theorem certifyRow (q bill : ℕ) (runs : List Run)
    (hlen : span runs = 4679-q) (hv : valid 0 runs = true)
    (hpaid : replay q 0 runs ≤ 24 * (bill : ℤ)) : remainderRow q ≤ bill := by
  unfold remainderRow
  split
  · exact Nat.zero_le _
  · have h := replay_le q 0 runs hv
    rw [hlen] at h
    simp only [TaperBudget.sumRange_eq,← Nat.cast_sum,Nat.zero_add] at h ⊢
    omega

abbrev RunRow := ℕ × List Run

def batchCost : List RunRow → ℕ
  | [] => 0
  | (bill,_)::tail => bill+batchCost tail

def verifyBatch : ℕ → List RunRow → Bool
  | _,[] => true
  | q,(bill,runs)::tail =>
      ((decide (span runs = 4679-q) && valid 0 runs) &&
        decide (replay q 0 runs ≤ 24*(bill : ℤ))) && verifyBatch (q+1) tail

theorem batch_sound (lo : ℕ) (data : List RunRow) (h : verifyBatch lo data = true) :
    remainderChunk lo data.length ≤ batchCost data := by
  induction data generalizing lo with
  | nil => simp [remainderChunk,TaperBudget.sumRange,batchCost]
  | cons qs rest ih =>
      obtain ⟨bill,runs⟩ := qs
      simp only [verifyBatch,Bool.and_eq_true,decide_eq_true_eq] at h
      have he := certifyRow lo bill runs h.1.1.1 h.1.1.2 h.1.2
      have hr := ih (lo+1) h.2
      simp only [List.length_cons,batchCost]
      rw [Nat.add_comm rest.length 1, remainderChunk_add]
      have hs : remainderChunk lo 1 = remainderRow lo := by
        simp only [remainderChunk,TaperBudget.sumRange,Nat.add_zero,Nat.zero_add]
      rw [hs]
      change remainderRow lo + remainderChunk (lo+1) rest.length ≤ bill + batchCost rest
      omega

end ExpandedTaper6970

end Merged_Z6970ExpandedRemainderRuns
