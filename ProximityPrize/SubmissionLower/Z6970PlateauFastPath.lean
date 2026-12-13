import ProximityPrize.SubmissionLower.Z6970ExpandedRankBudget
import ProximityPrize.SubmissionLower.Wide50EulerPrimaryBlock
import ProximityPrize.SubmissionLower.Wide50EulerPrimaryFamily
import ProximityPrize.SubmissionLower.Z6970ExpandedPivotContact
import ProximityPrize.SubmissionLower.Low48PrimaryPivotRect
import ProximityPrize.SubmissionLower.Z6970H2307SlopeShape
import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_Rem

section ZMerged_Z6970ExpandedRankRegion
set_option Elab.async false
set_option autoImplicit false

namespace ExpandedTaper6970

def plateau (i : BlockIndex) : Prop := 1679 ≤ i.1.val ∧ i.1.val < 3514

instance (i : BlockIndex) : Decidable (plateau i) := by
  unfold plateau
  infer_instance

end ExpandedTaper6970

end ZMerged_Z6970ExpandedRankRegion

section ZMerged_Z6970ExpandedRemainderCompute
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace ExpandedTaper6970
open K1_13_2 (Flag residualFlag factorFlag)
open K1_13_2_3 (Powers)
open Wide50EulerPrimary (oldCountI kernelLowerI oldCount_eq kernelLower_eq)
open scoped BigOperators

def valuePower (q a : ℕ) : ℕ :=
  let d := min q (cap q)
  if 3514 ≤ q then min d (3000+d-(q+4*a)) else 0

def rowFlag (q a : ℕ) : Flag :=
  ⟨(min q (cap q) : ℕ), -((a : ℤ)-1679), 1679, 500, 3000-(q : ℤ)-((a : ℤ)-1679)⟩

def activeRowFlag (q a : ℕ) : Flag :=
  {(rowFlag q a) with upper := min 1679 (2999-((a : ℤ)-1679))}

def remainderCell (q a : ℕ) : ℕ :=
  let F := rowFlag q a
  if F.order ≤ 0 then 0 else
    let C := oldCountI (activeRowFlag q a)
    let K := max 0 (max (kernelLowerI F)
      (kernelLowerI {F with degree := F.degree - valuePower q a}))
    (min C (oldCountI F-K)).toNat

private theorem rowFlag_eq (i : BlockIndex) :
    rowFlag i.1.val i.2.val = initialFlag (cap i.1.val) i := rfl

private theorem activeRowFlag_eq (i : BlockIndex) :
    activeRowFlag i.1.val i.2.val = activeFlag (cap i.1.val) i := rfl

private theorem stripValue (F : Flag) (a : ℕ) :
    residualFlag F (Powers.expand ⟨a,0,0⟩) = {F with degree := F.degree-(a : ℤ)} := by
  simp [residualFlag, factorFlag, Powers.expand, Fin.sum_univ_succ, sub_sub]

theorem remainderCell_eq (i : BlockIndex) :
    remainderCell i.1.val i.2.val = bound (cap i.1.val) i (power i) := by
  let F := initialFlag (cap i.1.val) i
  have hpow : power i = Powers.expand ⟨valuePower i.1.val i.2.val,0,0⟩ := rfl
  have hstrip := stripValue F (valuePower i.1.val i.2.val)
  unfold remainderCell bound
  simp only [rowFlag_eq i,activeRowFlag_eq i,oldCount_eq,kernelLower_eq,hpow]
  change _ = (if F.order ≤ 0 then 0 else
    (min (oldCountI (activeFlag (cap i.1.val) i))
      (oldCountI F - max 0 (max (kernelLowerI F)
        (kernelLowerI (residualFlag F (Powers.expand ⟨valuePower i.1.val i.2.val,0,0⟩)))))).toNat)
  rw [hstrip]
  rfl

def remainderRow (q : ℕ) : ℕ :=
  if 1679 ≤ q ∧ q < 3514 then 0 else
    TaperBudget.sumRange (remainderCell q) (4679-q)

theorem remainderRow_eq (q : Fin 4025) :
    remainderRow q.val = ∑ a : Fin 4679,
      if plateau (q,a) then 0 else bound (cap q.val) (q,a) (power (q,a)) := by
  unfold remainderRow
  by_cases hq : 1679 ≤ q.val ∧ q.val < 3514
  · simp [hq,plateau]
  · rw [if_neg hq]
    let m := 4679 - q.val
    have hm : m ≤ 4679 := Nat.sub_le _ _
    have hz (a : ℕ) (ha : m ≤ a) : remainderCell q.val a = 0 := by
      unfold remainderCell rowFlag
      dsimp only
      have h : ((4679 : ℤ)-q.val-a) ≤ 0 := by dsimp [m] at ha; omega
      simp [show (3000 : ℤ) - q.val - ((a : ℤ)-1679) ≤ 0 by omega]
    calc
      TaperBudget.sumRange (remainderCell q.val) m =
          TaperBudget.sumRange (remainderCell q.val) 4679 := by
        simp only [TaperBudget.sumRange_eq]
        symm
        calc
          _ = ∑ a ∈ Finset.range (m+(4679-m)), remainderCell q.val a := by
            rw [show m+(4679-m)=4679 by omega]
          _ = _ := by
            rw [Finset.sum_range_add]
            have he : (∑ a ∈ Finset.range (4679-m), remainderCell q.val (m+a)) = 0 :=
              Finset.sum_eq_zero fun a _ => hz _ (Nat.le_add_right _ _)
            rw [he,add_zero]
      _ = ∑ a : Fin 4679, remainderCell q.val a.val :=
        TaperBudget.sumRange_fin _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        have hn : ¬ plateau (q,a) := hq
        rw [if_neg hn]
        exact remainderCell_eq (q,a)

theorem remainder_total :
    (∑ i : BlockIndex, if plateau i then 0 else bound (cap i.1.val) i (power i)) =
      TaperBudget.sumRange remainderRow 4025 := by
  rw [TaperBudget.sumRange_fin, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  exact (remainderRow_eq q).symm

end ExpandedTaper6970

end ZMerged_Z6970ExpandedRemainderCompute

section ZMerged_Z6970ExpandedRemainderRuns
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

end ZMerged_Z6970ExpandedRemainderRuns

section ZMerged_Z6970RemFast
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 3000000

namespace ExpandedTaper6970.RemFast
open Wide50EulerPrimary (denN dd cumP cumI)

def denNf (u : ℕ) : ℕ :=
  (fun q r => Nat.add (Nat.add (Nat.add (Nat.add 1 (Nat.div (Nat.mul r (Nat.add r 1)) 2))
    (Nat.mul q (Nat.add (Nat.add 22 (Nat.mul 7 r)) (Nat.div (Nat.mul r (Nat.sub r 1)) 2))))
    (Nat.mul (Nat.add 57 (Nat.mul 6 r)) (Nat.div (Nat.mul q (Nat.sub q 1)) 2)))
    (Nat.mul (Nat.mul (Nat.mul 6 q) (Nat.sub q 1)) (Nat.sub q 2))) (Nat.div u 6) (Nat.mod u 6)

theorem denNf_eq (u : ℕ) : denNf u = denN u := rfl

def ddf (a b : ℕ) : ℕ := cond (Nat.ble b a) (denNf (Nat.sub a b)) 0
theorem ddf_eq (a b : ℕ) : ddf a b = dd a b := by
  unfold ddf dd
  cases hb : Nat.ble b a with
  | true => rw [if_pos (Nat.le_of_ble_eq_true hb)]; exact denNf_eq _
  | false =>
    rw [if_neg (fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact Bool.noConfusion hb)]; rfl


def cpN (d u : ℕ) : ℕ :=
  (fun v => Nat.add (Nat.add (Nat.add (denNf v) (ddf v (Nat.add (Nat.mul 2 d) 3)))
    (ddf v (Nat.add (Nat.mul 2 d) 4))) (ddf v (Nat.add (Nat.mul 2 d) 5)))
    (cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d))

def cnN (d u : ℕ) : ℕ :=
  (fun v => Nat.add (Nat.add (Nat.add (ddf v (Nat.add d 1)) (ddf v (Nat.add d 2)))
    (ddf v (Nat.add d 3))) (ddf v (Nat.add (Nat.mul 3 d) 6)))
    (cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d))

theorem vsel_eq (d u : ℕ) :
    (cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d)) = min u (3*d) := by
  have h3 : Nat.mul 3 d = 3*d := rfl
  rw [h3, Nat.min_def]
  by_cases h : u ≤ 3*d
  · rw [if_pos h, Nat.ble_eq_true_of_le h]; rfl
  · have hb : Nat.ble u (3*d) = false := by
      cases hb : Nat.ble u (3*d) with
      | true => exact absurd (Nat.le_of_ble_eq_true hb) h
      | false => rfl
    rw [if_neg h, hb]; rfl

theorem cpN_eq (d u : ℕ) : cpN d u = denN (min u (3*d)) + dd (min u (3*d)) (2*d+3) +
    dd (min u (3*d)) (2*d+4) + dd (min u (3*d)) (2*d+5) := by
  unfold cpN
  rw [vsel_eq]
  simp only [ddf_eq, denNf_eq]
  rfl

theorem cnN_eq (d u : ℕ) : cnN d u = dd (min u (3*d)) (d+1) + dd (min u (3*d)) (d+2) +
    dd (min u (3*d)) (d+3) + dd (min u (3*d)) (3*d+6) := by
  unfold cnN
  rw [vsel_eq]
  simp only [ddf_eq]
  rfl

theorem cumP_eq (d u : ℕ) : cumP d u = (cpN d u : ℤ) - (cnN d u : ℤ) := by
  rw [cpN_eq, cnN_eq]
  unfold cumP
  rfl

def cpZ : ℤ → ℤ → ℕ
  | Int.ofNat d, Int.ofNat u => cpN d u
  | _, _ => 0
def cnZ : ℤ → ℤ → ℕ
  | Int.ofNat d, Int.ofNat u => cnN d u
  | _, _ => 0

theorem cumI_eq (d u : ℤ) : cumI d u = (cpZ d u : ℤ) - (cnZ d u : ℤ) := by
  cases d with
  | ofNat d =>
    cases u with
    | ofNat u => simp [cumI, cpZ, cnZ, cumP_eq]
    | negSucc u => simp [cumI, cpZ, cnZ]
  | negSucc d => simp [cumI, cpZ, cnZ]


open Wide50EulerPrimary (oldCountI kernelLowerI targetCountI cappedCountI)
open K1_13_2 (Flag)

abbrev SP := ℕ × ℕ
def spv (x : SP) : ℤ := (x.1 : ℤ) - (x.2 : ℤ)
def spAdd (x y : SP) : SP := (Nat.add x.1 y.1, Nat.add x.2 y.2)
def spNeg (x : SP) : SP := (x.2, x.1)
def spSub (x y : SP) : SP := spAdd x (spNeg y)
theorem spv_add (x y : SP) : spv (spAdd x y) = spv x + spv y := by
  simp only [spv, spAdd, Nat.add_eq]; push_cast; ring
theorem spv_neg (x : SP) : spv (spNeg x) = - spv x := by
  simp only [spv, spNeg]; ring
theorem spv_sub (x y : SP) : spv (spSub x y) = spv x - spv y := by
  simp only [spSub, spv_add, spv_neg]; ring

def cumPN (d u : ℤ) : SP := (cpZ d u, cnZ d u)
theorem spv_cumPN (d u : ℤ) : spv (cumPN d u) = cumI d u := by
  rw [cumI_eq]; rfl

def cappedPN (d u cap : ℤ) : SP :=
  if cap < 0 then (0,0) else spSub (cumPN d u) (cumPN (d - cap - 1) (u - 3 * (cap + 1)))
theorem spv_cappedPN (d u cap : ℤ) : spv (cappedPN d u cap) = cappedCountI d u cap := by
  unfold cappedPN cappedCountI
  split
  · rfl
  · rw [spv_sub, spv_cumPN, spv_cumPN]

def oldPN (F : Flag) : SP :=
  spSub (cappedPN F.degree F.upper F.cap) (cappedPN F.degree (min F.upper (F.lower - 1)) F.cap)
theorem spv_oldPN (F : Flag) : spv (oldPN F) = oldCountI F := by
  unfold oldPN oldCountI
  rw [spv_sub, spv_cappedPN, spv_cappedPN]

def targetPN (F : Flag) : SP :=
  if F.order - 1 - F.lower + F.degree < 0 then (0,0) else
    spAdd (spSub (spSub (cumPN F.degree (F.order - 1))
      (cumPN (F.degree - (min F.degree ((F.order - 1 - F.lower + F.degree) / 4) + 1))
        (F.order - 1 - 3 * (min F.degree ((F.order - 1 - F.lower + F.degree) / 4) + 1))))
      (cumPN F.degree (F.lower - 1)))
      (cumPN (F.degree - (min F.degree ((F.order - 1 - F.lower + F.degree) / 4) + 1)) (F.lower - 1))
theorem spv_targetPN (F : Flag) : spv (targetPN F) = targetCountI F := by
  unfold targetPN targetCountI
  dsimp only
  split
  · rfl
  · simp only [spv_add, spv_sub, spv_cumPN]

def kernelPN (F : Flag) : SP :=
  if F.degree < 0 || F.upper < 0 || F.cap < 0 then (0,0) else spSub (oldPN F) (targetPN F)
theorem spv_kernelPN (F : Flag) : spv (kernelPN F) = kernelLowerI F := by
  unfold kernelPN kernelLowerI
  split
  · rfl
  · rw [spv_sub, spv_oldPN, spv_targetPN]

def altPN (q a : ℕ) : SP :=
  spSub (oldPN (rowFlag q a)) (kernelPN {rowFlag q a with degree := (rowFlag q a).degree - valuePower q a})

def altF (q a : ℕ) : ℕ := Nat.sub (altPN q a).1 (altPN q a).2

theorem altF_eq (q a : ℕ) : altF q a = alternateFee q a := by
  have h : spv (altPN q a) = oldCountI (rowFlag q a) -
      kernelLowerI {rowFlag q a with degree := (rowFlag q a).degree - valuePower q a} := by
    unfold altPN
    rw [spv_sub, spv_oldPN, spv_kernelPN]
  have e : alternateFee q a = (oldCountI (rowFlag q a) -
      kernelLowerI {rowFlag q a with degree := (rowFlag q a).degree - valuePower q a}).toNat := rfl
  rw [e]
  unfold altF
  unfold spv at h
  simp only [Nat.sub_eq]
  generalize altPN q a = p at *
  generalize (oldCountI (rowFlag q a) -
      kernelLowerI {rowFlag q a with degree := (rowFlag q a).degree - valuePower q a}) = xv at *
  omega

def sumAltF (q lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (sumAltF q lo n) (altF q (Nat.add lo n))

theorem sumAltF_eq (q lo n : ℕ) : sumAltF q lo n = TaperBudget.sumRange (fun j => alternateFee q (lo+j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumAltF, TaperBudget.sumRange, ih, altF_eq, Nat.add_eq]


open TaperMoments (denPrefix basePrefix cumPrefix)
open K1_13_2 (cumulative)
open Wide50EulerPrimary (cumulative_eq)


def f2 (q : ℕ) : ℕ := Nat.mul q (Nat.sub q 1)
def f3 (q : ℕ) : ℕ := Nat.mul (Nat.mul q (Nat.sub q 1)) (Nat.sub q 2)
def f4 (q : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul q (Nat.sub q 1)) (Nat.sub q 2)) (Nat.sub q 3)

theorem cast_f2 (q : ℕ) : (f2 q : ℤ) = (q:ℤ) * ((q:ℤ) - 1) := by
  rcases q with _ | q
  · rfl
  · simp [f2]
theorem cast_f3 (q : ℕ) : (f3 q : ℤ) = (q:ℤ) * ((q:ℤ) - 1) * ((q:ℤ) - 2) := by
  rcases q with _ | _ | q
  · rfl
  · rfl
  · have e1 : q+1+1-1 = q+1 := by omega
    have e2 : q+1+1-2 = q := by omega
    simp only [f3, Nat.mul_eq, Nat.sub_eq, e1, e2]
    push_cast; ring
theorem cast_f4 (q : ℕ) : (f4 q : ℤ) = (q:ℤ) * ((q:ℤ) - 1) * ((q:ℤ) - 2) * ((q:ℤ) - 3) := by
  rcases q with _ | _ | _ | q
  · rfl
  · rfl
  · rfl
  · have e1 : q+1+1+1-1 = q+1+1 := by omega
    have e2 : q+1+1+1-2 = q+1 := by omega
    have e3 : q+1+1+1-3 = q := by omega
    simp only [f4, Nat.mul_eq, Nat.sub_eq, e1, e2, e3]
    push_cast; ring

def denPrefixN (m : ℕ) : ℕ :=
  (fun q r =>
    Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul 984 q) (Nat.mul 3084 (f2 q))) (Nat.mul 1728 (f3 q))) (Nat.mul 216 (f4 q)))
      (Nat.mul 24 r)) (Nat.mul 4 (Nat.mul (f2 r) (Nat.add r 1))))
      (Nat.mul 12 (Nat.mul q (Nat.add (Nat.mul 44 r) (Nat.mul 7 (f2 r))))))
      (Nat.mul 4 (Nat.mul q (f3 r))))
      (Nat.mul 12 (Nat.mul (f2 q) (Nat.add (Nat.mul 57 r) (Nat.mul 3 (f2 r))))))
      (Nat.mul 144 (Nat.mul r (f3 q)))) (Nat.div m 6) (Nat.mod m 6)

theorem denPrefixN_eq (m : ℕ) : denPrefix (m : ℤ) = (denPrefixN m : ℤ) := by
  unfold denPrefix
  rw [if_neg (by omega)]
  have hq : (m : ℤ) / 6 = ((m / 6 : ℕ) : ℤ) := by omega
  have hr : (m : ℤ) % 6 = ((m % 6 : ℕ) : ℤ) := by omega
  have h1 : Nat.div m 6 = m / 6 := rfl
  have h2 : Nat.mod m 6 = m % 6 := rfl
  simp only [hq, hr, denPrefixN, Nat.add_eq, Nat.mul_eq, h1, h2]
  push_cast [cast_f2, cast_f3, cast_f4]
  ring


def dpf (u c : ℕ) : ℕ := cond (Nat.ble c u) (denPrefixN (Nat.sub u c)) 0

theorem dp_dpf (u c : ℕ) : denPrefix ((u:ℤ) - (c:ℤ)) = (dpf u c : ℤ) := by
  unfold dpf
  cases hb : Nat.ble c u with
  | true =>
    have h := Nat.le_of_ble_eq_true hb
    have e : (u:ℤ) - (c:ℤ) = ((u - c : ℕ) : ℤ) := by omega
    rw [e, denPrefixN_eq]; rfl
  | false =>
    have h : ¬ c ≤ u := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact Bool.noConfusion hb
    unfold denPrefix
    rw [if_pos (by omega)]; rfl

def baseP (d u : ℕ) : SP :=
  (Nat.add (Nat.add (Nat.add (dpf u 0) (dpf u (Nat.add (Nat.mul 2 d) 3)))
      (dpf u (Nat.add (Nat.mul 2 d) 4))) (dpf u (Nat.add (Nat.mul 2 d) 5)),
   Nat.add (Nat.add (Nat.add (dpf u (Nat.add d 1)) (dpf u (Nat.add d 2)))
      (dpf u (Nat.add d 3))) (dpf u (Nat.add (Nat.mul 3 d) 6)))

theorem basePrefix_eq (d u : ℕ) : basePrefix d u = spv (baseP d u) := by
  have h0 := dp_dpf u 0
  have h1 := dp_dpf u (d+1)
  have h2 := dp_dpf u (d+2)
  have h3 := dp_dpf u (d+3)
  have h4 := dp_dpf u (2*d+3)
  have h5 := dp_dpf u (2*d+4)
  have h6 := dp_dpf u (2*d+5)
  have h7 := dp_dpf u (3*d+6)
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7
  unfold basePrefix spv baseP
  simp only [Nat.add_eq, Nat.mul_eq]
  push_cast
  rw [sub_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  ring


def spScale (k : ℕ) (x : SP) : SP := (Nat.mul k x.1, Nat.mul k x.2)
theorem spv_scale (k : ℕ) (x : SP) : spv (spScale k x) = (k : ℤ) * spv x := by
  simp only [spv, spScale, Nat.mul_eq]; push_cast; ring

def cumPrefixPN (d n : ℕ) : SP :=
  (fun u => spAdd (baseP d u)
    (spScale (Nat.mul 24 (Nat.sub n u)) (cpN d (Nat.mul 3 d), cnN d (Nat.mul 3 d))))
    (cond (Nat.ble n (Nat.add (Nat.mul 3 d) 1)) n (Nat.add (Nat.mul 3 d) 1))

theorem usel_eq (d n : ℕ) :
    (cond (Nat.ble n (Nat.add (Nat.mul 3 d) 1)) n (Nat.add (Nat.mul 3 d) 1)) = min n (3*d+1) := by
  have h3 : Nat.add (Nat.mul 3 d) 1 = 3*d+1 := rfl
  rw [h3, Nat.min_def]
  by_cases h : n ≤ 3*d+1
  · rw [if_pos h, Nat.ble_eq_true_of_le h]; rfl
  · have hb : Nat.ble n (3*d+1) = false := by
      cases hb : Nat.ble n (3*d+1) with
      | true => exact absurd (Nat.le_of_ble_eq_true hb) h
      | false => rfl
    rw [if_neg h, hb]; rfl

theorem cumulative_3d (d : ℕ) : cumulative (d : ℤ) (3 * (d : ℤ)) = (cpN d (3*d) : ℤ) - (cnN d (3*d) : ℤ) := by
  rw [cumulative_eq, ← cumP_eq]
  unfold cumI
  rw [if_neg (by simp)]
  have e1 : (d : ℤ).toNat = d := by omega
  have e2 : (3 * (d : ℤ)).toNat = 3 * d := by omega
  rw [e1, e2]

theorem cumPrefixPN_eq (d n : ℕ) : cumPrefix d n = spv (cumPrefixPN d n) := by
  unfold cumPrefixPN
  rw [usel_eq]
  unfold cumPrefix
  dsimp only
  rw [basePrefix_eq, cumulative_3d, spv_add, spv_scale]
  unfold spv
  simp only [Nat.mul_eq, Nat.sub_eq]
  push_cast
  ring

def kMinN (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
theorem kMinN_eq (a b : ℕ) : kMinN a b = min a b := by
  unfold kMinN; rw [Nat.min_def]
  by_cases h : a ≤ b
  · rw [if_pos h, Nat.ble_eq_true_of_le h]; rfl
  · have hb : Nat.ble a b = false := by
      cases e : Nat.ble a b with
      | true => exact absurd (Nat.le_of_ble_eq_true e) h
      | false => rfl
    rw [if_neg h, hb]; rfl

def capN (q : ℕ) : ℕ :=
  cond (Nat.blt q 3514) 1679 (Nat.div (Nat.sub 131312 (Nat.mul 26 q)) 25)
theorem capN_eq (q : ℕ) : capN q = cap q := by
  unfold capN cap
  by_cases h : q < 3514
  · rw [if_pos h]; simp [Nat.blt_eq, h]
  · rw [if_neg h]; simp [Nat.blt_eq, h]; rfl

def degN (q : ℕ) : ℕ := kMinN q (capN q)
theorem degN_eq (q : ℕ) : degN q = min q (cap q) := by
  rw [degN, kMinN_eq, capN_eq]

def spDiff (x : SP) : ℕ := Nat.sub x.1 x.2
theorem spDiff_eq (x : SP) : spDiff x = (spv x).toNat := by
  unfold spDiff spv; simp only [Nat.sub_eq]; omega

def cumNatV (d v : ℕ) : SP :=
  (Nat.add (Nat.add (Nat.add (denNf v) (ddf v (Nat.add (Nat.mul 2 d) 3)))
    (ddf v (Nat.add (Nat.mul 2 d) 4))) (ddf v (Nat.add (Nat.mul 2 d) 5)),
   Nat.add (Nat.add (ddf v (Nat.add d 1)) (ddf v (Nat.add d 2)))
    (ddf v (Nat.add d 3)))

def cumNat (d u : ℕ) : SP :=
  cumNatV d (cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d))

theorem cumNat_eq (d u : ℕ) : cumNat d u = cumPN (d : ℤ) (u : ℤ) := by
  unfold cumNat cumNatV cumPN cpZ cnZ cpN cnN
  dsimp only
  have hv : cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d) ≤ 3 * d := by
    rw [vsel_eq]; exact Nat.min_le_right _ _
  have hzero : ddf (cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d)) (Nat.add (Nat.mul 3 d) 6) = 0 := by
    unfold ddf
    have hlt : ¬ Nat.add (Nat.mul 3 d) 6 ≤ cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d) := by
      change ¬ 3 * d + 6 ≤ _; omega
    have hb : Nat.ble (Nat.add (Nat.mul 3 d) 6) (cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d)) = false := by
      cases e : Nat.ble (Nat.add (Nat.mul 3 d) 6) (cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d)) with
      | true => exact absurd (Nat.le_of_ble_eq_true e) hlt
      | false => rfl
    rw [hb]; rfl
  rw [hzero]
  rfl

def cappedNat (d u : ℕ) : SP :=
  cond (Nat.ble 501 d && Nat.ble 1503 u)
    (spSub (cumNat d u) (cumNat (Nat.sub d 501) (Nat.sub u 1503)))
    (cumNat d u)

theorem spv_cappedNat (d u : ℕ) : spv (cappedNat d u) = spv (cappedPN (d : ℤ) (u : ℤ) 500) := by
  unfold cappedNat cappedPN
  rw [if_neg (by decide : ¬ (500 : ℤ) < 0), ← cumNat_eq]
  by_cases h : 501 ≤ d ∧ 1503 ≤ u
  · have hb : (Nat.ble 501 d && Nat.ble 1503 u) = true := by
      rw [Nat.ble_eq_true_of_le h.1, Nat.ble_eq_true_of_le h.2]; rfl
    rw [hb]
    have ed : (d : ℤ) - 500 - 1 = ((Nat.sub d 501 : ℕ) : ℤ) := by simp only [Nat.sub_eq]; omega
    have eu : (u : ℤ) - 3 * (500 + 1) = ((Nat.sub u 1503 : ℕ) : ℤ) := by simp only [Nat.sub_eq]; omega
    rw [ed, eu, ← cumNat_eq]; rfl
  · have hb : (Nat.ble 501 d && Nat.ble 1503 u) = false := by
      cases e1 : Nat.ble 501 d with
      | false => rfl
      | true =>
        cases e2 : Nat.ble 1503 u with
        | false => rfl
        | true => exact absurd ⟨Nat.le_of_ble_eq_true e1, Nat.le_of_ble_eq_true e2⟩ h
    rw [hb]
    have h0 : cumPN ((d : ℤ) - 500 - 1) ((u : ℤ) - 3 * (500 + 1)) = (0, 0) := by
      unfold cumPN
      by_cases hd : 501 ≤ d
      · have hu : ¬ 1503 ≤ u := fun hu => h ⟨hd, hu⟩
        have eu : ∃ k, (u : ℤ) - 3 * (500 + 1) = Int.negSucc k := ⟨1502 - u, by omega⟩
        obtain ⟨k, hk⟩ := eu
        rw [hk]; cases ((d : ℤ) - 500 - 1) <;> rfl
      · have ed : ∃ k, (d : ℤ) - 500 - 1 = Int.negSucc k := ⟨500 - d, by omega⟩
        obtain ⟨k, hk⟩ := ed
        rw [hk]; rfl
    rw [h0]; simp only [Bool.cond_false, spSub, spAdd, spNeg, spv, Nat.add_eq]; ring

def oldNatLo (d a : ℕ) : SP :=
  cond (Nat.ble a 1678) (cappedNat d (Nat.sub 1678 a)) (0, 0)

theorem spv_oldNat (d a : ℕ) (ord : ℤ) :
    spv (spSub (cappedNat d 1679) (oldNatLo d a)) =
      spv (oldPN ⟨(d : ℤ), -((a : ℤ) - 1679), 1679, 500, ord⟩) := by
  unfold oldPN oldNatLo
  dsimp only
  rw [spv_sub, spv_sub, spv_cappedNat]
  congr 1
  have hm : min (1679 : ℤ) (-((a : ℤ) - 1679) - 1) = 1678 - (a : ℤ) := by omega
  rw [hm]
  by_cases ha : a ≤ 1678
  · rw [Nat.ble_eq_true_of_le ha]
    have ea : 1678 - (a : ℤ) = ((Nat.sub 1678 a : ℕ) : ℤ) := by simp only [Nat.sub_eq]; omega
    rw [ea]; exact spv_cappedNat d (Nat.sub 1678 a)
  · have hb : Nat.ble a 1678 = false := by
      cases e : Nat.ble a 1678 with
      | true => exact absurd (Nat.le_of_ble_eq_true e) ha
      | false => rfl
    rw [hb]
    unfold cappedPN
    rw [if_neg (by decide : ¬ (500 : ℤ) < 0)]
    have e1 : ∃ k, 1678 - (a : ℤ) = Int.negSucc k := ⟨a - 1679, by omega⟩
    have e2 : ∃ k, 1678 - (a : ℤ) - 3 * (500 + 1) = Int.negSucc k := ⟨a - 176, by omega⟩
    obtain ⟨k1, hk1⟩ := e1; obtain ⟨k2, hk2⟩ := e2
    unfold cumPN; rw [hk2, hk1]
    generalize ((d : ℤ) - 500 - 1) = d1
    cases d1 <;> rfl

def cumNatOpt (d : ℕ) (ok : Bool) (u : ℕ) : SP :=
  cond ok (cumNat d u) (0, 0)

def targetNatR2 (d' a rem qa hasD dr r3 : ℕ) : SP :=
  spAdd (spSub (spSub
    (cond (Nat.ble qa 4678) (cumNat d' (Nat.sub 4678 qa)) (0, 0))
    (cond (Nat.beq hasD 1 && Nat.ble (Nat.add qa r3) 4678) (cumNat dr (Nat.sub 4678 (Nat.add qa r3))) (0, 0)))
    (cond (Nat.ble a 1678) (cumNat d' (Nat.sub 1678 a)) (0, 0)))
    (cond (Nat.beq hasD 1 && Nat.ble a 1678) (cumNat dr (Nat.sub 1678 a)) (0, 0))

def targetNatR (q d' a rem : ℕ) : SP :=
  targetNatR2 d' a rem (Nat.add q a) (cond (Nat.ble rem d') 1 0) (Nat.sub d' rem) (Nat.mul 3 rem)

def targetNat (q d' a : ℕ) : SP :=
  cond (Nat.blt (Nat.add 2999 d') q) (0, 0)
    (targetNatR q d' a (Nat.add (kMinN d' (Nat.div (Nat.sub (Nat.add 2999 d') q) 4)) 1))

private theorem cumPN_of_sub_le (d x y : ℕ) :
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
    obtain ⟨k, hk⟩ := e
    unfold cumPN; rw [hk]; rfl

private theorem cumPN_of_sub2_le (d r x y : ℕ) :
    cumPN ((d : ℤ) - (r : ℤ)) ((x : ℤ) - (y : ℤ)) =
      cond (Nat.ble r d && Nat.ble y x) (cumNat (Nat.sub d r) (Nat.sub x y)) (0, 0) := by
  by_cases hd : r ≤ d
  · rw [Nat.ble_eq_true_of_le hd, Bool.true_and]
    have ed : (d : ℤ) - (r : ℤ) = ((Nat.sub d r : ℕ) : ℤ) := by simp only [Nat.sub_eq]; omega
    rw [ed]; exact cumPN_of_sub_le (Nat.sub d r) x y
  · have hb : Nat.ble r d = false := by
      cases e : Nat.ble r d with
      | true => exact absurd (Nat.le_of_ble_eq_true e) hd
      | false => rfl
    rw [hb, Bool.false_and]
    have ed : ∃ k, (d : ℤ) - (r : ℤ) = Int.negSucc k := ⟨r - d - 1, by omega⟩
    obtain ⟨k, hk⟩ := ed
    unfold cumPN; rw [hk]; rfl

theorem targetNat_eq (q d' a : ℕ) :
    targetNat q d' a =
      targetPN ⟨(d' : ℤ), -((a : ℤ) - 1679), 1679, 500, 3000 - (q : ℤ) - ((a : ℤ) - 1679)⟩ := by
  unfold targetNat targetPN
  dsimp only
  have hcond : (3000 - (q : ℤ) - ((a : ℤ) - 1679) - 1 - -((a : ℤ) - 1679) + (d' : ℤ)) =
      2999 - (q : ℤ) + (d' : ℤ) := by ring
  rw [hcond]
  by_cases hlt : 2999 + d' < q
  · have hblt : Nat.blt (Nat.add 2999 d') q = true := Nat.blt_eq.mpr hlt
    rw [hblt, if_pos (by omega)]; rfl
  · have hblt : Nat.blt (Nat.add 2999 d') q = false :=
      Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
    rw [hblt, Bool.cond_false, if_neg (by omega)]
    set rem : ℕ := Nat.add (kMinN d' (Nat.div (Nat.sub (Nat.add 2999 d') q) 4)) 1
    have hrem : min (d' : ℤ) ((2999 - (q : ℤ) + (d' : ℤ)) / 4) + 1 = (rem : ℤ) := by
      dsimp only [rem]
      rw [kMinN_eq]
      have hdiv : (2999 - (q : ℤ) + (d' : ℤ)) / 4 = (((2999 + d' - q) / 4 : ℕ) : ℤ) := by omega
      change min (d' : ℤ) ((2999 - (q : ℤ) + (d' : ℤ)) / 4) + 1 = ((min d' ((2999 + d' - q) / 4) + 1 : ℕ) : ℤ)
      rw [hdiv]; omega
    rw [hrem]
    unfold targetNatR targetNatR2
    have hhas : Nat.beq (cond (Nat.ble rem d') 1 0) 1 = Nat.ble rem d' := by
      cases Nat.ble rem d' <;> rfl
    rw [hhas]
    have e2 : 3000 - (q : ℤ) - ((a : ℤ) - 1679) - 1 - 3 * (rem : ℤ) =
        ((4678 : ℕ) : ℤ) - ((Nat.add (Nat.add q a) (Nat.mul 3 rem) : ℕ) : ℤ) := by
      simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
    have e1 : 3000 - (q : ℤ) - ((a : ℤ) - 1679) - 1 = ((4678 : ℕ) : ℤ) - ((Nat.add q a : ℕ) : ℤ) := by
      simp only [Nat.add_eq]; push_cast; ring
    have e3 : -((a : ℤ) - 1679) - 1 = ((1678 : ℕ) : ℤ) - (a : ℤ) := by push_cast; ring
    rw [e2, e1, e3, cumPN_of_sub_le, cumPN_of_sub2_le, cumPN_of_sub_le, cumPN_of_sub2_le]

def altFNatD (q d : ℕ) (oldHi : SP) (a d' : ℕ) : ℕ :=
  spDiff (spSub (spSub oldHi (oldNatLo d a))
    (spSub (spSub (cappedNat d' 1679) (oldNatLo d' a)) (targetNat q d' a)))

def altFNatV (q d : ℕ) (oldHi : SP) (a vp : ℕ) : ℕ :=
  cond (Nat.beq vp 0) (spDiff (targetNat q d a)) (altFNatD q d oldHi a (Nat.sub d vp))

def altFNat (q d : ℕ) (oldHi : SP) (a : ℕ) : ℕ :=
  altFNatV q d oldHi a
    (cond (Nat.ble 3514 q) (kMinN d (Nat.sub (Nat.add 3000 d) (Nat.add q (Nat.mul 4 a)))) 0)

theorem altFNat_eq (q a : ℕ) : altFNat q (degN q) (cappedNat (degN q) 1679) a = alternateFee q a := by
  rw [← altF_eq]
  have hvp : cond (Nat.ble 3514 q)
      (kMinN (degN q) (Nat.sub (Nat.add 3000 (degN q)) (Nat.add q (Nat.mul 4 a)))) 0 =
      valuePower q a := by
    unfold valuePower
    rw [degN_eq]
    by_cases hq : 3514 ≤ q
    · rw [if_pos hq, Nat.ble_eq_true_of_le hq, kMinN_eq]; rfl
    · have hb : Nat.ble 3514 q = false := by
        cases e : Nat.ble 3514 q with
        | true => exact absurd (Nat.le_of_ble_eq_true e) hq
        | false => rfl
      rw [if_neg hq, hb]; rfl
  unfold altFNat altFNatV
  rw [hvp]
  have hvp_le : valuePower q a ≤ degN q := by
    unfold valuePower; rw [degN_eq]; split_ifs
    · exact Nat.min_le_left _ _
    · exact Nat.zero_le _
  set d := degN q
  set vp := valuePower q a
  set d' := Nat.sub d vp
  have hd_eq : (d : ℤ) = ((min q (cap q) : ℕ) : ℤ) := by dsimp only [d]; rw [degN_eq]
  have hd'_eq : (d : ℤ) - (vp : ℤ) = (d' : ℤ) := by
    dsimp only [d']; simp only [Nat.sub_eq]; omega
  have hF : rowFlag q a = ⟨(d : ℤ), -((a : ℤ) - 1679), 1679, 500, 3000 - (q : ℤ) - ((a : ℤ) - 1679)⟩ := by
    unfold rowFlag; rw [hd_eq]
  have hF' : {rowFlag q a with degree := (rowFlag q a).degree - (vp : ℤ)} =
      ⟨(d' : ℤ), -((a : ℤ) - 1679), 1679, 500, 3000 - (q : ℤ) - ((a : ℤ) - 1679)⟩ := by
    rw [hF]; dsimp only; rw [hd'_eq]
  have hkern : kernelPN {rowFlag q a with degree := (rowFlag q a).degree - valuePower q a} =
      spSub (oldPN ⟨(d' : ℤ), -((a : ℤ) - 1679), 1679, 500, 3000 - (q : ℤ) - ((a : ℤ) - 1679)⟩)
            (targetPN ⟨(d' : ℤ), -((a : ℤ) - 1679), 1679, 500, 3000 - (q : ℤ) - ((a : ℤ) - 1679)⟩) := by
    change kernelPN {rowFlag q a with degree := (rowFlag q a).degree - (vp : ℤ)} = _
    rw [hF']; unfold kernelPN; dsimp only
    rw [if_neg (by simp)]
  have halt : spv (altPN q a) =
      spv (spSub (spSub (cappedNat d 1679) (oldNatLo d a))
        (spSub (spSub (cappedNat d' 1679) (oldNatLo d' a)) (targetNat q d' a))) := by
    unfold altPN
    rw [hkern]
    simp only [hF, spv_sub, ← spv_oldNat, targetNat_eq]
  have haltF : altF q a = (spv (altPN q a)).toNat := by
    unfold altF spv; simp only [Nat.sub_eq]; omega
  rw [haltF, halt]
  cases hzb : Nat.beq vp 0 with
  | true =>
    have hvz : vp = 0 := Nat.eq_of_beq_eq_true hzb
    have hd'z : d' = d := by dsimp only [d']; rw [hvz]; rfl
    simp only [Bool.cond_true]
    rw [hd'z, spDiff_eq]
    congr 1
    simp only [spv_sub]; ring
  | false =>
    simp only [Bool.cond_false]
    unfold altFNatD
    rw [spDiff_eq]

def sumAltNat (q d : ℕ) (oldHi : SP) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (sumAltNat q d oldHi lo n) (altFNat q d oldHi (Nat.add lo n))

theorem sumAltNat_eq (q lo n : ℕ) :
    sumAltNat q (degN q) (cappedNat (degN q) 1679) lo n =
      TaperBudget.sumRange (fun j => alternateFee q (lo+j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumAltNat, TaperBudget.sumRange, ih, altFNat_eq, Nat.add_eq]

def cumLeadNatZ (d a b : ℕ) : SP :=
  cond (Nat.ble b a) (cumPrefixPN d (Nat.sub a b)) (0, 0)

private theorem cumPrefix_zero (d : ℕ) : cumPrefix d 0 = 0 := by
  unfold cumPrefix basePrefix denPrefix
  have hm : min 0 (3 * d + 1) = 0 := Nat.zero_min _
  rw [hm]
  simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, add_zero, sub_self, lt_self_iff_false, ↓reduceIte,
    Int.zero_ediv, Int.zero_emod]
  split_ifs <;> omega

theorem cumLeadNatZ_eq (d a b : ℕ) :
    cumLead (d : ℤ) ((a : ℤ) - (b : ℤ)) = spv (cumLeadNatZ d a b) := by
  unfold cumLeadNatZ
  by_cases h : b ≤ a
  · rw [Nat.ble_eq_true_of_le h]
    unfold cumLead
    rw [if_neg (by omega)]
    have ed : (d : ℤ).toNat = d := by omega
    have eu : ((a : ℤ) - (b : ℤ)).toNat = Nat.sub a b := by simp only [Nat.sub_eq]; omega
    rw [ed, eu]; exact cumPrefixPN_eq d (Nat.sub a b)
  · have hb : Nat.ble b a = false := by
      cases e : Nat.ble b a with
      | true => exact absurd (Nat.le_of_ble_eq_true e) h
      | false => rfl
    rw [hb]
    unfold cumLead
    rw [if_neg (by omega)]
    have ed : (d : ℤ).toNat = d := by omega
    have eu : ((a : ℤ) - (b : ℤ)).toNat = 0 := by omega
    rw [ed, eu, cumPrefix_zero]; rfl

def cappedPrefixNatZ (d a b : ℕ) : SP :=
  cond (Nat.ble 501 d)
    (spSub (cumLeadNatZ d a b) (cumLeadNatZ (Nat.sub d 501) a (Nat.add b 1503)))
    (cumLeadNatZ d a b)

theorem cappedPrefixNatZ_eq (d a b : ℕ) :
    cappedPrefix (d : ℤ) ((a : ℤ) - (b : ℤ)) = spv (cappedPrefixNatZ d a b) := by
  unfold cappedPrefix cappedPrefixNatZ
  rw [cumLeadNatZ_eq d a b]
  by_cases hd : 501 ≤ d
  · rw [Nat.ble_eq_true_of_le hd, Bool.cond_true]
    have ed : (d : ℤ) - 501 = ((Nat.sub d 501 : ℕ) : ℤ) := by simp only [Nat.sub_eq]; omega
    have eu : (a : ℤ) - (b : ℤ) - 1503 = (a : ℤ) - ((Nat.add b 1503 : ℕ) : ℤ) := by
      simp only [Nat.add_eq]; push_cast; ring
    rw [ed, eu, cumLeadNatZ_eq, spv_sub]
  · have hb : Nat.ble 501 d = false := by
      cases e : Nat.ble 501 d with
      | true => exact absurd (Nat.le_of_ble_eq_true e) hd
      | false => rfl
    rw [hb]
    have h0 : cumLead ((d : ℤ) - 501) ((a : ℤ) - (b : ℤ) - 1503) = 0 := by
      unfold cumLead; rw [if_pos (by omega)]
    rw [h0, sub_zero]; rfl

def cappedWindowNatZ (d a b n : ℕ) : SP :=
  spSub (cappedPrefixNatZ d (Nat.add a 1) b) (cappedPrefixNatZ d (Nat.add a 1) (Nat.add b n))

theorem cappedWindowNatZ_eq (d a b n : ℕ) :
    cappedWindow (d : ℤ) ((a : ℤ) - (b : ℤ)) n = spv (cappedWindowNatZ d a b n) := by
  unfold cappedWindow cappedWindowNatZ
  have e2 : (a : ℤ) - (b : ℤ) + 1 - (n : ℤ) = ((Nat.add a 1 : ℕ) : ℤ) - ((Nat.add b n : ℕ) : ℤ) := by
    simp only [Nat.add_eq]; push_cast; ring
  have e1 : (a : ℤ) - (b : ℤ) + 1 = ((Nat.add a 1 : ℕ) : ℤ) - (b : ℤ) := by
    simp only [Nat.add_eq]; push_cast; ring
  rw [e2, e1, cappedPrefixNatZ_eq, cappedPrefixNatZ_eq, spv_sub]

def targetWindowNatZ (d a b n : ℕ) : SP :=
  spSub (cumLeadNatZ d (Nat.add a 1) b) (cumLeadNatZ d (Nat.add a 1) (Nat.add b n))

theorem targetWindowNatZ_eq (d a b n : ℕ) :
    targetWindow (d : ℤ) ((a : ℤ) - (b : ℤ)) n = spv (targetWindowNatZ d a b n) := by
  unfold targetWindow targetWindowNatZ
  have e2 : (a : ℤ) - (b : ℤ) + 1 - (n : ℤ) = ((Nat.add a 1 : ℕ) : ℤ) - ((Nat.add b n : ℕ) : ℤ) := by
    simp only [Nat.add_eq]; push_cast; ring
  have e1 : (a : ℤ) - (b : ℤ) + 1 = ((Nat.add a 1 : ℕ) : ℤ) - (b : ℤ) := by
    simp only [Nat.add_eq]; push_cast; ring
  rw [e2, e1, cumLeadNatZ_eq, cumLeadNatZ_eq, spv_sub]

def activeRunNat (d : ℕ) (oldHi : SP) (lo n : ℕ) : SP :=
  spSub
    (cond (Nat.blt lo 3000) (spScale (Nat.mul 24 n) oldHi) (cappedWindowNatZ d 4678 lo n))
    (cappedWindowNatZ d 1678 lo n)

theorem activeRunNat_eq (q lo n : ℕ) :
    activeRun q lo n = spv (activeRunNat (degN q) (cappedNat (degN q) 1679) lo n) := by
  unfold activeRun activeRunNat
  dsimp only
  rw [spv_sub, ← degN_eq, ← cappedWindowNatZ_eq (degN q) 1678 lo n]
  congr 1
  by_cases h : lo < 3000
  · have hb : Nat.blt lo 3000 = true := Nat.blt_eq.mpr h
    rw [if_pos h, hb, Bool.cond_true, spv_scale, spv_cappedNat, spv_cappedPN]
    simp only [Nat.mul_eq]; push_cast; ring
  · have hb : Nat.blt lo 3000 = false := Bool.eq_false_iff.mpr (fun hl => h (Nat.blt_eq.mp hl))
    rw [if_neg h, hb, Bool.cond_false]
    exact cappedWindowNatZ_eq (degN q) 4678 lo n

def targetRunNatR (q d lo n rem : ℕ) : SP :=
  let ql := Nat.add q lo
  cond (Nat.ble rem d)
    (spAdd (spSub (spSub (targetWindowNatZ d 4678 ql n)
        (targetWindowNatZ (Nat.sub d rem) 4678 (Nat.add ql (Nat.mul 3 rem)) n))
      (targetWindowNatZ d 1678 lo n))
      (targetWindowNatZ (Nat.sub d rem) 1678 lo n))
    (spSub (targetWindowNatZ d 4678 ql n) (targetWindowNatZ d 1678 lo n))

def targetRunNat (q d lo n : ℕ) : SP :=
  cond (Nat.blt (Nat.add 2999 d) q) (0, 0)
    (targetRunNatR q d lo n (Nat.add (kMinN d (Nat.div (Nat.sub (Nat.add 2999 d) q) 4)) 1))

theorem targetRunNat_eq (q lo n : ℕ) :
    targetRun q lo n = spv (targetRunNat q (degN q) lo n) := by
  unfold targetRun targetRunNat
  dsimp only
  rw [← degN_eq]
  set d := degN q
  by_cases hlt : 2999 + d < q
  · have hblt : Nat.blt (Nat.add 2999 d) q = true := Nat.blt_eq.mpr hlt
    rw [if_pos (by omega), hblt]; rfl
  · have hblt : Nat.blt (Nat.add 2999 d) q = false :=
      Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
    rw [if_neg (by omega), hblt, Bool.cond_false]
    set rem : ℕ := Nat.add (kMinN d (Nat.div (Nat.sub (Nat.add 2999 d) q) 4)) 1
    have hrem : min (d : ℤ) ((2999 - (q : ℤ) + (d : ℤ)) / 4) + 1 = (rem : ℤ) := by
      dsimp only [rem]
      rw [kMinN_eq]
      have hdiv : (2999 - (q : ℤ) + (d : ℤ)) / 4 = (((2999 + d - q) / 4 : ℕ) : ℤ) := by omega
      change min (d : ℤ) ((2999 - (q : ℤ) + (d : ℤ)) / 4) + 1 = ((min d ((2999 + d - q) / 4) + 1 : ℕ) : ℤ)
      rw [hdiv]; omega
    rw [hrem]
    unfold targetRunNatR
    dsimp only
    have e2 : 4678 - (q : ℤ) - (lo : ℤ) - 3 * (rem : ℤ) =
        ((4678 : ℕ) : ℤ) - ((Nat.add (Nat.add q lo) (Nat.mul 3 rem) : ℕ) : ℤ) := by
      simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
    have e1 : 4678 - (q : ℤ) - (lo : ℤ) = ((4678 : ℕ) : ℤ) - ((Nat.add q lo : ℕ) : ℤ) := by
      simp only [Nat.add_eq]; push_cast; ring
    have e3 : (1678 : ℤ) - (lo : ℤ) = ((1678 : ℕ) : ℤ) - (lo : ℤ) := rfl
    by_cases hrd : rem ≤ d
    · rw [Nat.ble_eq_true_of_le hrd, Bool.cond_true]
      have ed : (d : ℤ) - (rem : ℤ) = ((Nat.sub d rem : ℕ) : ℤ) := by simp only [Nat.sub_eq]; omega
      rw [e2, e1, e3, ed, spv_add, spv_sub, spv_sub,
        targetWindowNatZ_eq d 4678 (Nat.add q lo) n,
        targetWindowNatZ_eq (Nat.sub d rem) 4678 (Nat.add (Nat.add q lo) (Nat.mul 3 rem)) n,
        targetWindowNatZ_eq d 1678 lo n,
        targetWindowNatZ_eq (Nat.sub d rem) 1678 lo n]
    · have hb : Nat.ble rem d = false := by
        cases e : Nat.ble rem d with
        | true => exact absurd (Nat.le_of_ble_eq_true e) hrd
        | false => rfl
      rw [hb, Bool.cond_false]
      have hz1 : targetWindow ((d : ℤ) - (rem : ℤ)) (4678 - (q : ℤ) - (lo : ℤ) - 3 * (rem : ℤ)) n = 0 := by
        unfold targetWindow cumLead; rw [if_pos (by omega), if_pos (by omega)]; ring
      have hz2 : targetWindow ((d : ℤ) - (rem : ℤ)) (1678 - (lo : ℤ)) n = 0 := by
        unfold targetWindow cumLead; rw [if_pos (by omega), if_pos (by omega)]; ring
      rw [hz1, hz2, e1, e3, spv_sub,
        targetWindowNatZ_eq d 4678 (Nat.add q lo) n,
        targetWindowNatZ_eq d 1678 lo n]; ring

def selectRunNat (q d : ℕ) (oldHi : SP) (lo n m : ℕ) : SP :=
  cond (Nat.beq m 0) (activeRunNat d oldHi lo n)
    (cond (Nat.beq m 2) (targetRunNat q d lo n)
      (Nat.mul 24 (sumAltNat q d oldHi lo n), 0))

theorem selectRunNat_eq (q lo n m : ℕ) :
    selectRun q lo n m = spv (selectRunNat q (degN q) (cappedNat (degN q) 1679) lo n m) := by
  unfold selectRun selectRunNat
  by_cases h0 : m = 0
  · subst h0; simp [activeRunNat_eq]
  · have hb0 : Nat.beq m 0 = false := by
      cases e : Nat.beq m 0 with
      | true => exact absurd (Nat.eq_of_beq_eq_true e) h0
      | false => rfl
    rw [if_neg h0, hb0, Bool.cond_false]
    by_cases h2 : m = 2
    · subst h2; simp [targetRunNat_eq]
    · have hb2 : Nat.beq m 2 = false := by
        cases e : Nat.beq m 2 with
        | true => exact absurd (Nat.eq_of_beq_eq_true e) h2
        | false => rfl
      rw [if_neg h2, hb2, Bool.cond_false, ← sumAltNat_eq]
      simp only [spv, Nat.mul_eq]; push_cast; ring

def replayNat (q d : ℕ) (oldHi : SP) : ℕ → List Run → SP
  | _, [] => (0, 0)
  | lo, (n, m) :: tail => spAdd (selectRunNat q d oldHi lo n m) (replayNat q d oldHi (Nat.add lo n) tail)

theorem replayNat_eq (q lo : ℕ) (runs : List Run) :
    replay q lo runs = spv (replayNat q (degN q) (cappedNat (degN q) 1679) lo runs) := by
  induction runs generalizing lo with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨n, m⟩ := e
    simp only [replay, replayNat, spv_add, selectRunNat_eq, ih, Nat.add_eq]

def spanF : List Run → ℕ
  | [] => 0
  | (n, _) :: tail => Nat.add n (spanF tail)

theorem spanF_eq (runs : List Run) : spanF runs = span runs := by
  induction runs with
  | nil => rfl
  | cons e tail ih => obtain ⟨n, m⟩ := e; simp only [spanF, span, ih, Nat.add_eq]

def validF : ℕ → List Run → Bool
  | _, [] => true
  | lo, (n, m) :: tail =>
    (cond (Nat.beq m 0) (Nat.ble (Nat.add lo n) 3000 || Nat.ble 3000 lo) true) &&
      validF (Nat.add lo n) tail

theorem validF_eq (lo : ℕ) (runs : List Run) : validF lo runs = valid lo runs := by
  induction runs generalizing lo with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨n, m⟩ := e
    simp only [validF, valid, Nat.add_eq, ih]
    congr 1
    by_cases hm : m = 0
    · subst hm
      have hb : Nat.beq 0 0 = true := rfl
      have hne : (0 != 0) = false := rfl
      rw [hb, hne, Bool.cond_true, Bool.false_or]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Nat.ble_eq, decide_eq_true_eq]
    · have hb : Nat.beq m 0 = false := by
        cases e : Nat.beq m 0 with
        | true => exact absurd (Nat.eq_of_beq_eq_true e) hm
        | false => rfl
      have hne : (m != 0) = true := by simp [bne_iff_ne, hm]
      rw [hb, hne]; rfl

def checkSP (p : SP) (rhs : ℕ) : Bool := Nat.ble p.1 (Nat.add p.2 rhs)

def verifyRowD (q d bill : ℕ) (runs : List Run) : Bool :=
  checkSP (replayNat q d (cappedNat d 1679) 0 runs) (Nat.mul 24 bill)

def verifyBatchF : ℕ → List RunRow → Bool
  | _, [] => true
  | q, (bill, runs) :: tail =>
      ((Nat.beq (spanF runs) (Nat.sub 4679 q) && validF 0 runs) &&
        verifyRowD q (degN q) bill runs) &&
        verifyBatchF (Nat.add q 1) tail

theorem verifyBatchF_sound (lo : ℕ) (data : List RunRow) (h : verifyBatchF lo data = true) :
    verifyBatch lo data = true := by
  induction data generalizing lo with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨bill, runs⟩ := e
    simp only [verifyBatchF, verifyRowD, checkSP, Bool.and_eq_true, Nat.add_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have h1' : span runs = 4679 - lo := by
      rw [← spanF_eq]; exact Nat.eq_of_beq_eq_true h1
    have h2' : valid 0 runs = true := by rw [← validF_eq]; exact h2
    have h5 := Nat.le_of_ble_eq_true h3
    simp only [verifyBatch, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨h1', h2'⟩, ?_⟩, ih _ h4⟩
    rw [replayNat_eq]
    unfold spv
    simp only [Nat.mul_eq, Nat.add_eq] at h5
    omega

end ExpandedTaper6970.RemFast

end ZMerged_Z6970RemFast

section ZMerged_Bundle6970_8660a2a21a6b124e
section Pack_Z6970ExpandedRemainderData3587

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3587 : List RunRow := [
  (7365130758,[(14,0), (219,3), (859,2)]),
  (7335754169,[(13,0), (219,3), (859,2)]),
  (7307913269,[(12,0), (220,3), (858,2)])
]

theorem rem3587_3590 : remainderChunk 3587 3 ≤ 22008798196 :=
  batch_sound 3587 data3587 (RemFast.verifyBatchF_sound 3587 data3587 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3587

section Pack_Z6970ExpandedRemainderData3590

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3590 : List RunRow := [
  (7280116097,[(1,3), (10,0), (220,3), (858,2)]),
  (7252375663,[(1,3), (10,0), (220,3), (857,2)]),
  (7224678547,[(1,3), (9,0), (220,3), (857,2)])
]

theorem rem3590_3593 : remainderChunk 3590 3 ≤ 21757170307 :=
  batch_sound 3590 data3590 (RemFast.verifyBatchF_sound 3590 data3590 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3590

section Pack_Z6970ExpandedRemainderData3593

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3593 : List RunRow := [
  (7197038286,[(1,3), (8,0), (221,3), (856,2)]),
  (7169441183,[(1,3), (7,0), (221,3), (856,2)]),
  (7141900967,[(1,3), (6,0), (222,3), (855,2)])
]

theorem rem3593_3596 : remainderChunk 3593 3 ≤ 21508380436 :=
  batch_sound 3593 data3593 (RemFast.verifyBatchF_sound 3593 data3593 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3593

section Pack_Z6970ExpandedRemainderData3596

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3596 : List RunRow := [
  (7114403584,[(2,3), (3,0), (223,3), (855,2)]),
  (7086962996,[(228,3), (854,2)]),
  (7059565151,[(227,3), (854,2)])
]

theorem rem3596_3599 : remainderChunk 3596 3 ≤ 21260931731 :=
  batch_sound 3596 data3596 (RemFast.verifyBatchF_sound 3596 data3596 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3596

section Pack_Z6970ExpandedRemainderData3599

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3599 : List RunRow := [
  (7032224628,[(227,3), (853,2)]),
  (7004926735,[(226,3), (853,2)]),
  (6977686210,[(226,3), (852,2)])
]

theorem rem3599_3602 : remainderChunk 3599 3 ≤ 21014837573 :=
  batch_sound 3599 data3599 (RemFast.verifyBatchF_sound 3599 data3599 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3599

section Pack_Z6970ExpandedRemainderData3602

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3602 : List RunRow := [
  (6950488013,[(225,3), (852,2)]),
  (6923347231,[(225,3), (851,2)]),
  (6896248482,[(224,3), (851,2)])
]

theorem rem3602_3605 : remainderChunk 3602 3 ≤ 20770083726 :=
  batch_sound 3602 data3602 (RemFast.verifyBatchF_sound 3602 data3602 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3602

section Pack_Z6970ExpandedRemainderData3605

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3605 : List RunRow := [
  (6869207201,[(224,3), (850,2)]),
  (6842207653,[(223,3), (850,2)]),
  (6815265631,[(223,3), (849,2)])
]

theorem rem3605_3608 : remainderChunk 3605 3 ≤ 20526680485 :=
  batch_sound 3605 data3605 (RemFast.verifyBatchF_sound 3605 data3605 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3605

section Pack_Z6970ExpandedRemainderData3608

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3608 : List RunRow := [
  (6788365048,[(222,3), (849,2)]),
  (6761522052,[(222,3), (848,2)]),
  (6734720196,[(221,3), (848,2)])
]

theorem rem3608_3611 : remainderChunk 3608 3 ≤ 20284607296 :=
  batch_sound 3608 data3608 (RemFast.verifyBatchF_sound 3608 data3608 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3608

section Pack_Z6970ExpandedRemainderData3611

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3611 : List RunRow := [
  (6707975996,[(221,3), (847,2)]),
  (6681272642,[(220,3), (847,2)]),
  (6652715585,[(220,3), (846,2)])
]

theorem rem3611_3614 : remainderChunk 3611 3 ≤ 20041964223 :=
  batch_sound 3611 data3611 (RemFast.verifyBatchF_sound 3611 data3611 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3611

section Pack_Z6970ExpandedRemainderData3614

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3614 : List RunRow := [
  (6626098696,[(219,3), (846,2)]),
  (6599530741,[(219,3), (845,2)]),
  (6573011973,[(218,3), (845,2)])
]

theorem rem3614_3617 : remainderChunk 3614 3 ≤ 19798641410 :=
  batch_sound 3614 data3614 (RemFast.verifyBatchF_sound 3614 data3614 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3614

section Pack_Z6970ExpandedRemainderData3617

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3617 : List RunRow := [
  (6546542033,[(218,3), (844,2)]),
  (6520121176,[(217,3), (844,2)]),
  (6493749044,[(217,3), (843,2)])
]

theorem rem3617_3620 : remainderChunk 3617 3 ≤ 19560412253 :=
  batch_sound 3617 data3617 (RemFast.verifyBatchF_sound 3617 data3617 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3617

section Pack_Z6970ExpandedRemainderData3620

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3620 : List RunRow := [
  (6467425894,[(216,3), (843,2)]),
  (6441151371,[(216,3), (842,2)]),
  (6414925731,[(215,3), (842,2)])
]

theorem rem3620_3623 : remainderChunk 3620 3 ≤ 19323502996 :=
  batch_sound 3620 data3620 (RemFast.verifyBatchF_sound 3620 data3620 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3620

section Pack_Z6970ExpandedRemainderData3623

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3623 : List RunRow := [
  (6388748619,[(215,3), (841,2)]),
  (6362620295,[(214,3), (841,2)]),
  (6336540406,[(214,3), (840,2)])
]

theorem rem3623_3626 : remainderChunk 3623 3 ≤ 19087909320 :=
  batch_sound 3623 data3623 (RemFast.verifyBatchF_sound 3623 data3623 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3623

section Pack_Z6970ExpandedRemainderData3626

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3626 : List RunRow := [
  (6310509211,[(213,3), (840,2)]),
  (6284526357,[(213,3), (839,2)]),
  (6258592109,[(212,3), (839,2)])
]

theorem rem3626_3629 : remainderChunk 3626 3 ≤ 18853627677 :=
  batch_sound 3626 data3626 (RemFast.verifyBatchF_sound 3626 data3626 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3626

section Pack_Z6970ExpandedRemainderData3629

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3629 : List RunRow := [
  (6232706114,[(212,3), (838,2)]),
  (6206868634,[(211,3), (838,2)]),
  (6181079320,[(211,3), (837,2)])
]

theorem rem3629_3632 : remainderChunk 3629 3 ≤ 18620654068 :=
  batch_sound 3629 data3629 (RemFast.verifyBatchF_sound 3629 data3629 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3629

section Pack_Z6970ExpandedRemainderData3632

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3632 : List RunRow := [
  (6155338439,[(210,3), (837,2)]),
  (6129645640,[(210,3), (836,2)]),
  (6104001188,[(209,3), (836,2)])
]

theorem rem3632_3635 : remainderChunk 3632 3 ≤ 18388985267 :=
  batch_sound 3632 data3632 (RemFast.verifyBatchF_sound 3632 data3632 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3632

section Pack_Z6970ExpandedRemainderData3635

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3635 : List RunRow := [
  (6078404737,[(209,3), (835,2)]),
  (6052856557,[(208,3), (835,2)]),
  (6027356298,[(208,3), (834,2)])
]

theorem rem3635_3638 : remainderChunk 3635 3 ≤ 18158617592 :=
  batch_sound 3635 data3635 (RemFast.verifyBatchF_sound 3635 data3635 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3635

section Pack_Z6970ExpandedRemainderData3638

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3638 : List RunRow := [
  (5999567142,[(207,3), (834,2)]),
  (5974140872,[(206,3), (834,2)]),
  (5948773961,[(206,3), (833,2)]),
  (5923443480,[(205,3), (833,2)])
]

theorem rem3638_3642 : remainderChunk 3638 4 ≤ 23845925455 :=
  batch_sound 3638 data3638 (RemFast.verifyBatchF_sound 3638 data3638 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3638

section Pack_Z6970ExpandedRemainderData3642

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3642 : List RunRow := [
  (5898172501,[(205,3), (832,2)]),
  (5872937668,[(204,3), (832,2)]),
  (5847762486,[(204,3), (831,2)]),
  (5822623165,[(203,3), (831,2)])
]

theorem rem3642_3646 : remainderChunk 3642 4 ≤ 23441495820 :=
  batch_sound 3642 data3642 (RemFast.verifyBatchF_sound 3642 data3642 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3642

section Pack_Z6970ExpandedRemainderData3646

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3646 : List RunRow := [
  (5797543649,[(203,3), (830,2)]),
  (5772499710,[(202,3), (830,2)]),
  (5747515734,[(202,3), (829,2)]),
  (5722567053,[(201,3), (829,2)])
]

theorem rem3646_3650 : remainderChunk 3646 4 ≤ 23040126146 :=
  batch_sound 3646 data3646 (RemFast.verifyBatchF_sound 3646 data3646 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3646

section Pack_Z6970ExpandedRemainderData3650

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3650 : List RunRow := [
  (5697678497,[(201,3), (828,2)]),
  (5672824953,[(200,3), (828,2)]),
  (5648031702,[(200,3), (827,2)]),
  (5623273183,[(199,3), (827,2)])
]

theorem rem3650_3654 : remainderChunk 3650 4 ≤ 22641808335 :=
  batch_sound 3650 data3650 (RemFast.verifyBatchF_sound 3650 data3650 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3650

section Pack_Z6970ExpandedRemainderData3654

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3654 : List RunRow := [
  (5598575127,[(199,3), (826,2)]),
  (5573911520,[(198,3), (826,2)]),
  (5549308556,[(198,3), (825,2)]),
  (5524739762,[(197,3), (825,2)])
]

theorem rem3654_3658 : remainderChunk 3654 4 ≤ 22246534965 :=
  batch_sound 3654 data3654 (RemFast.verifyBatchF_sound 3654 data3654 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3654

section Pack_Z6970ExpandedRemainderData3658

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3658 : List RunRow := [
  (5500231789,[(197,3), (824,2)]),
  (5475757705,[(196,3), (824,2)]),
  (5451344631,[(196,3), (823,2)]),
  (5426965168,[(195,3), (823,2)])
]

theorem rem3658_3662 : remainderChunk 3658 4 ≤ 21854299293 :=
  batch_sound 3658 data3658 (RemFast.verifyBatchF_sound 3658 data3658 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3658

section Pack_Z6970ExpandedRemainderData3662

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3662 : List RunRow := [
  (5402646902,[(195,3), (822,2)]),
  (5375600574,[(194,3), (822,2)]),
  (5351353831,[(194,3), (821,2)]),
  (5327154347,[(193,3), (821,2)])
]

theorem rem3662_3666 : remainderChunk 3662 4 ≤ 21456755654 :=
  batch_sound 3662 data3662 (RemFast.verifyBatchF_sound 3662 data3662 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3662

section Pack_Z6970ExpandedRemainderData3666

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3666 : List RunRow := [
  (5303002176,[(193,3), (820,2)]),
  (5278897230,[(192,3), (820,2)]),
  (5254839563,[(192,3), (819,2)]),
  (5230829087,[(191,3), (819,2)])
]

theorem rem3666_3670 : remainderChunk 3666 4 ≤ 21067568056 :=
  batch_sound 3666 data3666 (RemFast.verifyBatchF_sound 3666 data3666 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3666

section Pack_Z6970ExpandedRemainderData3670

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3670 : List RunRow := [
  (5206865856,[(191,3), (818,2)]),
  (5182949788,[(190,3), (818,2)]),
  (5159080935,[(190,3), (817,2)]),
  (5135259217,[(189,3), (817,2)])
]

theorem rem3670_3674 : remainderChunk 3670 4 ≤ 20684155796 :=
  batch_sound 3670 data3670 (RemFast.verifyBatchF_sound 3670 data3670 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3670

section Pack_Z6970ExpandedRemainderData3674

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3674 : List RunRow := [
  (5111484686,[(189,3), (816,2)]),
  (5087757265,[(188,3), (816,2)]),
  (5064077007,[(188,3), (815,2)]),
  (5040443838,[(187,3), (815,2)])
]

theorem rem3674_3678 : remainderChunk 3674 4 ≤ 20303762796 :=
  batch_sound 3674 data3674 (RemFast.verifyBatchF_sound 3674 data3674 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3674

section Pack_Z6970ExpandedRemainderData3678

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3678 : List RunRow := [
  (5016857809,[(187,3), (814,2)]),
  (4993318848,[(186,3), (814,2)]),
  (4969827008,[(186,3), (813,2)]),
  (4946382222,[(185,3), (813,2)])
]

theorem rem3678_3682 : remainderChunk 3678 4 ≤ 19926385887 :=
  batch_sound 3678 data3678 (RemFast.verifyBatchF_sound 3678 data3678 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3678

section Pack_Z6970ExpandedRemainderData3682

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3682 : List RunRow := [
  (4922984538,[(185,3), (812,2)]),
  (4899633892,[(184,3), (812,2)]),
  (4876330336,[(184,3), (811,2)]),
  (4853073808,[(183,3), (811,2)])
]

theorem rem3682_3686 : remainderChunk 3682 4 ≤ 19552022574 :=
  batch_sound 3682 data3682 (RemFast.verifyBatchF_sound 3682 data3682 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3682

section Pack_Z6970ExpandedRemainderData3686

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3686 : List RunRow := [
  (4829864356,[(183,3), (810,2)]),
  (4806701922,[(182,3), (810,2)]),
  (4780397966,[(181,3), (810,2)]),
  (4757323015,[(181,3), (809,2)])
]

theorem rem3686_3690 : remainderChunk 3686 4 ≤ 19174287259 :=
  batch_sound 3686 data3686 (RemFast.verifyBatchF_sound 3686 data3686 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3686

section Pack_Z6970ExpandedRemainderData3690

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3690 : List RunRow := [
  (4734277518,[(180,3), (809,2)]),
  (4711296854,[(180,3), (808,2)]),
  (4688345379,[(179,3), (808,2)]),
  (4665459004,[(179,3), (807,2)])
]

theorem rem3690_3694 : remainderChunk 3690 4 ≤ 18799378755 :=
  batch_sound 3690 data3690 (RemFast.verifyBatchF_sound 3690 data3690 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3690

section Pack_Z6970ExpandedRemainderData3694

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3694 : List RunRow := [
  (4642601549,[(178,3), (807,2)]),
  (4619809467,[(178,3), (806,2)]),
  (4597046041,[(177,3), (806,2)]),
  (4574348264,[(177,3), (805,2)])
]

theorem rem3694_3698 : remainderChunk 3694 4 ≤ 18433805321 :=
  batch_sound 3694 data3694 (RemFast.verifyBatchF_sound 3694 data3694 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3694

section Pack_Z6970ExpandedRemainderData3698

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3698 : List RunRow := [
  (4551678877,[(176,3), (805,2)]),
  (4529075422,[(176,3), (804,2)]),
  (4506500092,[(175,3), (804,2)]),
  (4483990981,[(175,3), (803,2)])
]

theorem rem3698_3702 : remainderChunk 3698 4 ≤ 18071245372 :=
  batch_sound 3698 data3698 (RemFast.verifyBatchF_sound 3698 data3698 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3698

section Pack_Z6970ExpandedRemainderData3702

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3702 : List RunRow := [
  (4461509731,[(174,3), (803,2)]),
  (4439094991,[(174,3), (802,2)]),
  (4416707849,[(173,3), (802,2)]),
  (4394387514,[(173,3), (801,2)])
]

theorem rem3702_3706 : remainderChunk 3702 4 ≤ 17711700085 :=
  batch_sound 3702 data3702 (RemFast.verifyBatchF_sound 3702 data3702 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3702

section Pack_Z6970ExpandedRemainderData3706

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3706 : List RunRow := [
  (4372094515,[(172,3), (801,2)]),
  (4349868622,[(172,3), (800,2)]),
  (4327669804,[(171,3), (800,2)]),
  (4305538400,[(171,3), (799,2)])
]

theorem rem3706_3710 : remainderChunk 3706 4 ≤ 17355171341 :=
  batch_sound 3706 data3706 (RemFast.verifyBatchF_sound 3706 data3706 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3706

section Pack_Z6970ExpandedRemainderData3710

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3710 : List RunRow := [
  (4283433808,[(170,3), (799,2)]),
  (4261396939,[(170,3), (798,2)]),
  (4239386624,[(169,3), (798,2)]),
  (4213870099,[(169,3), (797,2)])
]

theorem rem3710_3714 : remainderChunk 3710 4 ≤ 16998087470 :=
  batch_sound 3710 data3710 (RemFast.verifyBatchF_sound 3710 data3710 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3710

section Pack_Z6970ExpandedRemainderData3714

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3714 : List RunRow := [
  (4191950636,[(168,3), (797,2)]),
  (4170078337,[(168,3), (796,2)]),
  (4148253537,[(167,3), (796,2)]),
  (4126475936,[(167,3), (795,2)])
]

theorem rem3714_3718 : remainderChunk 3714 4 ≤ 16636758446 :=
  batch_sound 3714 data3714 (RemFast.verifyBatchF_sound 3714 data3714 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3714

section Pack_Z6970ExpandedRemainderData3718

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3718 : List RunRow := [
  (4104745867,[(166,3), (795,2)]),
  (4083063035,[(166,3), (794,2)]),
  (4061427776,[(165,3), (794,2)]),
  (4039839794,[(165,3), (793,2)]),
  (4018299424,[(164,3), (793,2)])
]

theorem rem3718_3723 : remainderChunk 3718 5 ≤ 20307375896 :=
  batch_sound 3718 data3718 (RemFast.verifyBatchF_sound 3718 data3718 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3718

section Pack_Z6970ExpandedRemainderData3723

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3723 : List RunRow := [
  (3996806375,[(164,3), (792,2)]),
  (3975360984,[(163,3), (792,2)]),
  (3953962958,[(163,3), (791,2)]),
  (3932612637,[(162,3), (791,2)]),
  (3911309730,[(162,3), (790,2)])
]

theorem rem3723_3728 : remainderChunk 3723 5 ≤ 19770052684 :=
  batch_sound 3723 data3723 (RemFast.verifyBatchF_sound 3723 data3723 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3723

section Pack_Z6970ExpandedRemainderData3728

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3728 : List RunRow := [
  (3890054578,[(161,3), (790,2)]),
  (3868846891,[(161,3), (789,2)]),
  (3847687011,[(160,3), (789,2)]),
  (3826574650,[(160,3), (788,2)]),
  (3805510151,[(159,3), (788,2)])
]

theorem rem3728_3733 : remainderChunk 3728 5 ≤ 19238673281 :=
  batch_sound 3728 data3728 (RemFast.verifyBatchF_sound 3728 data3728 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3728

section Pack_Z6970ExpandedRemainderData3733

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3733 : List RunRow := [
  (3784493229,[(159,3), (787,2)]),
  (3763524227,[(158,3), (787,2)]),
  (3742602859,[(158,3), (786,2)]),
  (3721729473,[(157,3), (786,2)]),
  (3700903785,[(157,3), (785,2)])
]

theorem rem3733_3738 : remainderChunk 3733 5 ≤ 18713253573 :=
  batch_sound 3733 data3733 (RemFast.verifyBatchF_sound 3733 data3733 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3733

section Pack_Z6970ExpandedRemainderData3738

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3738 : List RunRow := [
  (3676206793,[(156,3), (785,2)]),
  (3655452104,[(155,3), (785,2)]),
  (3634770651,[(155,3), (784,2)]),
  (3614111907,[(154,3), (784,2)]),
  (3593526785,[(154,3), (783,2)])
]

theorem rem3738_3743 : remainderChunk 3738 5 ≤ 18174068240 :=
  batch_sound 3738 data3738 (RemFast.verifyBatchF_sound 3738 data3738 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3738

end ZMerged_Bundle6970_8660a2a21a6b124e

section ZMerged_Bundle6970_dea67898dbfa9449
section Pack_Z6970ExpandedRemainderData3743

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3743 : List RunRow := [
  (3572964123,[(153,3), (783,2)]),
  (3552475480,[(153,3), (782,2)]),
  (3532009050,[(152,3), (782,2)]),
  (3511617035,[(152,3), (781,2)]),
  (3491246987,[(151,3), (781,2)])
]

theorem rem3743_3748 : remainderChunk 3743 5 ≤ 17660312675 :=
  batch_sound 3743 data3743 (RemFast.verifyBatchF_sound 3743 data3743 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3743

section Pack_Z6970ExpandedRemainderData3748

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3748 : List RunRow := [
  (3470951760,[(151,3), (780,2)]),
  (3450678254,[(150,3), (780,2)]),
  (3430479974,[(150,3), (779,2)]),
  (3410303172,[(149,3), (779,2)]),
  (3390202010,[(149,3), (778,2)])
]

theorem rem3748_3753 : remainderChunk 3748 5 ≤ 17152615170 :=
  batch_sound 3748 data3748 (RemFast.verifyBatchF_sound 3748 data3748 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3748

section Pack_Z6970ExpandedRemainderData3753

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3753 : List RunRow := [
  (3370122081,[(148,3), (778,2)]),
  (3350118209,[(148,3), (777,2)]),
  (3330135327,[(147,3), (777,2)]),
  (3310228925,[(147,3), (776,2)]),
  (3290343270,[(146,3), (776,2)])
]

theorem rem3753_3758 : remainderChunk 3753 5 ≤ 16650947812 :=
  batch_sound 3753 data3753 (RemFast.verifyBatchF_sound 3753 data3753 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3753

section Pack_Z6970ExpandedRemainderData3758

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3758 : List RunRow := [
  (3270534522,[(146,3), (775,2)]),
  (3250746279,[(145,3), (775,2)]),
  (3231035374,[(145,3), (774,2)]),
  (3211344735,[(144,3), (774,2)]),
  (3191731870,[(144,3), (773,2)])
]

theorem rem3758_3763 : remainderChunk 3758 5 ≤ 16155392780 :=
  batch_sound 3758 data3758 (RemFast.verifyBatchF_sound 3758 data3758 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3758

section Pack_Z6970ExpandedRemainderData3763

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3763 : List RunRow := [
  (3167928325,[(143,3), (773,2)]),
  (3148389076,[(143,3), (772,2)]),
  (3128899053,[(142,3), (772,2)]),
  (3109458279,[(142,3), (771,2)]),
  (3090066836,[(141,3), (771,2)])
]

theorem rem3763_3768 : remainderChunk 3763 5 ≤ 15644741569 :=
  batch_sound 3763 data3763 (RemFast.verifyBatchF_sound 3763 data3763 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3763

section Pack_Z6970ExpandedRemainderData3768

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3768 : List RunRow := [
  (3070724751,[(141,3), (770,2)]),
  (3051432109,[(140,3), (770,2)]),
  (3032188931,[(140,3), (769,2)]),
  (3012995308,[(139,3), (769,2)]),
  (2993851264,[(139,3), (768,2)])
]

theorem rem3768_3773 : remainderChunk 3768 5 ≤ 15161192363 :=
  batch_sound 3768 data3768 (RemFast.verifyBatchF_sound 3768 data3768 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3768

section Pack_Z6970ExpandedRemainderData3773

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3773 : List RunRow := [
  (2974756891,[(138,3), (768,2)]),
  (2955712209,[(138,3), (767,2)]),
  (2936717316,[(137,3), (767,2)]),
  (2917772235,[(137,3), (766,2)]),
  (2898877063,[(136,3), (766,2)]),
  (2880031821,[(136,3), (765,2)])
]

theorem rem3773_3779 : remainderChunk 3773 6 ≤ 17563867535 :=
  batch_sound 3773 data3773 (RemFast.verifyBatchF_sound 3773 data3773 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3773

section Pack_Z6970ExpandedRemainderData3779

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3779 : List RunRow := [
  (2861236613,[(135,3), (765,2)]),
  (2842491459,[(135,3), (764,2)]),
  (2823796465,[(134,3), (764,2)]),
  (2805151650,[(134,3), (763,2)]),
  (2786557125,[(133,3), (763,2)]),
  (2768012908,[(133,3), (762,2)])
]

theorem rem3779_3785 : remainderChunk 3779 6 ≤ 16887246220 :=
  batch_sound 3779 data3779 (RemFast.verifyBatchF_sound 3779 data3779 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3779

section Pack_Z6970ExpandedRemainderData3785

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3785 : List RunRow := [
  (2749519112,[(132,3), (762,2)]),
  (2731075756,[(132,3), (761,2)]),
  (2712682955,[(131,3), (761,2)]),
  (2689871736,[(130,3), (761,2)]),
  (2671589955,[(130,3), (760,2)]),
  (2653324897,[(129,3), (760,2)])
]

theorem rem3785_3791 : remainderChunk 3785 6 ≤ 16208064411 :=
  batch_sound 3785 data3785 (RemFast.verifyBatchF_sound 3785 data3785 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3785

section Pack_Z6970ExpandedRemainderData3791

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3791 : List RunRow := [
  (2635145082,[(129,3), (759,2)]),
  (2616981762,[(128,3), (759,2)]),
  (2598904202,[(128,3), (758,2)]),
  (2580842908,[(127,3), (758,2)]),
  (2562867891,[(127,3), (757,2)]),
  (2544908916,[(126,3), (757,2)])
]

theorem rem3791_3797 : remainderChunk 3791 6 ≤ 15539650761 :=
  batch_sound 3791 data3791 (RemFast.verifyBatchF_sound 3791 data3791 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3791

section Pack_Z6970ExpandedRemainderData3797

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3797 : List RunRow := [
  (2527036744,[(126,3), (756,2)]),
  (2509180385,[(125,3), (756,2)]),
  (2491411357,[(125,3), (755,2)]),
  (2473657919,[(124,3), (755,2)]),
  (2455992347,[(124,3), (754,2)]),
  (2438342137,[(123,3), (754,2)])
]

theorem rem3797_3803 : remainderChunk 3797 6 ≤ 14895620889 :=
  batch_sound 3797 data3797 (RemFast.verifyBatchF_sound 3797 data3797 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3797

section Pack_Z6970ExpandedRemainderData3803

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3803 : List RunRow := [
  (2420780332,[(123,3), (753,2)]),
  (2403233668,[(122,3), (753,2)]),
  (2385775951,[(122,3), (752,2)]),
  (2368333150,[(121,3), (752,2)]),
  (2350979845,[(121,3), (751,2)]),
  (2333641235,[(120,3), (751,2)])
]

theorem rem3803_3809 : remainderChunk 3803 6 ≤ 14262744181 :=
  batch_sound 3803 data3803 (RemFast.verifyBatchF_sound 3803 data3803 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3803

section Pack_Z6970ExpandedRemainderData3809

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3809 : List RunRow := [
  (2316392673,[(120,3), (750,2)]),
  (2299158583,[(119,3), (750,2)]),
  (2282015100,[(119,3), (749,2)]),
  (2264885868,[(118,3), (749,2)]),
  (2243229534,[(118,3), (748,2)]),
  (2226221065,[(117,3), (748,2)]),
  (2209265404,[(117,3), (747,2)])
]

theorem rem3809_3816 : remainderChunk 3809 7 ≤ 15841168227 :=
  batch_sound 3809 data3809 (RemFast.verifyBatchF_sound 3809 data3809 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3809

section Pack_Z6970ExpandedRemainderData3816

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3816 : List RunRow := [
  (2192362957,[(116,3), (747,2)]),
  (2175513497,[(116,3), (746,2)]),
  (2158717430,[(115,3), (746,2)]),
  (2141974529,[(115,3), (745,2)]),
  (2125285203,[(114,3), (745,2)]),
  (2108649229,[(114,3), (744,2)]),
  (2092067013,[(113,3), (744,2)])
]

theorem rem3816_3823 : remainderChunk 3816 7 ≤ 14994569858 :=
  batch_sound 3816 data3816 (RemFast.verifyBatchF_sound 3816 data3816 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3816

section Pack_Z6970ExpandedRemainderData3823

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3823 : List RunRow := [
  (2075538333,[(113,3), (743,2)]),
  (2059063601,[(112,3), (743,2)]),
  (2042642595,[(112,3), (742,2)]),
  (2026275725,[(111,3), (742,2)]),
  (2009962771,[(111,3), (741,2)]),
  (1993704149,[(110,3), (741,2)]),
  (1977499638,[(110,3), (740,2)])
]

theorem rem3823_3830 : remainderChunk 3823 7 ≤ 14184686812 :=
  batch_sound 3823 data3823 (RemFast.verifyBatchF_sound 3823 data3823 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3823

section Pack_Z6970ExpandedRemainderData3830

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3830 : List RunRow := [
  (1961349651,[(109,3), (740,2)]),
  (1945253973,[(109,3), (739,2)]),
  (1929213020,[(108,3), (739,2)]),
  (1913226575,[(108,3), (738,2)]),
  (1897295054,[(107,3), (738,2)]),
  (1881418244,[(107,3), (737,2)]),
  (1865596564,[(106,3), (737,2)])
]

theorem rem3830_3837 : remainderChunk 3830 7 ≤ 13393353081 :=
  batch_sound 3830 data3830 (RemFast.verifyBatchF_sound 3830 data3830 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3830

section Pack_Z6970ExpandedRemainderData3837

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3837 : List RunRow := [
  (1849829799,[(106,3), (736,2)]),
  (1829443770,[(105,3), (736,2)]),
  (1813765205,[(104,3), (736,2)]),
  (1798186600,[(104,3), (735,2)]),
  (1782619020,[(103,3), (735,2)]),
  (1767152036,[(103,3), (734,2)]),
  (1751695868,[(102,3), (734,2)]),
  (1736340937,[(102,3), (733,2)])
]

theorem rem3837_3845 : remainderChunk 3837 8 ≤ 14329033235 :=
  batch_sound 3837 data3837 (RemFast.verifyBatchF_sound 3837 data3837 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3837

section Pack_Z6970ExpandedRemainderData3845

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3845 : List RunRow := [
  (1720996615,[(101,3), (733,2)]),
  (1705754177,[(101,3), (732,2)]),
  (1690522143,[(100,3), (732,2)]),
  (1675392646,[(100,3), (731,2)]),
  (1660273350,[(99,3), (731,2)]),
  (1645257250,[(99,3), (730,2)]),
  (1630251150,[(98,3), (730,2)]),
  (1615348911,[(98,3), (729,2)])
]

theorem rem3845_3853 : remainderChunk 3845 8 ≤ 13343796242 :=
  batch_sound 3845 data3845 (RemFast.verifyBatchF_sound 3845 data3845 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3845

section Pack_Z6970ExpandedRemainderData3853

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3853 : List RunRow := [
  (1600456473,[(97,3), (729,2)]),
  (1585668567,[(97,3), (728,2)]),
  (1570890265,[(96,3), (728,2)]),
  (1556217172,[(96,3), (727,2)]),
  (1541553488,[(95,3), (727,2)]),
  (1526995696,[(95,3), (726,2)]),
  (1512447120,[(94,3), (726,2)]),
  (1498005125,[(94,3), (725,2)])
]

theorem rem3853_3861 : remainderChunk 3853 8 ≤ 12392233906 :=
  batch_sound 3853 data3853 (RemFast.verifyBatchF_sound 3853 data3853 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3853

section Pack_Z6970ExpandedRemainderData3861

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3861 : List RunRow := [
  (1483572155,[(93,3), (725,2)]),
  (1469246461,[(93,3), (724,2)]),
  (1450304806,[(92,3), (724,2)]),
  (1436075186,[(92,3), (723,2)]),
  (1421904298,[(91,3), (723,2)]),
  (1407792142,[(91,3), (722,2)]),
  (1393738983,[(90,3), (722,2)]),
  (1379744821,[(90,3), (721,2)]),
  (1365809925,[(89,3), (721,2)])
]

theorem rem3861_3870 : remainderChunk 3861 9 ≤ 12808188777 :=
  batch_sound 3861 data3861 (RemFast.verifyBatchF_sound 3861 data3861 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3861

section Pack_Z6970ExpandedRemainderData3870

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3870 : List RunRow := [
  (1351934295,[(89,3), (720,2)]),
  (1338118204,[(88,3), (720,2)]),
  (1324361652,[(88,3), (719,2)]),
  (1310664916,[(87,3), (719,2)]),
  (1297027996,[(87,3), (718,2)]),
  (1283451173,[(86,3), (718,2)]),
  (1269934447,[(86,3), (717,2)]),
  (1256478103,[(85,3), (717,2)]),
  (1243082141,[(85,3), (716,2)])
]

theorem rem3870_3879 : remainderChunk 3870 9 ≤ 11675052927 :=
  batch_sound 3870 data3870 (RemFast.verifyBatchF_sound 3870 data3870 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3870

section Pack_Z6970ExpandedRemainderData3879

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3879 : List RunRow := [
  (1229746850,[(84,3), (716,2)]),
  (1216472230,[(84,3), (715,2)]),
  (1203258574,[(83,3), (715,2)]),
  (1190105882,[(83,3), (714,2)]),
  (1177014451,[(82,3), (714,2)]),
  (1163984281,[(82,3), (713,2)]),
  (1151015673,[(81,3), (713,2)]),
  (1138108627,[(81,3), (712,2)]),
  (1125263448,[(80,3), (712,2)]),
  (1107968760,[(79,3), (712,2)])
]

theorem rem3879_3889 : remainderChunk 3879 10 ≤ 11702938776 :=
  batch_sound 3879 data3879 (RemFast.verifyBatchF_sound 3879 data3879 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3879

section Pack_Z6970ExpandedRemainderData3889

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3889 : List RunRow := [
  (1095284440,[(79,3), (711,2)]),
  (1082606520,[(78,3), (711,2)]),
  (1070047495,[(78,3), (710,2)]),
  (1057494711,[(77,3), (710,2)]),
  (1045061615,[(77,3), (709,2)]),
  (1032634603,[(76,3), (709,2)]),
  (1020328078,[(76,3), (708,2)]),
  (1008027482,[(75,3), (708,2)]),
  (995848178,[(75,3), (707,2)]),
  (983674650,[(74,3), (707,2)])
]

theorem rem3889_3899 : remainderChunk 3889 10 ≤ 10391007772 :=
  batch_sound 3889 data3889 (RemFast.verifyBatchF_sound 3889 data3889 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3889

section Pack_Z6970ExpandedRemainderData3899

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3899 : List RunRow := [
  (971623225,[(74,3), (706,2)]),
  (959577425,[(73,3), (706,2)]),
  (947654545,[(73,3), (705,2)]),
  (935737141,[(72,3), (705,2)]),
  (923943480,[(72,3), (704,2)]),
  (912155148,[(71,3), (704,2)]),
  (900491388,[(71,3), (703,2)]),
  (888832812,[(70,3), (703,2)]),
  (877299643,[(70,3), (702,2)]),
  (865771515,[(69,3), (702,2)]),
  (854369635,[(69,3), (701,2)])
]

theorem rem3899_3910 : remainderChunk 3899 11 ≤ 10037455957 :=
  batch_sound 3899 data3899 (RemFast.verifyBatchF_sound 3899 data3899 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3899

section Pack_Z6970ExpandedRemainderData3910

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3910 : List RunRow := [
  (842972655,[(68,3), (701,2)]),
  (831702770,[(68,3), (700,2)]),
  (820437646,[(67,3), (700,2)]),
  (805084402,[(67,3), (699,2)]),
  (793997168,[(66,3), (699,2)]),
  (782976673,[(66,3), (698,2)]),
  (772023417,[(65,3), (698,2)]),
  (761137267,[(65,3), (697,2)]),
  (750318725,[(64,3), (697,2)]),
  (739567660,[(64,3), (696,2)]),
  (728884576,[(63,3), (696,2)]),
  (718269344,[(63,3), (695,2)])
]

theorem rem3910_3922 : remainderChunk 3910 12 ≤ 9347372303 :=
  batch_sound 3910 data3910 (RemFast.verifyBatchF_sound 3910 data3910 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3910

section Pack_Z6970ExpandedRemainderData3922

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3922 : List RunRow := [
  (707722470,[(62,3), (695,2)]),
  (697243827,[(62,3), (694,2)]),
  (686833923,[(61,3), (694,2)]),
  (676492633,[(61,3), (693,2)]),
  (666220467,[(60,3), (693,2)]),
  (656017302,[(60,3), (692,2)]),
  (645883650,[(59,3), (692,2)]),
  (635819390,[(59,3), (691,2)]),
  (625825036,[(58,3), (691,2)]),
  (615900469,[(58,3), (690,2)]),
  (606046205,[(57,3), (690,2)]),
  (596262127,[(57,3), (689,2)]),
  (586548753,[(56,3), (689,2)]),
  (576905968,[(56,3), (688,2)])
]

theorem rem3922_3936 : remainderChunk 3922 14 ≤ 8979722220 :=
  batch_sound 3922 data3922 (RemFast.verifyBatchF_sound 3922 data3922 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3922

section Pack_Z6970ExpandedRemainderData3936

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3936 : List RunRow := [
  (567334292,[(55,3), (688,2)]),
  (557833612,[(55,3), (687,2)]),
  (544629030,[(54,3), (687,2)]),
  (535256865,[(53,3), (687,2)]),
  (526025745,[(53,3), (686,2)]),
  (516797541,[(52,3), (686,2)]),
  (507711327,[(52,3), (685,2)]),
  (498627922,[(51,3), (685,2)]),
  (489687458,[(51,3), (684,2)]),
  (480749698,[(50,3), (684,2)]),
  (471955836,[(50,3), (683,2)]),
  (463164575,[(49,3), (683,2)]),
  (454518175,[(49,3), (682,2)]),
  (445874275,[(48,3), (682,2)]),
  (437376205,[(48,3), (681,2)]),
  (428880536,[(47,3), (681,2)])
]

theorem rem3936_3952 : remainderChunk 3936 16 ≤ 7926423092 :=
  batch_sound 3936 data3936 (RemFast.verifyBatchF_sound 3936 data3936 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3936

section Pack_Z6970ExpandedRemainderData3952

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3952 : List RunRow := [
  (420531672,[(47,3), (680,2)]),
  (412185112,[(46,3), (680,2)]),
  (403986338,[(46,3), (679,2)]),
  (395789773,[(45,3), (679,2)]),
  (387741981,[(45,3), (678,2)]),
  (379696305,[(44,3), (678,2)]),
  (371800395,[(44,3), (677,2)]),
  (363906510,[(43,3), (677,2)]),
  (356163390,[(43,3), (676,2)]),
  (348422206,[(42,3), (676,2)]),
  (340832792,[(42,3), (675,2)]),
  (330068977,[(41,3), (675,2)]),
  (322622643,[(41,3), (674,2)]),
  (315254207,[(40,3), (674,2)]),
  (307963669,[(40,3), (673,2)]),
  (300751500,[(39,3), (673,2)]),
  (293617700,[(39,3), (672,2)]),
  (286562744,[(38,3), (672,2)]),
  (279586632,[(38,3), (671,2)])
]

theorem rem3952_3971 : remainderChunk 3952 19 ≤ 6617484546 :=
  batch_sound 3952 data3952 (RemFast.verifyBatchF_sound 3952 data3952 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3952

section Pack_Z6970ExpandedRemainderData3971

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3971 : List RunRow := [
  (272689843,[(37,3), (671,2)]),
  (265872377,[(37,3), (670,2)]),
  (259134717,[(36,3), (670,2)]),
  (252476863,[(36,3), (669,2)]),
  (245899302,[(35,3), (669,2)]),
  (239402034,[(35,3), (668,2)]),
  (232985550,[(34,3), (668,2)]),
  (226649850,[(34,3), (667,2)]),
  (220395429,[(33,3), (667,2)]),
  (214222287,[(33,3), (666,2)]),
  (208130923,[(32,3), (666,2)]),
  (202121337,[(32,3), (665,2)]),
  (196194032,[(31,3), (665,2)]),
  (190349008,[(31,3), (664,2)]),
  (184586772,[(30,3), (664,2)]),
  (178907324,[(30,3), (663,2)]),
  (173311175,[(29,3), (663,2)]),
  (165310005,[(28,3), (663,2)]),
  (159955561,[(28,3), (662,2)]),
  (154601958,[(27,3), (662,2)]),
  (149416498,[(27,3), (661,2)]),
  (144231822,[(26,3), (661,2)]),
  (139216392,[(26,3), (660,2)]),
  (134201691,[(25,3), (660,2)]),
  (129357345,[(25,3), (659,2)]),
  (124513675,[(24,3), (659,2)])
]

theorem rem3971_3997 : remainderChunk 3971 26 ≤ 5064133770 :=
  batch_sound 3971 data3971 (RemFast.verifyBatchF_sound 3971 data3971 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3971

section Pack_Z6970ExpandedRemainderData3997

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3997 : List RunRow := [
  (119841475,[(24,3), (658,2)]),
  (115169900,[(23,3), (658,2)]),
  (110670916,[(23,3), (657,2)]),
  (106172508,[(22,3), (657,2)]),
  (101847818,[(22,3), (656,2)]),
  (97523657,[(21,3), (656,2)]),
  (93374347,[(21,3), (655,2)]),
  (89225521,[(20,3), (655,2)]),
  (85252685,[(20,3), (654,2)]),
  (81280290,[(19,3), (654,2)]),
  (77485030,[(19,3), (653,2)]),
  (73690170,[(18,3), (653,2)]),
  (70073596,[(18,3), (652,2)]),
  (66457383,[(17,3), (652,2)]),
  (63020613,[(17,3), (651,2)]),
  (59584167,[(16,3), (651,2)]),
  (54788110,[(16,3), (650,2)]),
  (51618344,[(15,3), (650,2)]),
  (48539736,[(15,3), (649,2)]),
  (45552890,[(14,3), (649,2)]),
  (42657775,[(14,3), (648,2)]),
  (39854997,[(13,3), (648,2)]),
  (37144527,[(13,3), (647,2)]),
  (34526973,[(12,3), (647,2)]),
  (32002308,[(12,3), (646,2)]),
  (29571142,[(11,3), (646,2)])
]

theorem rem3997_4023 : remainderChunk 3997 26 ≤ 1826926878 :=
  batch_sound 3997 data3997 (RemFast.verifyBatchF_sound 3997 data3997 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3997

section Pack_Z6970ExpandedRemainderData4023

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data4023 : List RunRow := [
  (27233450,[(11,3), (645,2)]),
  (24989844,[(10,3), (645,2)])
]

theorem rem4023_4025 : remainderChunk 4023 2 ≤ 52223294 :=
  batch_sound 4023 data4023 (RemFast.verifyBatchF_sound 4023 data4023 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData4023

end ZMerged_Bundle6970_dea67898dbfa9449

section ZMerged_Bundle6970_6ca6bf604b3acf4d
section Pack_Z6970ExpandedRemainderData0000

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data0 : List RunRow := [
  (3000,[(3000,0), (1679,0)]),
  (11996,[(3000,0), (1675,0), (3,2)]),
  (29980,[(3000,0), (1671,0), (6,2)]),
  (59940,[(3000,0), (1667,0), (9,2)]),
  (104860,[(3000,0), (1663,0), (12,2)]),
  (167720,[(3000,0), (1659,0), (15,2)]),
  (251496,[(3000,0), (1655,0), (18,2)]),
  (359160,[(3000,0), (1651,0), (21,2)]),
  (493680,[(3000,0), (1647,0), (24,2)]),
  (658020,[(3000,0), (1643,0), (27,2)]),
  (855140,[(3000,0), (1639,0), (30,2)]),
  (1087996,[(3000,0), (1635,0), (33,2)]),
  (1359540,[(3000,0), (1631,0), (36,2)]),
  (1672720,[(3000,0), (1627,0), (39,2)]),
  (2030480,[(3000,0), (1623,0), (42,2)]),
  (2435760,[(3000,0), (1619,0), (45,2)]),
  (2891496,[(3000,0), (1615,0), (48,2)]),
  (3400620,[(3000,0), (1611,0), (51,2)]),
  (3966060,[(3000,0), (1607,0), (54,2)]),
  (4590740,[(3000,0), (1603,0), (57,2)]),
  (5277580,[(3000,0), (1599,0), (60,2)]),
  (6029496,[(3000,0), (1595,0), (63,2)]),
  (6849400,[(3000,0), (1591,0), (66,2)]),
  (7740200,[(3000,0), (1587,0), (69,2)]),
  (8704800,[(3000,0), (1583,0), (72,2)]),
  (9746100,[(3000,0), (1579,0), (75,2)]),
  (10866996,[(3000,0), (1575,0), (78,2)]),
  (12070380,[(3000,0), (1571,0), (81,2)]),
  (13359140,[(3000,0), (1567,0), (84,2)]),
  (14736160,[(3000,0), (1563,0), (87,2)]),
  (16204320,[(3000,0), (1559,0), (90,2)]),
  (17766496,[(3000,0), (1555,0), (93,2)]),
  (19425560,[(3000,0), (1551,0), (96,2)]),
  (21184380,[(3000,0), (1547,0), (99,2)]),
  (23045820,[(3000,0), (1543,0), (102,2)]),
  (25012740,[(3000,0), (1539,0), (105,2)]),
  (27087996,[(3000,0), (1535,0), (108,2)]),
  (29274440,[(3000,0), (1531,0), (111,2)]),
  (31574920,[(3000,0), (1527,0), (114,2)]),
  (33992280,[(3000,0), (1523,0), (117,2)]),
  (36529360,[(3000,0), (1519,0), (120,2)]),
  (39188996,[(3000,0), (1515,0), (123,2)]),
  (41974020,[(3000,0), (1511,0), (126,2)]),
  (44887260,[(3000,0), (1507,0), (129,2)]),
  (47931540,[(3000,0), (1503,0), (132,2)]),
  (51109680,[(3000,0), (1499,0), (135,2)]),
  (54424496,[(3000,0), (1495,0), (138,2)]),
  (57878800,[(3000,0), (1491,0), (141,2)]),
  (61475400,[(3000,0), (1487,0), (144,2)]),
  (65217100,[(3000,0), (1483,0), (147,2)]),
  (69106700,[(3000,0), (1479,0), (150,2)]),
  (73146996,[(3000,0), (1475,0), (153,2)]),
  (77340780,[(3000,0), (1471,0), (156,2)]),
  (81690840,[(3000,0), (1467,0), (159,2)]),
  (86199960,[(3000,0), (1463,0), (162,2)]),
  (90870920,[(3000,0), (1459,0), (165,2)]),
  (95706496,[(3000,0), (1455,0), (168,2)]),
  (100709460,[(3000,0), (1451,0), (171,2)]),
  (105882580,[(3000,0), (1447,0), (174,2)]),
  (111228620,[(3000,0), (1443,0), (177,2)]),
  (116750340,[(3000,0), (1439,0), (180,2)]),
  (122450496,[(3000,0), (1435,0), (183,2)]),
  (128331840,[(3000,0), (1431,0), (186,2)]),
  (134397120,[(3000,0), (1427,0), (189,2)]),
  (140649080,[(3000,0), (1423,0), (192,2)]),
  (147090460,[(3000,0), (1419,0), (195,2)]),
  (153723996,[(3000,0), (1415,0), (198,2)]),
  (160552420,[(3000,0), (1411,0), (201,2)]),
  (167578460,[(3000,0), (1407,0), (204,2)]),
  (174804840,[(3000,0), (1403,0), (207,2)]),
  (182234280,[(3000,0), (1399,0), (210,2)]),
  (189869496,[(3000,0), (1395,0), (213,2)]),
  (197713200,[(3000,0), (1391,0), (216,2)]),
  (205768100,[(3000,0), (1387,0), (219,2)]),
  (214036900,[(3000,0), (1383,0), (222,2)]),
  (222522300,[(3000,0), (1379,0), (225,2)]),
  (231226996,[(3000,0), (1375,0), (228,2)]),
  (240153680,[(3000,0), (1371,0), (231,2)]),
  (249305040,[(3000,0), (1367,0), (234,2)]),
  (258683760,[(3000,0), (1363,0), (237,2)]),
  (268292520,[(3000,0), (1359,0), (240,2)]),
  (278133996,[(3000,0), (1355,0), (243,2)]),
  (288210860,[(3000,0), (1351,0), (246,2)]),
  (298525780,[(3000,0), (1347,0), (249,2)]),
  (309081420,[(3000,0), (1343,0), (252,2)]),
  (319880440,[(3000,0), (1339,0), (255,2)]),
  (330925496,[(3000,0), (1335,0), (258,2)]),
  (342219240,[(3000,0), (1331,0), (261,2)]),
  (353764320,[(3000,0), (1327,0), (264,2)]),
  (365563380,[(3000,0), (1323,0), (267,2)]),
  (377619060,[(3000,0), (1319,0), (270,2)]),
  (389933996,[(3000,0), (1315,0), (273,2)]),
  (402510820,[(3000,0), (1311,0), (276,2)]),
  (415352160,[(3000,0), (1307,0), (279,2)]),
  (428460640,[(3000,0), (1303,0), (282,2)]),
  (441838880,[(3000,0), (1299,0), (285,2)])
]

theorem rem0_96 : remainderChunk 0 96 ≤ 11007035424 :=
  batch_sound 0 data0 (RemFast.verifyBatchF_sound 0 data0 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData0000

section Pack_Z6970ExpandedRemainderData0096

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data96 : List RunRow := [
  (455489496,[(3000,0), (1295,0), (288,2)]),
  (469415100,[(3000,0), (1291,0), (291,2)]),
  (483618300,[(3000,0), (1287,0), (294,2)]),
  (498101700,[(3000,0), (1283,0), (297,2)]),
  (512867900,[(3000,0), (1279,0), (300,2)]),
  (527919496,[(3000,0), (1275,0), (303,2)]),
  (543259080,[(3000,0), (1271,0), (306,2)]),
  (558889240,[(3000,0), (1267,0), (309,2)]),
  (574812560,[(3000,0), (1263,0), (312,2)]),
  (591031620,[(3000,0), (1259,0), (315,2)]),
  (607548996,[(3000,0), (1255,0), (318,2)]),
  (624367260,[(3000,0), (1251,0), (321,2)]),
  (641488980,[(3000,0), (1247,0), (324,2)]),
  (658916720,[(3000,0), (1243,0), (327,2)]),
  (676653040,[(3000,0), (1239,0), (330,2)]),
  (694700496,[(3000,0), (1235,0), (333,2)]),
  (713061640,[(3000,0), (1231,0), (336,2)]),
  (731739020,[(3000,0), (1227,0), (339,2)]),
  (750735180,[(3000,0), (1223,0), (342,2)]),
  (770052660,[(3000,0), (1219,0), (345,2)]),
  (789693996,[(3000,0), (1215,0), (348,2)]),
  (809661720,[(3000,0), (1211,0), (351,2)]),
  (829958360,[(3000,0), (1207,0), (354,2)]),
  (850586440,[(3000,0), (1203,0), (357,2)]),
  (871548480,[(3000,0), (1199,0), (360,2)]),
  (892846996,[(3000,0), (1195,0), (363,2)]),
  (914484500,[(3000,0), (1191,0), (366,2)]),
  (936463500,[(3000,0), (1187,0), (369,2)]),
  (958786500,[(3000,0), (1183,0), (372,2)]),
  (981456000,[(3000,0), (1179,0), (375,2)]),
  (1004474496,[(3000,0), (1175,0), (378,2)]),
  (1027844480,[(3000,0), (1171,0), (381,2)]),
  (1051568440,[(3000,0), (1167,0), (384,2)]),
  (1075648860,[(3000,0), (1163,0), (387,2)]),
  (1100088220,[(3000,0), (1159,0), (390,2)]),
  (1124888996,[(3000,0), (1155,0), (393,2)]),
  (1150053660,[(3000,0), (1151,0), (396,2)]),
  (1175584680,[(3000,0), (1147,0), (399,2)]),
  (1201484520,[(3000,0), (1143,0), (402,2)]),
  (1227755640,[(3000,0), (1139,0), (405,2)]),
  (1254400496,[(3000,0), (1135,0), (408,2)]),
  (1281421540,[(3000,0), (1131,0), (411,2)]),
  (1308821220,[(3000,0), (1127,0), (414,2)]),
  (1336601980,[(3000,0), (1123,0), (417,2)]),
  (1364766260,[(3000,0), (1119,0), (420,2)]),
  (1393316496,[(3000,0), (1115,0), (423,2)]),
  (1422255120,[(3000,0), (1111,0), (426,2)]),
  (1451584560,[(3000,0), (1107,0), (429,2)]),
  (1481307240,[(3000,0), (1103,0), (432,2)]),
  (1511425580,[(3000,0), (1099,0), (435,2)]),
  (1541941996,[(3000,0), (1095,0), (438,2)]),
  (1572858900,[(3000,0), (1091,0), (441,2)]),
  (1604178700,[(3000,0), (1087,0), (444,2)]),
  (1635903800,[(3000,0), (1083,0), (447,2)]),
  (1668036600,[(3000,0), (1079,0), (450,2)]),
  (1700579496,[(3000,0), (1075,0), (453,2)]),
  (1733534880,[(3000,0), (1071,0), (456,2)]),
  (1766905140,[(3000,0), (1067,0), (459,2)]),
  (1800692660,[(3000,0), (1063,0), (462,2)]),
  (1834899820,[(3000,0), (1059,0), (465,2)]),
  (1869528996,[(3000,0), (1055,0), (468,2)]),
  (1904582560,[(3000,0), (1051,0), (471,2)]),
  (1940062880,[(3000,0), (1047,0), (474,2)]),
  (1975972320,[(3000,0), (1043,0), (477,2)]),
  (2012313240,[(3000,0), (1039,0), (480,2)]),
  (2049087996,[(3000,0), (1035,0), (483,2)]),
  (2086298940,[(3000,0), (1031,0), (486,2)]),
  (2123948420,[(3000,0), (1027,0), (489,2)]),
  (2162038780,[(3000,0), (1023,0), (492,2)]),
  (2200572360,[(3000,0), (1019,0), (495,2)]),
  (2239551496,[(3000,0), (1015,0), (498,2)]),
  (2278978520,[(3000,0), (1011,0), (501,2)]),
  (2318855760,[(3000,0), (1007,0), (504,2)]),
  (2359185540,[(3000,0), (1003,0), (507,2)]),
  (2399970180,[(3000,0), (999,0), (510,2)]),
  (2441211996,[(3000,0), (995,0), (513,2)]),
  (2482913300,[(3000,0), (991,0), (516,2)]),
  (2525076400,[(3000,0), (987,0), (519,2)]),
  (2567703600,[(3000,0), (983,0), (522,2)]),
  (2610797200,[(3000,0), (979,0), (525,2)]),
  (2654359496,[(3000,0), (975,0), (528,2)]),
  (2698392780,[(3000,0), (971,0), (531,2)]),
  (2742899340,[(3000,0), (967,0), (534,2)]),
  (2787881460,[(3000,0), (963,0), (537,2)]),
  (2833341420,[(3000,0), (959,0), (540,2)]),
  (2879281496,[(3000,0), (955,0), (543,2)]),
  (2925703960,[(3000,0), (951,0), (546,2)]),
  (2972611080,[(3000,0), (947,0), (549,2)]),
  (3020005120,[(3000,0), (943,0), (552,2)]),
  (3067888340,[(3000,0), (939,0), (555,2)]),
  (3116262996,[(3000,0), (935,0), (558,2)]),
  (3165131340,[(3000,0), (931,0), (561,2)]),
  (3214495620,[(3000,0), (927,0), (564,2)]),
  (3264358080,[(3000,0), (923,0), (567,2)]),
  (3314720960,[(3000,0), (919,0), (570,2)]),
  (3365586496,[(3000,0), (915,0), (573,2)])
]

theorem rem96_192 : remainderChunk 96 96 ≤ 155296549920 :=
  batch_sound 96 data96 (RemFast.verifyBatchF_sound 96 data96 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData0096

section Pack_Z6970ExpandedRemainderData0192

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data192 : List RunRow := [
  (3416956920,[(3000,0), (911,0), (576,2)]),
  (3468834460,[(3000,0), (907,0), (579,2)]),
  (3521221340,[(3000,0), (903,0), (582,2)]),
  (3574119780,[(3000,0), (899,0), (585,2)]),
  (3627531996,[(3000,0), (895,0), (588,2)]),
  (3681460200,[(3000,0), (891,0), (591,2)]),
  (3735906600,[(3000,0), (887,0), (594,2)]),
  (3790873400,[(3000,0), (883,0), (597,2)]),
  (3846362800,[(3000,0), (879,0), (600,2)]),
  (3902376996,[(3000,0), (875,0), (603,2)]),
  (3958918180,[(3000,0), (871,0), (606,2)]),
  (4015988540,[(3000,0), (867,0), (609,2)]),
  (4073590260,[(3000,0), (863,0), (612,2)]),
  (4131725520,[(3000,0), (859,0), (615,2)]),
  (4190396496,[(3000,0), (855,0), (618,2)]),
  (4249605360,[(3000,0), (851,0), (621,2)]),
  (4309354280,[(3000,0), (847,0), (624,2)]),
  (4369645420,[(3000,0), (843,0), (627,2)]),
  (4430480940,[(3000,0), (839,0), (630,2)]),
  (4491862996,[(3000,0), (835,0), (633,2)]),
  (4553793740,[(3000,0), (831,0), (636,2)]),
  (4616275320,[(3000,0), (827,0), (639,2)]),
  (4679309880,[(3000,0), (823,0), (642,2)]),
  (4742899560,[(3000,0), (819,0), (645,2)]),
  (4807046496,[(3000,0), (815,0), (648,2)]),
  (4871752820,[(3000,0), (811,0), (651,2)]),
  (4937020660,[(3000,0), (807,0), (654,2)]),
  (5002852140,[(3000,0), (803,0), (657,2)]),
  (5069249380,[(3000,0), (799,0), (660,2)]),
  (5136214496,[(3000,0), (795,0), (663,2)]),
  (5203749600,[(3000,0), (791,0), (666,2)]),
  (5271856800,[(3000,0), (787,0), (669,2)]),
  (5340538200,[(3000,0), (783,0), (672,2)]),
  (5409795900,[(3000,0), (779,0), (675,2)]),
  (5479631996,[(3000,0), (775,0), (678,2)]),
  (5550048580,[(3000,0), (771,0), (681,2)]),
  (5621047740,[(3000,0), (767,0), (684,2)]),
  (5692631560,[(3000,0), (763,0), (687,2)]),
  (5764802120,[(3000,0), (759,0), (690,2)]),
  (5837561496,[(3000,0), (755,0), (693,2)]),
  (5910911760,[(3000,0), (751,0), (696,2)]),
  (5984854980,[(3000,0), (747,0), (699,2)]),
  (6059393220,[(3000,0), (743,0), (702,2)]),
  (6134528540,[(3000,0), (739,0), (705,2)]),
  (6210262996,[(3000,0), (735,0), (708,2)]),
  (6286598640,[(3000,0), (731,0), (711,2)]),
  (6363537520,[(3000,0), (727,0), (714,2)]),
  (6441081680,[(3000,0), (723,0), (717,2)]),
  (6519233160,[(3000,0), (719,0), (720,2)]),
  (6597993996,[(3000,0), (715,0), (723,2)]),
  (6677366220,[(3000,0), (711,0), (726,2)]),
  (6757351860,[(3000,0), (707,0), (729,2)]),
  (6837952940,[(3000,0), (703,0), (732,2)]),
  (6919171480,[(3000,0), (699,0), (735,2)]),
  (7001009496,[(3000,0), (695,0), (738,2)]),
  (7083469000,[(3000,0), (691,0), (741,2)]),
  (7166552000,[(3000,0), (687,0), (744,2)]),
  (7250260500,[(3000,0), (683,0), (747,2)]),
  (7334596500,[(3000,0), (679,0), (750,2)]),
  (7419561996,[(3000,0), (675,0), (753,2)]),
  (7505158980,[(3000,0), (671,0), (756,2)]),
  (7591389440,[(3000,0), (667,0), (759,2)]),
  (7678255360,[(3000,0), (663,0), (762,2)]),
  (7765758720,[(3000,0), (659,0), (765,2)]),
  (7853901496,[(3000,0), (655,0), (768,2)]),
  (7942685660,[(3000,0), (651,0), (771,2)]),
  (8032113180,[(3000,0), (647,0), (774,2)]),
  (8122186020,[(3000,0), (643,0), (777,2)]),
  (8212906140,[(3000,0), (639,0), (780,2)]),
  (8304275496,[(3000,0), (635,0), (783,2)]),
  (8396296040,[(3000,0), (631,0), (786,2)]),
  (8488969720,[(3000,0), (627,0), (789,2)]),
  (8582298480,[(3000,0), (623,0), (792,2)]),
  (8676284260,[(3000,0), (619,0), (795,2)]),
  (8770928996,[(3000,0), (615,0), (798,2)]),
  (8866234620,[(3000,0), (611,0), (801,2)]),
  (8962203060,[(3000,0), (607,0), (804,2)]),
  (9058836240,[(3000,0), (603,0), (807,2)]),
  (9156136080,[(3000,0), (599,0), (810,2)]),
  (9254104496,[(3000,0), (595,0), (813,2)]),
  (9352743400,[(3000,0), (591,0), (816,2)]),
  (9452054700,[(3000,0), (587,0), (819,2)]),
  (9552040300,[(3000,0), (583,0), (822,2)]),
  (9652702100,[(3000,0), (579,0), (825,2)]),
  (9754041996,[(3000,0), (575,0), (828,2)]),
  (9856061880,[(3000,0), (571,0), (831,2)]),
  (9958763640,[(3000,0), (567,0), (834,2)]),
  (10062149160,[(3000,0), (563,0), (837,2)]),
  (10166220320,[(3000,0), (559,0), (840,2)]),
  (10270978996,[(3000,0), (555,0), (843,2)]),
  (10376427060,[(3000,0), (551,0), (846,2)]),
  (10482566380,[(3000,0), (547,0), (849,2)]),
  (10589398820,[(3000,0), (543,0), (852,2)]),
  (10696926240,[(3000,0), (539,0), (855,2)]),
  (10805150496,[(3000,0), (535,0), (858,2)]),
  (10914073440,[(3000,0), (531,0), (861,2)])
]

theorem rem192_288 : remainderChunk 192 96 ≤ 644494200864 :=
  batch_sound 192 data192 (RemFast.verifyBatchF_sound 192 data192 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData0192

section Pack_Z6970ExpandedRemainderData0288

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data288 : List RunRow := [
  (11023696920,[(3000,0), (527,0), (864,2)]),
  (11134022780,[(3000,0), (523,0), (867,2)]),
  (11245052860,[(3000,0), (519,0), (870,2)]),
  (11356788996,[(3000,0), (515,0), (873,2)]),
  (11469233020,[(3000,0), (511,0), (876,2)]),
  (11582386760,[(3000,0), (507,0), (879,2)]),
  (11696252040,[(3000,0), (503,0), (882,2)]),
  (11810830680,[(3000,0), (499,0), (885,2)]),
  (11926124496,[(3000,0), (495,0), (888,2)]),
  (12042135300,[(3000,0), (491,0), (891,2)]),
  (12158864900,[(3000,0), (487,0), (894,2)]),
  (12276315100,[(3000,0), (483,0), (897,2)]),
  (12394487700,[(3000,0), (479,0), (900,2)]),
  (12513384496,[(3000,0), (475,0), (903,2)]),
  (12633007280,[(3000,0), (471,0), (906,2)]),
  (12753357840,[(3000,0), (467,0), (909,2)]),
  (12874437960,[(3000,0), (463,0), (912,2)]),
  (12996249420,[(3000,0), (459,0), (915,2)]),
  (13118793996,[(3000,0), (455,0), (918,2)]),
  (13242073460,[(3000,0), (451,0), (921,2)]),
  (13366089580,[(3000,0), (447,0), (924,2)]),
  (13490844120,[(3000,0), (443,0), (927,2)]),
  (13616338840,[(3000,0), (439,0), (930,2)]),
  (13742575496,[(3000,0), (435,0), (933,2)]),
  (13869555840,[(3000,0), (431,0), (936,2)]),
  (13997281620,[(3000,0), (427,0), (939,2)]),
  (14125754580,[(3000,0), (423,0), (942,2)]),
  (14254976460,[(3000,0), (419,0), (945,2)]),
  (14384948996,[(3000,0), (415,0), (948,2)]),
  (14515673920,[(3000,0), (411,0), (951,2)]),
  (14647152960,[(3000,0), (407,0), (954,2)]),
  (14779387840,[(3000,0), (403,0), (957,2)]),
  (14912380280,[(3000,0), (399,0), (960,2)]),
  (15046131996,[(3000,0), (395,0), (963,2)]),
  (15180644700,[(3000,0), (391,0), (966,2)]),
  (15315920100,[(3000,0), (387,0), (969,2)]),
  (15451959900,[(3000,0), (383,0), (972,2)]),
  (15588765800,[(3000,0), (379,0), (975,2)]),
  (15726339496,[(3000,0), (375,0), (978,2)]),
  (15864682680,[(3000,0), (371,0), (981,2)]),
  (16003797040,[(3000,0), (367,0), (984,2)]),
  (16143684260,[(3000,0), (363,0), (987,2)]),
  (16284346020,[(3000,0), (359,0), (990,2)]),
  (16425783996,[(3000,0), (355,0), (993,2)]),
  (16567999860,[(3000,0), (351,0), (996,2)]),
  (16710995280,[(3000,0), (347,0), (999,2)]),
  (16854771920,[(3000,0), (343,0), (1002,2)]),
  (16999331440,[(3000,0), (339,0), (1005,2)]),
  (17144675496,[(3000,0), (335,0), (1008,2)]),
  (17290805740,[(3000,0), (331,0), (1011,2)]),
  (17437723820,[(3000,0), (327,0), (1014,2)]),
  (17585431380,[(3000,0), (323,0), (1017,2)]),
  (17733930060,[(3000,0), (319,0), (1020,2)]),
  (17883221496,[(3000,0), (315,0), (1023,2)]),
  (18033307320,[(3000,0), (311,0), (1026,2)]),
  (18184189160,[(3000,0), (307,0), (1029,2)]),
  (18335868640,[(3000,0), (303,0), (1032,2)]),
  (18488347380,[(3000,0), (299,0), (1035,2)]),
  (18641626996,[(3000,0), (295,0), (1038,2)]),
  (18795709100,[(3000,0), (291,0), (1041,2)]),
  (18950595300,[(3000,0), (287,0), (1044,2)]),
  (19106287200,[(3000,0), (283,0), (1047,2)]),
  (19262786400,[(3000,0), (279,0), (1050,2)]),
  (19420094496,[(3000,0), (275,0), (1053,2)]),
  (19578213080,[(3000,0), (271,0), (1056,2)]),
  (19737143740,[(3000,0), (267,0), (1059,2)]),
  (19896888060,[(3000,0), (263,0), (1062,2)]),
  (20057447620,[(3000,0), (259,0), (1065,2)]),
  (20218823996,[(3000,0), (255,0), (1068,2)]),
  (20381018760,[(3000,0), (251,0), (1071,2)]),
  (20544033480,[(3000,0), (247,0), (1074,2)]),
  (20707869720,[(3000,0), (243,0), (1077,2)]),
  (20872529040,[(3000,0), (239,0), (1080,2)]),
  (21038012996,[(3000,0), (235,0), (1083,2)]),
  (21204323140,[(3000,0), (231,0), (1086,2)]),
  (21371461020,[(3000,0), (227,0), (1089,2)]),
  (21539428180,[(3000,0), (223,0), (1092,2)]),
  (21708226160,[(3000,0), (219,0), (1095,2)]),
  (21877856496,[(3000,0), (215,0), (1098,2)]),
  (22048320720,[(3000,0), (211,0), (1101,2)]),
  (22219620360,[(3000,0), (207,0), (1104,2)]),
  (22391756940,[(3000,0), (203,0), (1107,2)]),
  (22564731980,[(3000,0), (199,0), (1110,2)]),
  (22738546996,[(3000,0), (195,0), (1113,2)]),
  (22913203500,[(3000,0), (191,0), (1116,2)]),
  (23088703000,[(3000,0), (187,0), (1119,2)]),
  (23265047000,[(3000,0), (183,0), (1122,2)]),
  (23442237000,[(3000,0), (179,0), (1125,2)]),
  (23620274496,[(3000,0), (175,0), (1128,2)]),
  (23799160980,[(3000,0), (171,0), (1131,2)]),
  (23978897940,[(3000,0), (167,0), (1134,2)]),
  (24159486860,[(3000,0), (163,0), (1137,2)]),
  (24340929220,[(3000,0), (159,0), (1140,2)]),
  (24523226496,[(3000,0), (155,0), (1143,2)]),
  (24706380160,[(3000,0), (151,0), (1146,2)]),
  (24890391680,[(3000,0), (147,0), (1149,2)])
]

theorem rem288_384 : remainderChunk 288 96 ≤ 1667834401824 :=
  batch_sound 288 data288 (RemFast.verifyBatchF_sound 288 data288 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData0288

section Pack_Z6970ExpandedRemainderData0384

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data384 : List RunRow := [
  (25075262520,[(3000,0), (143,0), (1152,2)]),
  (25260994140,[(3000,0), (139,0), (1155,2)]),
  (25447587996,[(3000,0), (135,0), (1158,2)]),
  (25635045540,[(3000,0), (131,0), (1161,2)]),
  (25823368220,[(3000,0), (127,0), (1164,2)]),
  (26012557480,[(3000,0), (123,0), (1167,2)]),
  (26202614760,[(3000,0), (119,0), (1170,2)]),
  (26393541496,[(3000,0), (115,0), (1173,2)]),
  (26585339120,[(3000,0), (111,0), (1176,2)]),
  (26778009060,[(3000,0), (107,0), (1179,2)]),
  (26971552740,[(3000,0), (103,0), (1182,2)]),
  (27165971580,[(3000,0), (99,0), (1185,2)]),
  (27361266996,[(3000,0), (95,0), (1188,2)]),
  (27557440400,[(3000,0), (91,0), (1191,2)]),
  (27754493200,[(3000,0), (87,0), (1194,2)]),
  (27952426800,[(3000,0), (83,0), (1197,2)]),
  (28151242600,[(3000,0), (79,0), (1200,2)]),
  (28350941996,[(3000,0), (75,0), (1203,2)]),
  (28551526380,[(3000,0), (71,0), (1206,2)]),
  (28752997140,[(3000,0), (67,0), (1209,2)]),
  (28955355660,[(3000,0), (63,0), (1212,2)]),
  (29158603320,[(3000,0), (59,0), (1215,2)]),
  (29362741496,[(3000,0), (55,0), (1218,2)]),
  (29567771560,[(3000,0), (51,0), (1221,2)]),
  (29773694880,[(3000,0), (47,0), (1224,2)]),
  (29980512820,[(3000,0), (43,0), (1227,2)]),
  (30188226740,[(3000,0), (39,0), (1230,2)]),
  (30396837996,[(3000,0), (35,0), (1233,2)]),
  (30606347940,[(3000,0), (31,0), (1236,2)]),
  (30816757920,[(3000,0), (27,0), (1239,2)]),
  (31028069280,[(3000,0), (23,0), (1242,2)]),
  (31240283360,[(3000,0), (19,0), (1245,2)]),
  (31453401496,[(3000,0), (15,0), (1248,2)]),
  (31667425020,[(3000,0), (11,0), (1251,2)]),
  (31882355260,[(3000,0), (7,0), (1254,2)]),
  (32098193540,[(3000,0), (3,0), (1257,2)]),
  (32314941180,[(2999,0), (1260,2)]),
  (32532599496,[(2995,0), (1263,2)]),
  (32751169800,[(2991,0), (1266,2)]),
  (32970653400,[(2987,0), (1269,2)]),
  (33191051600,[(2983,0), (1272,2)]),
  (33412365700,[(2979,0), (1275,2)]),
  (33634596996,[(2975,0), (1278,2)]),
  (33857746780,[(2971,0), (1281,2)]),
  (34081816340,[(2967,0), (1284,2)]),
  (34306806960,[(2963,0), (1287,2)]),
  (34532719920,[(2959,0), (1290,2)]),
  (34759556496,[(2955,0), (1293,2)]),
  (34987317960,[(2951,0), (1296,2)]),
  (35216005580,[(2947,0), (1299,2)]),
  (35445620620,[(2943,0), (1302,2)]),
  (35676164340,[(2939,0), (1305,2)]),
  (35907637996,[(2935,0), (1308,2)]),
  (36140042840,[(2931,0), (1311,2)]),
  (36373380120,[(2927,0), (1314,2)]),
  (36607651080,[(2923,0), (1317,2)]),
  (36842856960,[(2919,0), (1320,2)]),
  (37078998996,[(2915,0), (1323,2)]),
  (37316078420,[(2911,0), (1326,2)]),
  (37554096460,[(2907,0), (1329,2)]),
  (37793054340,[(2903,0), (1332,2)]),
  (38032953280,[(2899,0), (1335,2)]),
  (38273794496,[(2895,0), (1338,2)]),
  (38515579200,[(2891,0), (1341,2)]),
  (38758308600,[(2887,0), (1344,2)]),
  (39001983900,[(2883,0), (1347,2)]),
  (39246606300,[(2879,0), (1350,2)]),
  (39492176996,[(2875,0), (1353,2)]),
  (39738697180,[(2871,0), (1356,2)]),
  (39986168040,[(2867,0), (1359,2)]),
  (40234590760,[(2863,0), (1362,2)]),
  (40483966520,[(2859,0), (1365,2)]),
  (40734296496,[(2855,0), (1368,2)]),
  (40985581860,[(2851,0), (1371,2)]),
  (41237823780,[(2847,0), (1374,2)]),
  (41491023420,[(2843,0), (1377,2)]),
  (41745181940,[(2839,0), (1380,2)]),
  (42000300496,[(2835,0), (1383,2)]),
  (42256380240,[(2831,0), (1386,2)]),
  (42513422320,[(2827,0), (1389,2)]),
  (42771427880,[(2823,0), (1392,2)]),
  (43030398060,[(2819,0), (1395,2)]),
  (43290333996,[(2815,0), (1398,2)]),
  (43551236820,[(2811,0), (1401,2)]),
  (43813107660,[(2807,0), (1404,2)]),
  (44075947640,[(2803,0), (1407,2)]),
  (44339757880,[(2799,0), (1410,2)]),
  (44604539496,[(2795,0), (1413,2)]),
  (44870293600,[(2791,0), (1416,2)]),
  (45137021300,[(2787,0), (1419,2)]),
  (45404723700,[(2783,0), (1422,2)]),
  (45673401900,[(2779,0), (1425,2)]),
  (45943056996,[(2775,0), (1428,2)]),
  (46213690080,[(2771,0), (1431,2)]),
  (46485302240,[(2767,0), (1434,2)]),
  (46757894560,[(2763,0), (1437,2)])
]

theorem rem384_480 : remainderChunk 384 96 ≤ 3381936658464 :=
  batch_sound 384 data384 (RemFast.verifyBatchF_sound 384 data384 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData0384

section Pack_Z6970ExpandedRemainderData0480

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data480 : List RunRow := [
  (47031468120,[(2759,0), (1440,2)]),
  (47306023996,[(2755,0), (1443,2)]),
  (47581563260,[(2751,0), (1446,2)]),
  (47858086980,[(2747,0), (1449,2)]),
  (48135596220,[(2743,0), (1452,2)]),
  (48414092040,[(2739,0), (1455,2)]),
  (48693575496,[(2735,0), (1458,2)]),
  (48974047640,[(2731,0), (1461,2)]),
  (49255509520,[(2727,0), (1464,2)]),
  (49537962180,[(2723,0), (1467,2)]),
  (49821406660,[(2719,0), (1470,2)]),
  (50105843996,[(2715,0), (1473,2)]),
  (50391275220,[(2711,0), (1476,2)]),
  (50677701360,[(2707,0), (1479,2)]),
  (50965123440,[(2703,0), (1482,2)]),
  (51253542480,[(2699,0), (1485,2)]),
  (51542959496,[(2695,0), (1488,2)]),
  (51833375500,[(2691,0), (1491,2)]),
  (52124791500,[(2687,0), (1494,2)]),
  (52417208500,[(2683,0), (1497,2)]),
  (52710627500,[(2679,0), (1500,2)]),
  (53005046997,[(2676,0), (1502,2)]),
  (53300465489,[(2674,0), (1503,2)]),
  (53596881474,[(2671,0), (1505,2)]),
  (53894293451,[(2669,0), (1506,2)]),
  (54192699920,[(2667,0), (1507,2)]),
  (54492099381,[(2665,0), (1508,2)]),
  (54792490335,[(2663,0), (1509,2)]),
  (55093871281,[(2660,0), (1511,2)]),
  (55396240721,[(2658,0), (1512,2)]),
  (55699597159,[(2656,0), (1513,2)]),
  (56003939098,[(2654,0), (1514,2)]),
  (56309265042,[(2652,0), (1515,2)]),
  (56615573493,[(2649,0), (1517,2)]),
  (56922862950,[(2647,0), (1518,2)]),
  (57231131925,[(2645,0), (1519,2)]),
  (57540378924,[(2643,0), (1520,2)]),
  (57850602454,[(2641,0), (1521,2)]),
  (58161801023,[(2639,0), (1522,2)]),
  (58473973122,[(2636,0), (1524,2)]),
  (58787117270,[(2634,0), (1525,2)]),
  (59101231979,[(2632,0), (1526,2)]),
  (59416315759,[(2630,0), (1527,2)]),
  (59732367121,[(2628,0), (1528,2)]),
  (60049384564,[(2625,0), (1530,2)]),
  (60367366589,[(2623,0), (1531,2)]),
  (60686311726,[(2621,0), (1532,2)]),
  (61006218488,[(2619,0), (1533,2)]),
  (61327085389,[(2617,0), (1534,2)]),
  (61648910943,[(2615,0), (1535,2)]),
  (61971693621,[(2612,0), (1537,2)]),
  (62295431972,[(2610,0), (1538,2)]),
  (62620124516,[(2608,0), (1539,2)]),
  (62945769770,[(2606,0), (1540,2)]),
  (63272366251,[(2604,0), (1541,2)]),
  (63599912448,[(2601,0), (1543,2)]),
  (63928406867,[(2599,0), (1544,2)]),
  (64257848061,[(2597,0), (1545,2)]),
  (64588234550,[(2595,0), (1546,2)]),
  (64919564854,[(2593,0), (1547,2)]),
  (65251837494,[(2591,0), (1548,2)]),
  (65585050905,[(2588,0), (1550,2)]),
  (65919203685,[(2586,0), (1551,2)]),
  (66254294359,[(2584,0), (1552,2)]),
  (66590321450,[(2582,0), (1553,2)]),
  (66927283482,[(2580,0), (1554,2)]),
  (67265178923,[(2577,0), (1556,2)]),
  (67604006293,[(2575,0), (1557,2)]),
  (67943764170,[(2573,0), (1558,2)]),
  (68284451080,[(2571,0), (1559,2)]),
  (68626065550,[(2569,0), (1560,2)]),
  (68968606102,[(2566,0), (1562,2)]),
  (69312071134,[(2564,0), (1563,2)]),
  (69656459300,[(2562,0), (1564,2)]),
  (70001769129,[(2560,0), (1565,2)]),
  (70347999151,[(2558,0), (1566,2)]),
  (70695147897,[(2556,0), (1567,2)]),
  (71043213800,[(2553,0), (1569,2)]),
  (71392195409,[(2551,0), (1570,2)]),
  (71742091325,[(2549,0), (1571,2)]),
  (72092900081,[(2547,0), (1572,2)]),
  (72444620211,[(2545,0), (1573,2)]),
  (72797250227,[(2542,0), (1575,2)]),
  (73150788501,[(2540,0), (1576,2)]),
  (73505233740,[(2538,0), (1577,2)]),
  (73860584480,[(2536,0), (1578,2)]),
  (74216839258,[(2534,0), (1579,2)]),
  (74573996611,[(2532,0), (1580,2)]),
  (74932054923,[(2529,0), (1582,2)]),
  (75291012789,[(2527,0), (1583,2)]),
  (75650868831,[(2525,0), (1584,2)]),
  (76011621589,[(2523,0), (1585,2)]),
  (76373269603,[(2521,0), (1586,2)]),
  (76735811366,[(2518,0), (1588,2)]),
  (77099245231,[(2516,0), (1589,2)]),
  (77463569961,[(2514,0), (1590,2)])
]

theorem rem480_576 : remainderChunk 480 96 ≤ 5907337336121 :=
  batch_sound 480 data480 (RemFast.verifyBatchF_sound 480 data480 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData0480

section Pack_Z6970ExpandedRemainderData0576

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data576 : List RunRow := [
  (77828784099,[(2512,0), (1591,2)]),
  (78194886188,[(2510,0), (1592,2)]),
  (78561874772,[(2508,0), (1593,2)]),
  (78929748168,[(2505,0), (1595,2)]),
  (79298505040,[(2503,0), (1596,2)]),
  (79668144026,[(2501,0), (1597,2)]),
  (80038663672,[(2499,0), (1598,2)]),
  (80410062525,[(2497,0), (1599,2)]),
  (80782339046,[(2494,0), (1601,2)]),
  (81155491582,[(2492,0), (1602,2)]),
  (81529518952,[(2490,0), (1603,2)]),
  (81904419705,[(2488,0), (1604,2)]),
  (82280192391,[(2486,0), (1605,2)]),
  (82656835561,[(2484,0), (1606,2)]),
  (83034344962,[(2481,0), (1608,2)]),
  (83412709438,[(2479,0), (1609,2)]),
  (83791917740,[(2477,0), (1610,2)]),
  (84171958551,[(2475,0), (1611,2)]),
  (84552820579,[(2473,0), (1612,2)]),
  (84934492556,[(2471,0), (1613,2)]),
  (85316962873,[(2468,0), (1615,2)]),
  (85700220666,[(2466,0), (1616,2)]),
  (86084254765,[(2464,0), (1617,2)]),
  (86469054005,[(2462,0), (1618,2)]),
  (86854607245,[(2460,0), (1619,2)]),
  (87240903369,[(2458,0), (1620,2)]),
  (87627931286,[(2456,0), (1621,2)]),
  (88015679929,[(2454,0), (1622,2)]),
  (88404138256,[(2452,0), (1623,2)]),
  (88793295250,[(2450,0), (1624,2)]),
  (89183139918,[(2448,0), (1625,2)]),
  (89573661292,[(2446,0), (1626,2)]),
  (89964848429,[(2444,0), (1627,2)]),
  (90356690410,[(2442,0), (1628,2)]),
  (90749176341,[(2440,0), (1629,2)]),
  (91142295353,[(2438,0), (1630,2)]),
  (91536036601,[(2436,0), (1631,2)]),
  (91930389265,[(2434,0), (1632,2)]),
  (92325342550,[(2432,0), (1633,2)]),
  (92720885685,[(2430,0), (1634,2)]),
  (93117007924,[(2428,0), (1635,2)]),
  (93513698546,[(2426,0), (1636,2)]),
  (93910946854,[(2424,0), (1637,2)]),
  (94308741704,[(2423,0), (1637,2)]),
  (94707072567,[(2421,0), (1638,2)]),
  (95105929078,[(2419,0), (1639,2)]),
  (95505300635,[(2417,0), (1640,2)]),
  (95905176661,[(2415,0), (1641,2)]),
  (96305545527,[(2414,0), (1641,2)]),
  (96706397593,[(2412,0), (1642,2)]),
  (97107722431,[(2410,0), (1643,2)]),
  (97509509138,[(2409,0), (1643,2)]),
  (97911746560,[(2407,0), (1644,2)]),
  (98314425258,[(2405,0), (1645,2)]),
  (98717534490,[(2404,0), (1645,2)]),
  (99121062689,[(2402,0), (1646,2)]),
  (99525000868,[(2400,0), (1647,2)]),
  (99929337804,[(2399,0), (1647,2)]),
  (100334062774,[(2397,0), (1648,2)]),
  (100739166629,[(2395,0), (1649,2)]),
  (101144636944,[(2394,0), (1649,2)]),
  (101550465252,[(2392,0), (1650,2)]),
  (101956640080,[(2391,0), (1650,2)]),
  (102363151415,[(2389,0), (1651,2)]),
  (102769989181,[(2388,0), (1651,2)]),
  (103177142274,[(2386,0), (1652,2)]),
  (103584601541,[(2385,0), (1652,2)]),
  (103992355281,[(2383,0), (1653,2)]),
  (104400394751,[(2382,0), (1653,2)]),
  (104808708185,[(2380,0), (1654,2)]),
  (105217286698,[(2379,0), (1654,2)]),
  (105626119030,[(2377,0), (1655,2)]),
  (106035195565,[(2376,0), (1655,2)]),
  (106444506157,[(2374,0), (1656,2)]),
  (106854039831,[(2373,0), (1656,2)]),
  (107263788203,[(2371,0), (1657,2)]),
  (107673738272,[(2370,0), (1657,2)]),
  (108083882843,[(2369,0), (1657,2)]),
  (108494209959,[(2367,0), (1658,2)]),
  (108904710037,[(2366,0), (1658,2)]),
  (109315374240,[(2365,0), (1658,2)]),
  (109726189443,[(2363,0), (1659,2)]),
  (110137148566,[(2362,0), (1659,2)]),
  (110548240864,[(2360,0), (1660,2)]),
  (110959454709,[(2359,0), (1660,2)]),
  (111370782358,[(2358,0), (1660,2)]),
  (111782212906,[(2356,0), (1661,2)]),
  (112193735195,[(2355,0), (1661,2)]),
  (112605341296,[(2354,0), (1661,2)]),
  (113017020764,[(2352,0), (1662,2)]),
  (113428761724,[(2351,0), (1662,2)]),
  (113840556648,[(2350,0), (1662,2)]),
  (114252395629,[(2349,0), (1662,2)]),
  (114664266504,[(2347,0), (1663,2)]),
  (115076161067,[(2346,0), (1663,2)]),
  (115488070030,[(2345,0), (1663,2)])
]

theorem rem576_672 : remainderChunk 576 96 ≤ 9244173882213 :=
  batch_sound 576 data576 (RemFast.verifyBatchF_sound 576 data576 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData0576

section Pack_Z6970ExpandedRemainderData0672

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data672 : List RunRow := [
  (115899983127,[(2343,0), (1664,2)]),
  (116311888590,[(2342,0), (1664,2)]),
  (116723778940,[(2341,0), (1664,2)]),
  (117135644380,[(2340,0), (1664,2)]),
  (117547474639,[(2338,0), (1665,2)]),
  (117959258226,[(2337,0), (1665,2)]),
  (118370987581,[(2336,0), (1665,2)]),
  (118782652969,[(2335,0), (1665,2)]),
  (119194244671,[(2334,0), (1665,2)]),
  (119605753182,[(2332,0), (1666,2)]),
  (120017170457,[(2331,0), (1666,2)]),
  (120428489622,[(2330,0), (1666,2)]),
  (120839701016,[(2329,0), (1666,2)]),
  (121250797323,[(2328,0), (1666,2)]),
  (121661766443,[(2326,0), (1667,2)]),
  (122072603491,[(2325,0), (1667,2)]),
  (122483298909,[(2324,0), (1667,2)]),
  (122893845434,[(2323,0), (1667,2)]),
  (123304233493,[(2322,0), (1667,2)]),
  (123714454468,[(2320,0), (1668,2)]),
  (124124499155,[(2319,0), (1668,2)]),
  (124534361369,[(2318,0), (1668,2)]),
  (124944031595,[(2317,0), (1668,2)]),
  (125353502651,[(2316,0), (1668,2)]),
  (125762765051,[(2315,0), (1668,2)]),
  (126171810567,[(2313,0), (1669,2)]),
  (126580629570,[(2312,0), (1669,2)]),
  (126989216160,[(2311,0), (1669,2)]),
  (127397560910,[(2310,0), (1669,2)]),
  (127805656718,[(2309,0), (1669,2)]),
  (128213494186,[(2308,0), (1669,2)]),
  (128621066239,[(2307,0), (1669,2)]),
  (129028362437,[(2305,0), (1670,2)]),
  (129435375664,[(2304,0), (1670,2)]),
  (129842097704,[(2303,0), (1670,2)]),
  (130248521536,[(2302,0), (1670,2)]),
  (130654637849,[(2301,0), (1670,2)]),
  (131060439649,[(2300,0), (1670,2)]),
  (131465917654,[(2299,0), (1670,2)]),
  (131871064897,[(2298,0), (1670,2)]),
  (132275871284,[(2296,0), (1671,2)]),
  (132680329462,[(2295,0), (1671,2)]),
  (133084431448,[(2294,0), (1671,2)]),
  (133488170328,[(2293,0), (1671,2)]),
  (133891536908,[(2292,0), (1671,2)]),
  (134294524301,[(2291,0), (1671,2)]),
  (134697123342,[(2290,0), (1671,2)]),
  (135099327171,[(2289,0), (1671,2)]),
  (135501126652,[(2288,0), (1671,2)]),
  (135902514952,[(2287,0), (1671,2)]),
  (136303481235,[(2285,0), (1672,2)]),
  (136704020173,[(2284,0), (1672,2)]),
  (137104122927,[(2283,0), (1672,2)]),
  (137503782718,[(2282,0), (1672,2)]),
  (137902990497,[(2281,0), (1672,2)]),
  (138301739512,[(2280,0), (1672,2)]),
  (138700020743,[(2279,0), (1672,2)]),
  (139097827465,[(2278,0), (1672,2)]),
  (139495150687,[(2277,0), (1672,2)]),
  (139891983711,[(2276,0), (1672,2)]),
  (140288317575,[(2275,0), (1672,2)]),
  (140684144847,[(2273,0), (1673,2)]),
  (141079456270,[(2272,0), (1673,2)]),
  (141474246274,[(2271,0), (1673,2)]),
  (141868505956,[(2270,0), (1673,2)]),
  (142262228698,[(2269,0), (1673,2)]),
  (142655405626,[(2268,0), (1673,2)]),
  (143048030149,[(2267,0), (1673,2)]),
  (143440093422,[(2266,0), (1673,2)]),
  (143831588881,[(2265,0), (1673,2)]),
  (144222507710,[(2264,0), (1673,2)]),
  (144612843372,[(2263,0), (1673,2)]),
  (145002587080,[(2262,0), (1673,2)]),
  (145391732324,[(2261,0), (1673,2)]),
  (145780270346,[(2260,0), (1673,2)]),
  (146168194269,[(2258,0), (1674,2)]),
  (146555494445,[(2257,0), (1674,2)]),
  (146942165722,[(2256,0), (1674,2)]),
  (147328199400,[(2255,0), (1674,2)]),
  (147713589050,[(2254,0), (1674,2)]),
  (148098326001,[(2253,0), (1674,2)]),
  (148482403851,[(2252,0), (1674,2)]),
  (148865813958,[(2251,0), (1674,2)]),
  (149248549947,[(2250,0), (1674,2)]),
  (149630603205,[(2249,0), (1674,2)]),
  (150011967384,[(2248,0), (1674,2)]),
  (150392633900,[(2247,0), (1674,2)]),
  (150772596432,[(2246,0), (1674,2)]),
  (151151846425,[(2245,0), (1674,2)]),
  (151530377585,[(2244,0), (1674,2)]),
  (151908181386,[(2243,0), (1674,2)]),
  (152285251561,[(2242,0), (1674,2)]),
  (152661579613,[(2241,0), (1674,2)]),
  (153037159253,[(2239,0), (1675,2)]),
  (153411980555,[(2238,0), (1675,2)]),
  (153786038805,[(2237,0), (1675,2)])
]

theorem rem672_768 : remainderChunk 672 96 ≤ 12973848025315 :=
  batch_sound 672 data672 (RemFast.verifyBatchF_sound 672 data672 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData0672

section Pack_Z6970ExpandedRemainderData0768

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data768 : List RunRow := [
  (154159325565,[(2236,0), (1675,2)]),
  (154531834648,[(2235,0), (1675,2)]),
  (154903557645,[(2234,0), (1675,2)]),
  (155274488396,[(2233,0), (1675,2)]),
  (155644618521,[(2232,0), (1675,2)]),
  (156013941887,[(2231,0), (1675,2)]),
  (156382450143,[(2230,0), (1675,2)]),
  (156750137183,[(2229,0), (1675,2)]),
  (157116994685,[(2228,0), (1675,2)]),
  (157483016570,[(2227,0), (1675,2)]),
  (157848194545,[(2226,0), (1675,2)]),
  (158212522558,[(2225,0), (1675,2)]),
  (158575992345,[(2224,0), (1675,2)]),
  (158938597881,[(2223,0), (1675,2)]),
  (159300330931,[(2222,0), (1675,2)]),
  (159661185497,[(2221,0), (1675,2)]),
  (160021153373,[(2220,0), (1675,2)]),
  (160380228588,[(2219,0), (1675,2)]),
  (160738402965,[(2218,0), (1675,2)]),
  (161095670560,[(2217,0), (1675,2)]),
  (161452023225,[(2216,0), (1675,2)]),
  (161807455043,[(2215,0), (1675,2)]),
  (162161957290,[(2213,0), (1676,2)]),
  (162515523892,[(2212,0), (1676,2)]),
  (162868147542,[(2211,0), (1676,2)]),
  (163219822377,[(2210,0), (1676,2)]),
  (163570540336,[(2209,0), (1676,2)]),
  (163920295583,[(2208,0), (1676,2)]),
  (164269080086,[(2207,0), (1676,2)]),
  (164616888036,[(2206,0), (1676,2)]),
  (164963711430,[(2205,0), (1676,2)]),
  (165309544486,[(2204,0), (1676,2)]),
  (165654379230,[(2203,0), (1676,2)]),
  (165998209907,[(2202,0), (1676,2)]),
  (166341028572,[(2201,0), (1676,2)]),
  (166682829497,[(2200,0), (1676,2)]),
  (167023604766,[(2199,0), (1676,2)]),
  (167363348678,[(2198,0), (1676,2)]),
  (167702053346,[(2197,0), (1676,2)]),
  (168039713096,[(2196,0), (1676,2)]),
  (168376320070,[(2195,0), (1676,2)]),
  (168711868621,[(2194,0), (1676,2)]),
  (169046350920,[(2193,0), (1676,2)]),
  (169379761347,[(2192,0), (1676,2)]),
  (169712092102,[(2191,0), (1676,2)]),
  (170043337592,[(2190,0), (1676,2)]),
  (170373490046,[(2189,0), (1676,2)]),
  (170702543898,[(2188,0), (1676,2)]),
  (171030491406,[(2187,0), (1676,2)]),
  (171357327031,[(2186,0), (1676,2)]),
  (171683043060,[(2185,0), (1676,2)]),
  (172007633981,[(2184,0), (1676,2)]),
  (172331092110,[(2183,0), (1676,2)]),
  (172653411962,[(2182,0), (1676,2)]),
  (172974585882,[(2181,0), (1676,2)]),
  (173294608412,[(2180,0), (1676,2)]),
  (173613471926,[(2179,0), (1676,2)]),
  (173931170993,[(2178,0), (1676,2)]),
  (174247697449,[(2176,0), (1677,2)]),
  (174563045817,[(2175,0), (1677,2)]),
  (174877209165,[(2174,0), (1677,2)]),
  (175190182115,[(2173,0), (1677,2)]),
  (175501957129,[(2172,0), (1677,2)]),
  (175812528856,[(2171,0), (1677,2)]),
  (176121889787,[(2170,0), (1677,2)]),
  (176430034598,[(2169,0), (1677,2)]),
  (176736955809,[(2168,0), (1677,2)]),
  (177042648123,[(2167,0), (1677,2)]),
  (177347104089,[(2166,0), (1677,2)]),
  (177650318437,[(2165,0), (1677,2)]),
  (177952283745,[(2164,0), (1677,2)]),
  (178252994770,[(2163,0), (1677,2)]),
  (178552444115,[(2162,0), (1677,2)]),
  (178850633039,[(2161,0), (1677,2)]),
  (179147562801,[(2160,0), (1677,2)]),
  (179443236819,[(2159,0), (1677,2)]),
  (179737656349,[(2158,0), (1677,2)]),
  (180030824804,[(2157,0), (1677,2)]),
  (180322743437,[(2156,0), (1677,2)]),
  (180613415656,[(2155,0), (1677,2)]),
  (180902842711,[(2154,0), (1677,2)]),
  (181191028005,[(2153,0), (1677,2)]),
  (181477972785,[(2152,0), (1677,2)]),
  (181763680449,[(2151,0), (1677,2)]),
  (182048152241,[(2150,0), (1677,2)]),
  (182331391554,[(2149,0), (1677,2)]),
  (182613399629,[(2148,0), (1677,2)]),
  (182894179854,[(2147,0), (1677,2)]),
  (183173733467,[(2146,0), (1677,2)]),
  (183452063851,[(2145,0), (1677,2)]),
  (183729172241,[(2144,0), (1677,2)]),
  (184005062015,[(2143,0), (1677,2)]),
  (184279734405,[(2142,0), (1677,2)]),
  (184553192784,[(2141,0), (1677,2)]),
  (184825438381,[(2140,0), (1677,2)]),
  (185096474564,[(2139,0), (1677,2)])
]

theorem rem768_864 : remainderChunk 768 96 ≤ 16362498288108 :=
  batch_sound 768 data768 (RemFast.verifyBatchF_sound 768 data768 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData0768

section Pack_Z6970ExpandedRemainderData0864

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data864 : List RunRow := [
  (185366302559,[(2138,0), (1677,2)]),
  (185634925729,[(2137,0), (1677,2)]),
  (185902345297,[(2136,0), (1677,2)]),
  (186168564621,[(2135,0), (1677,2)]),
  (186433584921,[(2134,0), (1677,2)]),
  (186697409550,[(2133,0), (1677,2)]),
  (186960039725,[(2132,0), (1677,2)]),
  (187221478794,[(2131,0), (1677,2)]),
  (187481727971,[(2130,0), (1677,2)]),
  (187740790599,[(2129,0), (1677,2)]),
  (187998667889,[(2128,0), (1677,2)]),
  (188255363179,[(2127,0), (1677,2)]),
  (188510877677,[(2126,0), (1677,2)]),
  (188765214716,[(2125,0), (1677,2)]),
  (189018375501,[(2124,0), (1677,2)]),
  (189270363360,[(2123,0), (1677,2)]),
  (189521179495,[(2122,0), (1677,2)]),
  (189770827229,[(2121,0), (1677,2)]),
  (190019307761,[(2120,0), (1677,2)]),
  (190266624409,[(2119,0), (1677,2)]),
  (190512778369,[(2118,0), (1677,2)]),
  (190757772954,[(2117,0), (1677,2)]),
  (191001609357,[(2116,0), (1677,2)]),
  (191244290886,[(2115,0), (1677,2)]),
  (191485818731,[(2114,0), (1677,2)]),
  (191726196195,[(2113,0), (1677,2)]),
  (191965424465,[(2112,0), (1677,2)]),
  (192203506839,[(2111,0), (1677,2)]),
  (192440443974,[(2109,0), (1678,2)]),
  (192676239430,[(2108,0), (1678,2)]),
  (192910894649,[(2107,0), (1678,2)]),
  (193144412919,[(2106,0), (1678,2)]),
  (193376795418,[(2105,0), (1678,2)]),
  (193608045429,[(2104,0), (1678,2)]),
  (193838164127,[(2103,0), (1678,2)]),
  (194067154790,[(2102,0), (1678,2)]),
  (194295018590,[(2101,0), (1678,2)]),
  (194521758800,[(2100,0), (1678,2)]),
  (194747376589,[(2099,0), (1678,2)]),
  (194971875225,[(2098,0), (1678,2)]),
  (195195255874,[(2097,0), (1678,2)]),
  (195417521799,[(2096,0), (1678,2)]),
  (195638674163,[(2095,0), (1678,2)]),
  (195858716224,[(2094,0), (1678,2)]),
  (196077649142,[(2093,0), (1678,2)]),
  (196295476170,[(2092,0), (1678,2)]),
  (196512198465,[(2091,0), (1678,2)]),
  (196727819275,[(2090,0), (1678,2)]),
  (196942339754,[(2089,0), (1678,2)]),
  (197155763145,[(2088,0), (1678,2)]),
  (197368090599,[(2087,0), (1678,2)]),
  (197579325354,[(2086,0), (1678,2)]),
  (197789468558,[(2085,0), (1678,2)]),
  (197998523444,[(2084,0), (1678,2)]),
  (198206491157,[(2083,0), (1678,2)]),
  (198413374925,[(2082,0), (1678,2)]),
  (198619175890,[(2081,0), (1678,2)]),
  (198823897275,[(2080,0), (1678,2)]),
  (199027540219,[(2079,0), (1678,2)]),
  (199230107940,[(2078,0), (1678,2)]),
  (199431601574,[(2077,0), (1678,2)]),
  (199632024334,[(2076,0), (1678,2)]),
  (199831377353,[(2075,0), (1678,2)]),
  (200029663839,[(2074,0), (1678,2)]),
  (200226884922,[(2073,0), (1678,2)]),
  (200423043805,[(2072,0), (1678,2)]),
  (200618141615,[(2071,0), (1678,2)]),
  (200812181550,[(2070,0), (1678,2)]),
  (201005164734,[(2069,0), (1678,2)]),
  (201197094360,[(2068,0), (1678,2)]),
  (201387971549,[(2067,0), (1678,2)]),
  (201577799489,[(2066,0), (1678,2)]),
  (201766579298,[(2065,0), (1678,2)]),
  (201954314159,[(2064,0), (1678,2)]),
  (202141005187,[(2063,0), (1678,2)]),
  (202326655560,[(2062,0), (1678,2)]),
  (202511266390,[(2061,0), (1678,2)]),
  (202694840850,[(2060,0), (1678,2)]),
  (202877380049,[(2059,0), (1678,2)]),
  (203058887155,[(2058,0), (1678,2)]),
  (203239363274,[(2057,0), (1678,2)]),
  (203418811569,[(2056,0), (1678,2)]),
  (203597233143,[(2055,0), (1678,2)]),
  (203774631154,[(2054,0), (1678,2)]),
  (203951006702,[(2053,0), (1678,2)]),
  (204126362940,[(2052,0), (1678,2)]),
  (204300700965,[(2051,0), (1678,2)]),
  (204474023925,[(2050,0), (1678,2)]),
  (204646332914,[(2049,0), (1678,2)]),
  (204817631075,[(2048,0), (1678,2)]),
  (204987919499,[(2047,0), (1678,2)]),
  (205157201324,[(2046,0), (1678,2)]),
  (205325477638,[(2045,0), (1678,2)]),
  (205492751574,[(2044,0), (1678,2)]),
  (205659024217,[(2043,0), (1678,2)]),
  (205824298695,[(2042,0), (1678,2)])
]

theorem rem864_960 : remainderChunk 864 96 ≤ 18855673606470 :=
  batch_sound 864 data864 (RemFast.verifyBatchF_sound 864 data864 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData0864

section Pack_Z6970ExpandedRemainderData0960

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data960 : List RunRow := [
  (205988576090,[(2041,0), (1678,2)]),
  (206151859525,[(2040,0), (1678,2)]),
  (206314150079,[(2039,0), (1678,2)]),
  (206475450870,[(2038,0), (1678,2)]),
  (206635762974,[(2037,0), (1678,2)]),
  (206795089504,[(2036,0), (1678,2)]),
  (206953431533,[(2035,0), (1678,2)]),
  (207110792169,[(2034,0), (1678,2)]),
  (207267172482,[(2033,0), (1678,2)]),
  (207422575575,[(2032,0), (1678,2)]),
  (207577002515,[(2031,0), (1678,2)]),
  (207730456400,[(2030,0), (1678,2)]),
  (207882938294,[(2029,0), (1678,2)]),
  (208034451290,[(2028,0), (1678,2)]),
  (208184996449,[(2027,0), (1678,2)]),
  (208334576859,[(2026,0), (1678,2)]),
  (208483193578,[(2025,0), (1678,2)]),
  (208630849689,[(2024,0), (1678,2)]),
  (208777546247,[(2023,0), (1678,2)]),
  (208923286330,[(2022,0), (1678,2)]),
  (209068070990,[(2021,0), (1678,2)]),
  (209211903300,[(2020,0), (1678,2)]),
  (209354784309,[(2019,0), (1678,2)]),
  (209496717085,[(2018,0), (1678,2)]),
  (209637702674,[(2017,0), (1678,2)]),
  (209777744139,[(2016,0), (1678,2)]),
  (209916842523,[(2015,0), (1678,2)]),
  (210055000884,[(2014,0), (1678,2)]),
  (210192220262,[(2013,0), (1678,2)]),
  (210328503710,[(2012,0), (1678,2)]),
  (210463852265,[(2011,0), (1678,2)]),
  (210598268975,[(2010,0), (1678,2)]),
  (210731754874,[(2009,0), (1678,2)]),
  (210864313005,[(2008,0), (1678,2)]),
  (210995944399,[(2007,0), (1678,2)]),
  (211126652094,[(2006,0), (1678,2)]),
  (211256437118,[(2005,0), (1678,2)]),
  (211385302504,[(2004,0), (1678,2)]),
  (211513249277,[(2003,0), (1678,2)]),
  (211640280465,[(2002,0), (1678,2)]),
  (211766397090,[(2001,0), (1678,2)]),
  (211891602175,[(2000,0), (1678,2)]),
  (212015896739,[(1999,0), (1678,2)]),
  (212139283800,[(1998,0), (1678,2)]),
  (212261764374,[(1997,0), (1678,2)]),
  (212383341474,[(1996,0), (1678,2)]),
  (212504016113,[(1995,0), (1678,2)]),
  (212623791299,[(1994,0), (1678,2)]),
  (212742668042,[(1993,0), (1678,2)]),
  (212860649345,[(1992,0), (1678,2)]),
  (212977736215,[(1991,0), (1678,2)]),
  (213093931650,[(1990,0), (1678,2)]),
  (213209236654,[(1989,0), (1678,2)]),
  (213323654220,[(1988,0), (1678,2)]),
  (213437185349,[(1987,0), (1678,2)]),
  (213549833029,[(1986,0), (1678,2)]),
  (213661598258,[(1985,0), (1678,2)]),
  (213772484019,[(1984,0), (1678,2)]),
  (213882491307,[(1983,0), (1678,2)]),
  (213991623100,[(1982,0), (1678,2)]),
  (214099880390,[(1981,0), (1678,2)]),
  (214207266150,[(1980,0), (1678,2)]),
  (214313781369,[(1979,0), (1678,2)]),
  (214419429015,[(1978,0), (1678,2)]),
  (214524210074,[(1977,0), (1678,2)]),
  (214628127509,[(1976,0), (1678,2)]),
  (214731182303,[(1975,0), (1678,2)]),
  (214833377414,[(1974,0), (1678,2)]),
  (214934713822,[(1973,0), (1678,2)]),
  (215035194480,[(1972,0), (1678,2)]),
  (215134820365,[(1971,0), (1678,2)]),
  (215233594425,[(1970,0), (1678,2)]),
  (215331517634,[(1969,0), (1678,2)]),
  (215428592935,[(1968,0), (1678,2)]),
  (215524821299,[(1967,0), (1678,2)]),
  (215620205664,[(1966,0), (1678,2)]),
  (215714746998,[(1965,0), (1678,2)]),
  (215808448234,[(1964,0), (1678,2)]),
  (215901310337,[(1963,0), (1678,2)]),
  (215993336235,[(1962,0), (1678,2)]),
  (216084526890,[(1961,0), (1678,2)]),
  (216174885225,[(1960,0), (1678,2)]),
  (216264412199,[(1959,0), (1678,2)]),
  (216353110730,[(1958,0), (1678,2)]),
  (216440981774,[(1957,0), (1678,2)]),
  (216528028244,[(1956,0), (1678,2)]),
  (216614251093,[(1955,0), (1678,2)]),
  (216699653229,[(1954,0), (1678,2)]),
  (216784235602,[(1953,0), (1678,2)]),
  (216868001115,[(1952,0), (1678,2)]),
  (216950950715,[(1951,0), (1678,2)]),
  (217033087300,[(1950,0), (1678,2)]),
  (217114411814,[(1949,0), (1678,2)]),
  (217194927150,[(1948,0), (1678,2)]),
  (217274634249,[(1947,0), (1678,2)]),
  (217353535999,[(1946,0), (1678,2)])
]

theorem rem960_1056 : remainderChunk 960 96 ≤ 20384531077536 :=
  batch_sound 960 data960 (RemFast.verifyBatchF_sound 960 data960 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData0960

section Pack_Z6970ExpandedRemainderData1056

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data1056 : List RunRow := [
  (217431633338,[(1945,0), (1678,2)]),
  (217508929149,[(1944,0), (1678,2)]),
  (217585424367,[(1943,0), (1678,2)]),
  (217661121870,[(1942,0), (1678,2)]),
  (217736022590,[(1941,0), (1678,2)]),
  (217810129400,[(1940,0), (1678,2)]),
  (217883443229,[(1939,0), (1678,2)]),
  (217955966945,[(1938,0), (1678,2)]),
  (218027701474,[(1937,0), (1678,2)]),
  (218098649679,[(1936,0), (1678,2)]),
  (218168812483,[(1935,0), (1678,2)]),
  (218238192744,[(1934,0), (1678,2)]),
  (218306791382,[(1933,0), (1678,2)]),
  (218374611250,[(1932,0), (1678,2)]),
  (218441653265,[(1931,0), (1678,2)]),
  (218507920275,[(1930,0), (1678,2)]),
  (218573413194,[(1929,0), (1678,2)]),
  (218638134865,[(1928,0), (1678,2)]),
  (218702086199,[(1927,0), (1678,2)]),
  (218765270034,[(1926,0), (1678,2)]),
  (218827687278,[(1925,0), (1678,2)]),
  (218889340764,[(1924,0), (1678,2)]),
  (218950231397,[(1923,0), (1678,2)]),
  (219010362005,[(1922,0), (1678,2)]),
  (219069733490,[(1921,0), (1678,2)]),
  (219128348675,[(1920,0), (1678,2)]),
  (219186208459,[(1919,0), (1678,2)]),
  (219243315660,[(1918,0), (1678,2)]),
  (219299671174,[(1917,0), (1678,2)]),
  (219355277814,[(1916,0), (1678,2)]),
  (219410136473,[(1915,0), (1678,2)]),
  (219464249959,[(1914,0), (1678,2)]),
  (219517619162,[(1913,0), (1678,2)]),
  (219570246885,[(1912,0), (1678,2)]),
  (219622134015,[(1911,0), (1678,2)]),
  (219673283350,[(1910,0), (1678,2)]),
  (219723695774,[(1909,0), (1678,2)]),
  (219773374080,[(1908,0), (1678,2)]),
  (219822319149,[(1907,0), (1678,2)]),
  (219870533769,[(1906,0), (1678,2)]),
  (219918018818,[(1905,0), (1678,2)]),
  (219964777079,[(1904,0), (1678,2)]),
  (220010809427,[(1903,0), (1678,2)]),
  (220056118640,[(1902,0), (1678,2)]),
  (220100705590,[(1901,0), (1678,2)]),
  (220144573050,[(1900,0), (1678,2)]),
  (220187721889,[(1899,0), (1678,2)]),
  (220230154875,[(1898,0), (1678,2)]),
  (220271872874,[(1897,0), (1678,2)]),
  (220312878649,[(1896,0), (1678,2)]),
  (220353173063,[(1895,0), (1678,2)]),
  (220392758874,[(1894,0), (1678,2)]),
  (220431636942,[(1893,0), (1678,2)]),
  (220469810020,[(1892,0), (1678,2)]),
  (220507278965,[(1891,0), (1678,2)]),
  (220544046525,[(1890,0), (1678,2)]),
  (220580113554,[(1889,0), (1678,2)]),
  (220615482795,[(1888,0), (1678,2)]),
  (220650155099,[(1887,0), (1678,2)]),
  (220684133204,[(1886,0), (1678,2)]),
  (220717417958,[(1885,0), (1678,2)]),
  (220750012094,[(1884,0), (1678,2)]),
  (220781916457,[(1883,0), (1678,2)]),
  (220813133775,[(1882,0), (1678,2)]),
  (220843664890,[(1881,0), (1678,2)]),
  (220873512525,[(1880,0), (1678,2)]),
  (220902677519,[(1879,0), (1678,2)]),
  (220931162590,[(1878,0), (1678,2)]),
  (220958968574,[(1877,0), (1678,2)]),
  (220986098184,[(1876,0), (1678,2)]),
  (221012552253,[(1875,0), (1678,2)]),
  (221038333489,[(1874,0), (1678,2)]),
  (221063442722,[(1873,0), (1678,2)]),
  (221087882655,[(1872,0), (1678,2)]),
  (221111654115,[(1871,0), (1678,2)]),
  (221134759800,[(1870,0), (1678,2)]),
  (221157200485,[(1868,0), (1679,2)]),
  (221178978687,[(1867,0), (1679,2)]),
  (221200095453,[(1866,0), (1679,2)]),
  (221220553470,[(1865,0), (1679,2)]),
  (221240353557,[(1864,0), (1679,2)]),
  (221259498396,[(1863,0), (1679,2)]),
  (221277988803,[(1862,0), (1679,2)]),
  (221295827455,[(1861,0), (1679,2)]),
  (221313015165,[(1860,0), (1679,2)]),
  (221329554605,[(1859,0), (1679,2)]),
  (221345446585,[(1858,0), (1679,2)]),
  (221360693772,[(1857,0), (1679,2)]),
  (221375296973,[(1856,0), (1679,2)]),
  (221389258850,[(1855,0), (1679,2)]),
  (221402580207,[(1854,0), (1679,2)]),
  (221415263701,[(1853,0), (1679,2)]),
  (221427310133,[(1852,0), (1679,2)]),
  (221438722155,[(1851,0), (1679,2)]),
  (221449500565,[(1850,0), (1679,2)]),
  (221459648010,[(1849,0), (1679,2)])
]

theorem rem1056_1152 : remainderChunk 1056 96 ≤ 21117793873623 :=
  batch_sound 1056 data1056 (RemFast.verifyBatchF_sound 1056 data1056 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData1056

section Pack_Z6970ExpandedRemainderData1152

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data1152 : List RunRow := [
  (221469165285,[(1848,0), (1679,2)]),
  (221478055032,[(1847,0), (1679,2)]),
  (221486318043,[(1846,0), (1679,2)]),
  (221493956955,[(1845,0), (1679,2)]),
  (221500972557,[(1844,0), (1679,2)]),
  (221507367481,[(1843,0), (1679,2)]),
  (221513142513,[(1842,0), (1679,2)]),
  (221518300280,[(1841,0), (1679,2)]),
  (221522841565,[(1840,0), (1679,2)]),
  (221526768990,[(1839,0), (1679,2)]),
  (221530083335,[(1838,0), (1679,2)]),
  (221532787217,[(1837,0), (1679,2)]),
  (221534881413,[(1836,0), (1679,2)]),
  (221536368535,[(1835,0), (1679,2)]),
  (221537249357,[(1834,0), (1679,2)]),
  (221537526486,[(1833,0), (1679,2)]),
  (221537200693,[(1832,0), (1679,2)]),
  (221536274580,[(1831,0), (1679,2)]),
  (221534748915,[(1830,0), (1679,2)]),
  (221532626295,[(1829,0), (1679,2)]),
  (221529907485,[(1828,0), (1679,2)]),
  (221526595077,[(1827,0), (1679,2)]),
  (221522689833,[(1826,0), (1679,2)]),
  (221518194340,[(1825,0), (1679,2)]),
  (221513109357,[(1824,0), (1679,2)]),
  (221507437466,[(1823,0), (1679,2)]),
  (221501179423,[(1822,0), (1679,2)]),
  (221494337805,[(1821,0), (1679,2)]),
  (221486913365,[(1820,0), (1679,2)]),
  (221478908675,[(1819,0), (1679,2)]),
  (221470324485,[(1818,0), (1679,2)]),
  (221461163362,[(1817,0), (1679,2)]),
  (221451426053,[(1816,0), (1679,2)]),
  (221441115120,[(1815,0), (1679,2)]),
  (221430231307,[(1814,0), (1679,2)]),
  (221418777171,[(1813,0), (1679,2)]),
  (221406753453,[(1812,0), (1679,2)]),
  (221394162705,[(1811,0), (1679,2)]),
  (221381005665,[(1810,0), (1679,2)]),
  (221367284880,[(1809,0), (1679,2)]),
  (221353001085,[(1808,0), (1679,2)]),
  (221338156822,[(1807,0), (1679,2)]),
  (221322752823,[(1806,0), (1679,2)]),
  (221306791625,[(1805,0), (1679,2)]),
  (221290273957,[(1804,0), (1679,2)]),
  (221273202351,[(1803,0), (1679,2)]),
  (221255577533,[(1802,0), (1679,2)]),
  (221237402030,[(1801,0), (1679,2)]),
  (221218676565,[(1800,0), (1679,2)]),
  (221199403660,[(1799,0), (1679,2)]),
  (221179584035,[(1798,0), (1679,2)]),
  (221159220207,[(1797,0), (1679,2)]),
  (221138312893,[(1796,0), (1679,2)]),
  (221116864605,[(1795,0), (1679,2)]),
  (221094876057,[(1794,0), (1679,2)]),
  (221072349756,[(1793,0), (1679,2)]),
  (221049286413,[(1792,0), (1679,2)]),
  (221025688530,[(1791,0), (1679,2)]),
  (221001556815,[(1790,0), (1679,2)]),
  (220976893765,[(1789,0), (1679,2)]),
  (220951700085,[(1788,0), (1679,2)]),
  (220925978267,[(1787,0), (1679,2)]),
  (220899729013,[(1786,0), (1679,2)]),
  (220872954810,[(1785,0), (1679,2)]),
  (220845656357,[(1784,0), (1679,2)]),
  (220817836136,[(1783,0), (1679,2)]),
  (220789494843,[(1782,0), (1679,2)]),
  (220760634955,[(1781,0), (1679,2)]),
  (220731257165,[(1780,0), (1679,2)]),
  (220701363945,[(1779,0), (1679,2)]),
  (220670955985,[(1778,0), (1679,2)]),
  (220640035752,[(1777,0), (1679,2)]),
  (220608603933,[(1776,0), (1679,2)]),
  (220576662990,[(1775,0), (1679,2)]),
  (220544213607,[(1774,0), (1679,2)]),
  (220511258241,[(1773,0), (1679,2)]),
  (220477797573,[(1772,0), (1679,2)]),
  (220443834055,[(1771,0), (1679,2)]),
  (220409368365,[(1770,0), (1679,2)]),
  (220374402950,[(1769,0), (1679,2)]),
  (220338938485,[(1768,0), (1679,2)]),
  (220302977412,[(1767,0), (1679,2)]),
  (220266520403,[(1766,0), (1679,2)]),
  (220229569895,[(1765,0), (1679,2)]),
  (220192126557,[(1764,0), (1679,2)]),
  (220154192821,[(1763,0), (1679,2)]),
  (220115769353,[(1762,0), (1679,2)]),
  (220076858580,[(1761,0), (1679,2)]),
  (220037461165,[(1760,0), (1679,2)]),
  (219997579530,[(1759,0), (1679,2)]),
  (219957214335,[(1758,0), (1679,2)]),
  (219916367997,[(1757,0), (1679,2)]),
  (219875041173,[(1756,0), (1679,2)]),
  (219833236275,[(1755,0), (1679,2)]),
  (219790953957,[(1754,0), (1679,2)]),
  (219748196626,[(1753,0), (1679,2)])
]

theorem rem1152_1248 : remainderChunk 1152 96 ≤ 21217664767672 :=
  batch_sound 1152 data1152 (RemFast.verifyBatchF_sound 1152 data1152 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData1152

section Pack_Z6970ExpandedRemainderData1248

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data1248 : List RunRow := [
  (219704964933,[(1752,0), (1679,2)]),
  (219661261280,[(1751,0), (1679,2)]),
  (219617086315,[(1750,0), (1679,2)]),
  (219572442435,[(1749,0), (1679,2)]),
  (219527330285,[(1748,0), (1679,2)]),
  (219481752257,[(1747,0), (1679,2)]),
  (219435708993,[(1746,0), (1679,2)]),
  (219389202880,[(1745,0), (1679,2)]),
  (219342234557,[(1744,0), (1679,2)]),
  (219294806406,[(1743,0), (1679,2)]),
  (219246919063,[(1742,0), (1679,2)]),
  (219198574905,[(1741,0), (1679,2)]),
  (219149774565,[(1740,0), (1679,2)]),
  (219100520415,[(1739,0), (1679,2)]),
  (219050813085,[(1738,0), (1679,2)]),
  (219000654942,[(1737,0), (1679,2)]),
  (218950046613,[(1736,0), (1679,2)]),
  (218898990460,[(1735,0), (1679,2)]),
  (218847487107,[(1734,0), (1679,2)]),
  (218795538911,[(1733,0), (1679,2)]),
  (218743146493,[(1732,0), (1679,2)]),
  (218690312205,[(1731,0), (1679,2)]),
  (218637036665,[(1730,0), (1679,2)]),
  (218583322220,[(1729,0), (1679,2)]),
  (218529169485,[(1728,0), (1679,2)]),
  (218474580802,[(1727,0), (1679,2)]),
  (218419556783,[(1726,0), (1679,2)]),
  (218364099765,[(1725,0), (1679,2)]),
  (218308210357,[(1724,0), (1679,2)]),
  (218251890891,[(1723,0), (1679,2)]),
  (218195141973,[(1722,0), (1679,2)]),
  (218137965930,[(1721,0), (1679,2)]),
  (218080363365,[(1720,0), (1679,2)]),
  (218022336600,[(1719,0), (1679,2)]),
  (217963886235,[(1718,0), (1679,2)]),
  (217905014587,[(1717,0), (1679,2)]),
  (217845722253,[(1716,0), (1679,2)]),
  (217786011545,[(1715,0), (1679,2)]),
  (217725883057,[(1714,0), (1679,2)]),
  (217665339096,[(1713,0), (1679,2)]),
  (217604380253,[(1712,0), (1679,2)]),
  (217543008830,[(1711,0), (1679,2)]),
  (217481225415,[(1710,0), (1679,2)]),
  (217419032305,[(1709,0), (1679,2)]),
  (217356430085,[(1708,0), (1679,2)]),
  (217293421047,[(1707,0), (1679,2)]),
  (217230005773,[(1706,0), (1679,2)]),
  (217166186550,[(1705,0), (1679,2)]),
  (217101963957,[(1704,0), (1679,2)]),
  (217037340276,[(1703,0), (1679,2)]),
  (216972316083,[(1702,0), (1679,2)]),
  (216906893655,[(1701,0), (1679,2)]),
  (216841073565,[(1700,0), (1679,2)]),
  (216774858085,[(1699,0), (1679,2)]),
  (216708247785,[(1698,0), (1679,2)]),
  (216641244932,[(1697,0), (1679,2)]),
  (216573850093,[(1696,0), (1679,2)]),
  (216506065530,[(1695,0), (1679,2)]),
  (216437891807,[(1694,0), (1679,2)]),
  (216369331181,[(1693,0), (1679,2)]),
  (216300384213,[(1692,0), (1679,2)]),
  (216231053155,[(1691,0), (1679,2)]),
  (216161338565,[(1690,0), (1679,2)]),
  (216091242690,[(1689,0), (1679,2)]),
  (216020766085,[(1688,0), (1679,2)]),
  (215949910992,[(1687,0), (1679,2)]),
  (215878677963,[(1686,0), (1679,2)]),
  (215807069235,[(1685,0), (1679,2)]),
  (215735085357,[(1684,0), (1679,2)]),
  (215662728561,[(1683,0), (1679,2)]),
  (215589999393,[(1682,0), (1679,2)]),
  (215516900080,[(1681,0), (1679,2)]),
  (215443431165,[(1680,0), (1679,2)]),
  (215369594870,[(1679,0), (1679,2)]),
  (215295391736,[(1678,0), (1679,2)]),
  (215220823980,[(1677,0), (1679,2)]),
  (215145892140,[(1676,0), (1679,2)]),
  (215070598429,[(1675,0), (1679,2)]),
  (214994943382,[(1674,0), (1679,2)]),
  (214918929207,[(1673,0), (1679,2)]),
  (214842556437,[(1672,0), (1679,2)]),
  (214765827275,[(1671,0), (1679,2)]),
  (214688742251,[(1670,0), (1679,2)]),
  (214611303564,[(1669,0), (1679,2)]),
  (214533511741,[(1668,0), (1679,2)]),
  (214455368976,[(1667,0), (1679,2)]),
  (214376875794,[(1666,0), (1679,2)]),
  (214298034384,[(1665,0), (1679,2)]),
  (214218845268,[(1664,0), (1679,2)]),
  (214139310631,[(1663,0), (1679,2)]),
  (214059430992,[(1662,0), (1679,2)]),
  (213979208531,[(1661,0), (1679,2)]),
  (213898643765,[(1660,0), (1679,2)]),
  (213817738869,[(1659,0), (1679,2)]),
  (213736494357,[(1658,0), (1679,2)]),
  (213654912400,[(1657,0), (1679,2)])
]

theorem rem1248_1344 : remainderChunk 1248 96 ≤ 20830041434354 :=
  batch_sound 1248 data1248 (RemFast.verifyBatchF_sound 1248 data1248 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData1248

section Pack_Z6970ExpandedRemainderData1344

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data1344 : List RunRow := [
  (213572993509,[(1656,0), (1679,2)]),
  (213490739850,[(1655,0), (1679,2)]),
  (213408151932,[(1654,0), (1679,2)]),
  (213325231916,[(1653,0), (1679,2)]),
  (213241980308,[(1652,0), (1679,2)]),
  (213158399265,[(1651,0), (1679,2)]),
  (213074489290,[(1650,0), (1679,2)]),
  (212990252535,[(1649,0), (1679,2)]),
  (212905689501,[(1648,0), (1679,2)]),
  (212820802335,[(1647,0), (1679,2)]),
  (212735591535,[(1646,0), (1679,2)]),
  (212650059244,[(1645,0), (1679,2)]),
  (212564205957,[(1644,0), (1679,2)]),
  (212478033812,[(1643,0), (1679,2)]),
  (212391543302,[(1642,0), (1679,2)]),
  (212304736560,[(1641,0), (1679,2)]),
  (212217614076,[(1640,0), (1679,2)]),
  (212130177979,[(1639,0), (1679,2)]),
  (212042428756,[(1638,0), (1679,2)]),
  (211954368531,[(1637,0), (1679,2)]),
  (211865997789,[(1636,0), (1679,2)]),
  (211777318649,[(1635,0), (1679,2)]),
  (211688331593,[(1634,0), (1679,2)]),
  (211599038736,[(1633,0), (1679,2)]),
  (211509440557,[(1632,0), (1679,2)]),
  (211419539166,[(1631,0), (1679,2)]),
  (211329335040,[(1630,0), (1679,2)]),
  (211238830284,[(1629,0), (1679,2)]),
  (211148025372,[(1628,0), (1679,2)]),
  (211056922405,[(1627,0), (1679,2)]),
  (210965521854,[(1626,0), (1679,2)]),
  (210873825815,[(1625,0), (1679,2)]),
  (210781834757,[(1624,0), (1679,2)]),
  (210689550771,[(1623,0), (1679,2)]),
  (210596974323,[(1622,0), (1679,2)]),
  (210504107500,[(1621,0), (1679,2)]),
  (210410950765,[(1620,0), (1679,2)]),
  (210317506200,[(1619,0), (1679,2)]),
  (210223774266,[(1618,0), (1679,2)]),
  (210129757040,[(1617,0), (1679,2)]),
  (210035454980,[(1616,0), (1679,2)]),
  (209940870159,[(1615,0), (1679,2)]),
  (209846003032,[(1614,0), (1679,2)]),
  (209750855667,[(1613,0), (1679,2)]),
  (209655428517,[(1612,0), (1679,2)]),
  (209559723645,[(1611,0), (1679,2)]),
  (209463741501,[(1610,0), (1679,2)]),
  (209367484144,[(1609,0), (1679,2)]),
  (209270952021,[(1608,0), (1679,2)]),
  (209174147186,[(1607,0), (1679,2)]),
  (209077070084,[(1606,0), (1679,2)]),
  (208979722764,[(1605,0), (1679,2)]),
  (208882105668,[(1604,0), (1679,2)]),
  (208784220841,[(1603,0), (1679,2)]),
  (208686068722,[(1602,0), (1679,2)]),
  (208587651351,[(1601,0), (1679,2)]),
  (208488969165,[(1600,0), (1679,2)]),
  (208390024199,[(1599,0), (1679,2)]),
  (208290816887,[(1598,0), (1679,2)]),
  (208191349260,[(1597,0), (1679,2)]),
  (208091621749,[(1596,0), (1679,2)]),
  (207991636380,[(1595,0), (1679,2)]),
  (207891393582,[(1594,0), (1679,2)]),
  (207790895376,[(1593,0), (1679,2)]),
  (207690142188,[(1592,0), (1679,2)]),
  (207589136035,[(1591,0), (1679,2)]),
  (207487877340,[(1590,0), (1679,2)]),
  (207386368115,[(1589,0), (1679,2)]),
  (207284608781,[(1588,0), (1679,2)]),
  (207182601345,[(1587,0), (1679,2)]),
  (207080346225,[(1586,0), (1679,2)]),
  (206977845424,[(1585,0), (1679,2)]),
  (206875099357,[(1584,0), (1679,2)]),
  (206772110022,[(1583,0), (1679,2)]),
  (206668877832,[(1582,0), (1679,2)]),
  (206565404780,[(1581,0), (1679,2)]),
  (206461691276,[(1580,0), (1679,2)]),
  (206357739309,[(1579,0), (1679,2)]),
  (206253549286,[(1578,0), (1679,2)]),
  (206149123191,[(1577,0), (1679,2)]),
  (206044461429,[(1576,0), (1679,2)]),
  (205939565979,[(1575,0), (1679,2)]),
  (205834437243,[(1574,0), (1679,2)]),
  (205729077196,[(1573,0), (1679,2)]),
  (205623486237,[(1572,0), (1679,2)]),
  (205517666336,[(1571,0), (1679,2)]),
  (205411617890,[(1570,0), (1679,2)]),
  (205305342864,[(1569,0), (1679,2)]),
  (205198841652,[(1568,0), (1679,2)]),
  (205092116215,[(1567,0), (1679,2)]),
  (204985166944,[(1566,0), (1679,2)]),
  (204877995795,[(1565,0), (1679,2)]),
  (204770603157,[(1564,0), (1679,2)]),
  (204662990981,[(1563,0), (1679,2)]),
  (204555159653,[(1562,0), (1679,2)]),
  (204447111120,[(1561,0), (1679,2)])
]

theorem rem1344_1440 : remainderChunk 1344 96 ≤ 20084550441152 :=
  batch_sound 1344 data1344 (RemFast.verifyBatchF_sound 1344 data1344 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData1344

section Pack_Z6970ExpandedRemainderData1440

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data1440 : List RunRow := [
  (204338845765,[(1560,0), (1679,2)]),
  (204230365530,[(1559,0), (1679,2)]),
  (204121670796,[(1558,0), (1679,2)]),
  (204012763500,[(1557,0), (1679,2)]),
  (203903644020,[(1556,0), (1679,2)]),
  (203794314289,[(1555,0), (1679,2)]),
  (203684774682,[(1554,0), (1679,2)]),
  (203575027127,[(1553,0), (1679,2)]),
  (203465071997,[(1552,0), (1679,2)]),
  (203354911215,[(1551,0), (1679,2)]),
  (203244543900,[(1551,0), (1678,2)]),
  (203133973136,[(1550,0), (1678,2)]),
  (203023199353,[(1549,0), (1678,2)]),
  (202912224466,[(1548,0), (1678,2)]),
  (202801048838,[(1547,0), (1678,2)]),
  (202689674380,[(1546,0), (1678,2)]),
  (202578101452,[(1545,0), (1678,2)]),
  (202466331960,[(1544,0), (1678,2)]),
  (202354366262,[(1543,0), (1678,2)]),
  (202242206259,[(1542,0), (1678,2)]),
  (202129852306,[(1541,0), (1678,2)]),
  (202017306300,[(1540,0), (1678,2)]),
  (201904568593,[(1539,0), (1678,2)]),
  (201791641077,[(1538,0), (1678,2)]),
  (201678524102,[(1537,0), (1678,2)]),
  (201565219555,[(1536,0), (1678,2)]),
  (201451727783,[(1535,0), (1678,2)]),
  (201338050669,[(1534,0), (1678,2)]),
  (201224188557,[(1533,0), (1678,2)]),
  (201110143325,[(1532,0), (1678,2)]),
  (200995915315,[(1531,0), (1678,2)]),
  (200881506400,[(1530,0), (1678,2)]),
  (200766916919,[(1529,0), (1678,2)]),
  (200652148741,[(1528,0), (1678,2)]),
  (200537202202,[(1527,0), (1678,2)]),
  (200422079166,[(1526,0), (1678,2)]),
  (200306779967,[(1525,0), (1678,2)]),
  (200191306464,[(1524,0), (1678,2)]),
  (200075658988,[(1523,0), (1678,2)]),
  (199959839394,[(1522,0), (1678,2)]),
  (199843848010,[(1521,0), (1678,2)]),
  (199727686686,[(1520,0), (1678,2)]),
  (199611355748,[(1519,0), (1678,2)]),
  (199494857041,[(1518,0), (1678,2)]),
  (199378190888,[(1517,0), (1678,2)]),
  (199261359130,[(1516,0), (1678,2)]),
  (199144362087,[(1515,0), (1678,2)]),
  (199027201595,[(1514,0), (1678,2)]),
  (198909877972,[(1513,0), (1678,2)]),
  (198792393049,[(1512,0), (1678,2)]),
  (198674747141,[(1511,0), (1678,2)]),
  (198556942075,[(1510,0), (1678,2)]),
  (198438978163,[(1509,0), (1678,2)]),
  (198320857227,[(1508,0), (1678,2)]),
  (198202579577,[(1507,0), (1678,2)]),
  (198084147030,[(1506,0), (1678,2)]),
  (197965559893,[(1505,0), (1678,2)]),
  (197846819979,[(1504,0), (1678,2)]),
  (197727927592,[(1503,0), (1678,2)]),
  (197608884540,[(1502,0), (1678,2)]),
  (197489691125,[(1501,0), (1678,2)]),
  (197370349150,[(1500,0), (1678,2)]),
  (197250858914,[(1499,0), (1678,2)]),
  (197131222216,[(1498,0), (1678,2)]),
  (197011439352,[(1497,0), (1678,2)]),
  (196891512116,[(1496,0), (1678,2)]),
  (196771440802,[(1495,0), (1678,2)]),
  (196651227199,[(1494,0), (1678,2)]),
  (196530871598,[(1493,0), (1678,2)]),
  (196410375784,[(1492,0), (1678,2)]),
  (196289740045,[(1491,0), (1678,2)]),
  (196168966161,[(1490,0), (1678,2)]),
  (196048054418,[(1489,0), (1678,2)]),
  (195927006591,[(1488,0), (1678,2)]),
  (195805822963,[(1487,0), (1678,2)]),
  (195684505305,[(1486,0), (1678,2)]),
  (195563053897,[(1485,0), (1678,2)]),
  (195441470505,[(1484,0), (1678,2)]),
  (195319755407,[(1483,0), (1678,2)]),
  (195197910364,[(1482,0), (1678,2)]),
  (195075935651,[(1481,0), (1678,2)]),
  (194953833025,[(1480,0), (1678,2)]),
  (194831602758,[(1479,0), (1678,2)]),
  (194709246602,[(1478,0), (1678,2)]),
  (194586764827,[(1477,0), (1678,2)]),
  (194464159180,[(1476,0), (1678,2)]),
  (194341429928,[(1475,0), (1678,2)]),
  (194218578814,[(1474,0), (1678,2)]),
  (194095606102,[(1473,0), (1678,2)]),
  (193972513530,[(1472,0), (1678,2)]),
  (193849301360,[(1471,0), (1678,2)]),
  (193725971325,[(1470,0), (1678,2)]),
  (193602523684,[(1469,0), (1678,2)]),
  (193478960166,[(1468,0), (1678,2)]),
  (193355281027,[(1467,0), (1678,2)]),
  (193231487991,[(1466,0), (1678,2)])
]

theorem rem1440_1536 : remainderChunk 1440 96 ≤ 19094994680055 :=
  batch_sound 1440 data1440 (RemFast.verifyBatchF_sound 1440 data1440 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData1440

section Pack_Z6970ExpandedRemainderData1536

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data1536 : List RunRow := [
  (193107581312,[(1465,0), (1678,2)]),
  (192983562709,[(1464,0), (1678,2)]),
  (192859432433,[(1463,0), (1678,2)]),
  (192735192199,[(1462,0), (1678,2)]),
  (192610842255,[(1461,0), (1678,2)]),
  (192486383479,[(1461,0), (1677,2)]),
  (192361813812,[(1460,0), (1677,2)]),
  (192237138058,[(1459,0), (1677,2)]),
  (192112356460,[(1458,0), (1677,2)]),
  (191987470718,[(1457,0), (1677,2)]),
  (191862481073,[(1456,0), (1677,2)]),
  (191737389220,[(1455,0), (1677,2)]),
  (191612195397,[(1454,0), (1677,2)]),
  (191486901295,[(1453,0), (1677,2)]),
  (191361507149,[(1452,0), (1677,2)]),
  (191236014645,[(1451,0), (1677,2)]),
  (191110424016,[(1450,0), (1677,2)]),
  (190984736943,[(1449,0), (1677,2)]),
  (190858953656,[(1448,0), (1677,2)]),
  (190733075832,[(1447,0), (1677,2)]),
  (190607103698,[(1446,0), (1677,2)]),
  (190481038926,[(1445,0), (1677,2)]),
  (190354881741,[(1444,0), (1677,2)]),
  (190228633810,[(1443,0), (1677,2)]),
  (190102295355,[(1442,0), (1677,2)]),
  (189975868039,[(1441,0), (1677,2)]),
  (189849352081,[(1440,0), (1677,2)]),
  (189722749139,[(1439,0), (1677,2)]),
  (189596059430,[(1438,0), (1677,2)]),
  (189469284607,[(1437,0), (1677,2)]),
  (189342424884,[(1436,0), (1677,2)]),
  (189215481910,[(1435,0), (1677,2)]),
  (189088455896,[(1434,0), (1677,2)]),
  (188961348486,[(1433,0), (1677,2)]),
  (188834159889,[(1432,0), (1677,2)]),
  (188706891744,[(1431,0), (1677,2)]),
  (188579544257,[(1430,0), (1677,2)]),
  (188452119063,[(1429,0), (1677,2)]),
  (188324616365,[(1428,0), (1677,2)]),
  (188197037793,[(1427,0), (1677,2)]),
  (188069383548,[(1426,0), (1677,2)]),
  (187941655255,[(1425,0), (1677,2)]),
  (187813853112,[(1424,0), (1677,2)]),
  (187685978740,[(1423,0), (1677,2)]),
  (187558032334,[(1422,0), (1677,2)]),
  (187430015510,[(1421,0), (1677,2)]),
  (187301928461,[(1420,0), (1677,2)]),
  (187173772798,[(1419,0), (1677,2)]),
  (187045548711,[(1418,0), (1677,2)]),
  (186917257807,[(1417,0), (1677,2)]),
  (186788900273,[(1416,0), (1677,2)]),
  (186660477711,[(1415,0), (1677,2)]),
  (186531990306,[(1414,0), (1677,2)]),
  (186403439655,[(1413,0), (1677,2)]),
  (186274822114,[(1413,0), (1676,2)]),
  (186146140986,[(1412,0), (1676,2)]),
  (186017398519,[(1411,0), (1676,2)]),
  (185888596302,[(1410,0), (1676,2)]),
  (185759734510,[(1409,0), (1676,2)]),
  (185630814728,[(1408,0), (1676,2)]),
  (185501837128,[(1407,0), (1676,2)]),
  (185372803290,[(1406,0), (1676,2)]),
  (185243713384,[(1405,0), (1676,2)]),
  (185114568985,[(1404,0), (1676,2)]),
  (184985370260,[(1403,0), (1676,2)]),
  (184856118780,[(1402,0), (1676,2)]),
  (184726814709,[(1401,0), (1676,2)]),
  (184597459613,[(1400,0), (1676,2)]),
  (184468053654,[(1399,0), (1676,2)]),
  (184338598393,[(1398,0), (1676,2)]),
  (184209093989,[(1397,0), (1676,2)]),
  (184079541999,[(1396,0), (1676,2)]),
  (183949942579,[(1395,0), (1676,2)]),
  (183820297281,[(1394,0), (1676,2)]),
  (183690606259,[(1393,0), (1676,2)]),
  (183560871060,[(1392,0), (1676,2)]),
  (183431091835,[(1391,0), (1676,2)]),
  (183301270127,[(1390,0), (1676,2)]),
  (183171406084,[(1389,0), (1676,2)]),
  (183041501244,[(1388,0), (1676,2)]),
  (182911555753,[(1387,0), (1676,2)]),
  (182781571144,[(1386,0), (1676,2)]),
  (182651547560,[(1385,0), (1676,2)]),
  (182521486530,[(1384,0), (1676,2)]),
  (182391388194,[(1383,0), (1676,2)]),
  (182261254076,[(1382,0), (1676,2)]),
  (182131084314,[(1381,0), (1676,2)]),
  (182000880427,[(1380,0), (1676,2)]),
  (181870642550,[(1379,0), (1676,2)]),
  (181740372198,[(1378,0), (1676,2)]),
  (181610063244,[(1378,0), (1675,2)]),
  (181479722068,[(1377,0), (1675,2)]),
  (181349350136,[(1376,0), (1675,2)]),
  (181218948953,[(1375,0), (1675,2)]),
  (181088518646,[(1374,0), (1675,2)]),
  (180958060715,[(1373,0), (1675,2)])
]

theorem rem1536_1632 : remainderChunk 1536 96 ≤ 17960021948315 :=
  batch_sound 1536 data1536 (RemFast.verifyBatchF_sound 1536 data1536 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData1536

section Pack_Z6970ExpandedRemainderData1632

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data1632 : List RunRow := [
  (180827575285,[(1372,0), (1675,2)]),
  (180697063851,[(1371,0), (1675,2)]),
  (180566526535,[(1370,0), (1675,2)]),
  (180435964828,[(1369,0), (1675,2)]),
  (180305378849,[(1368,0), (1675,2)]),
  (180174770084,[(1367,0), (1675,2)]),
  (180044138650,[(1366,0), (1675,2)]),
  (179913486028,[(1365,0), (1675,2)]),
  (179782812332,[(1364,0), (1675,2)]),
  (179652119039,[(1363,0), (1675,2)]),
  (179521406260,[(1362,0), (1675,2)]),
  (179390675467,[(1361,0), (1675,2)]),
  (179259926769,[(1360,0), (1675,2)]),
  (179129161633,[(1359,0), (1675,2)]),
  (178998380165,[(1358,0), (1675,2)]),
  (178867583828,[(1357,0), (1675,2)]),
  (178736772725,[(1356,0), (1675,2)]),
  (178605948314,[(1355,0), (1675,2)]),
  (178475110696,[(1354,0), (1675,2)]),
  (178344261324,[(1353,0), (1675,2)]),
  (178213400296,[(1352,0), (1675,2)]),
  (178082529061,[(1351,0), (1675,2)]),
  (177951647714,[(1350,0), (1675,2)]),
  (177820751326,[(1350,0), (1674,2)]),
  (177689843551,[(1349,0), (1674,2)]),
  (177558928583,[(1348,0), (1674,2)]),
  (177428006510,[(1347,0), (1674,2)]),
  (177297078768,[(1346,0), (1674,2)]),
  (177166145443,[(1345,0), (1674,2)]),
  (177035207966,[(1344,0), (1674,2)]),
  (176904266420,[(1343,0), (1674,2)]),
  (176773322232,[(1342,0), (1674,2)]),
  (176642375482,[(1341,0), (1674,2)]),
  (176511427592,[(1340,0), (1674,2)]),
  (176380478640,[(1339,0), (1674,2)]),
  (176249530043,[(1338,0), (1674,2)]),
  (176118581876,[(1337,0), (1674,2)]),
  (175987635552,[(1336,0), (1674,2)]),
  (175856691143,[(1335,0), (1674,2)]),
  (175725750057,[(1334,0), (1674,2)]),
  (175594812364,[(1333,0), (1674,2)]),
  (175463879467,[(1332,0), (1674,2)]),
  (175332951433,[(1331,0), (1674,2)]),
  (175202029661,[(1330,0), (1674,2)]),
  (175071114215,[(1329,0), (1674,2)]),
  (174940206489,[(1328,0), (1674,2)]),
  (174809306546,[(1327,0), (1674,2)])
]

theorem rem1632_1679 : remainderChunk 1632 47 ≤ 8357536961092 :=
  batch_sound 1632 data1632 (RemFast.verifyBatchF_sound 1632 data1632 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData1632

section Pack_Z6970ExpandedRemainderData3514

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3514 : List RunRow := [
  (9541129430,[(64,0), (206,3), (895,2)]),
  (9509446284,[(63,0), (207,3), (894,2)]),
  (9477817612,[(62,0), (207,3), (894,2)]),
  (9446243123,[(61,0), (208,3), (893,2)])
]

theorem rem3514_3518 : remainderChunk 3514 4 ≤ 37974636449 :=
  batch_sound 3514 data3514 (RemFast.verifyBatchF_sound 3514 data3514 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3514

section Pack_Z6970ExpandedRemainderData3518

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3518 : List RunRow := [
  (9414721578,[(61,0), (207,3), (893,2)]),
  (9383253952,[(60,0), (208,3), (892,2)]),
  (9351840795,[(59,0), (208,3), (892,2)])
]

theorem rem3518_3521 : remainderChunk 3518 3 ≤ 28149816325 :=
  batch_sound 3518 data3518 (RemFast.verifyBatchF_sound 3518 data3518 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3518

section Pack_Z6970ExpandedRemainderData3521

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3521 : List RunRow := [
  (9320481807,[(58,0), (209,3), (891,2)]),
  (9289177251,[(57,0), (209,3), (891,2)]),
  (9257925837,[(57,0), (209,3), (890,2)])
]

theorem rem3521_3524 : remainderChunk 3521 3 ≤ 27867584895 :=
  batch_sound 3521 data3521 (RemFast.verifyBatchF_sound 3521 data3521 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3521

section Pack_Z6970ExpandedRemainderData3524

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3524 : List RunRow := [
  (9226727991,[(56,0), (209,3), (890,2)]),
  (9195584272,[(55,0), (210,3), (889,2)]),
  (9164494939,[(54,0), (210,3), (889,2)])
]

theorem rem3524_3527 : remainderChunk 3524 3 ≤ 27586807202 :=
  batch_sound 3524 data3524 (RemFast.verifyBatchF_sound 3524 data3524 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3524

section Pack_Z6970ExpandedRemainderData3527

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3527 : List RunRow := [
  (9133459678,[(53,0), (211,3), (888,2)]),
  (9102477274,[(53,0), (210,3), (888,2)]),
  (9071548516,[(52,0), (211,3), (887,2)])
]

theorem rem3527_3530 : remainderChunk 3527 3 ≤ 27307485468 :=
  batch_sound 3527 data3527 (RemFast.verifyBatchF_sound 3527 data3527 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3527

section Pack_Z6970ExpandedRemainderData3530

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3530 : List RunRow := [
  (9040674070,[(51,0), (211,3), (887,2)]),
  (9009853613,[(50,0), (212,3), (886,2)]),
  (8979086517,[(50,0), (211,3), (886,2)])
]

theorem rem3530_3533 : remainderChunk 3530 3 ≤ 27029614200 :=
  batch_sound 3530 data3530 (RemFast.verifyBatchF_sound 3530 data3530 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3530

section Pack_Z6970ExpandedRemainderData3533

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3533 : List RunRow := [
  (8948372334,[(49,0), (212,3), (885,2)]),
  (8917712363,[(48,0), (212,3), (885,2)]),
  (8887106269,[(47,0), (213,3), (884,2)])
]

theorem rem3533_3536 : remainderChunk 3533 3 ≤ 26753190966 :=
  batch_sound 3533 data3533 (RemFast.verifyBatchF_sound 3533 data3533 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3533

section Pack_Z6970ExpandedRemainderData3536

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3536 : List RunRow := [
  (8856553390,[(47,0), (212,3), (884,2)]),
  (8826053318,[(46,0), (213,3), (883,2)]),
  (8794852087,[(45,0), (213,3), (883,2)])
]

theorem rem3536_3539 : remainderChunk 3536 3 ≤ 26477458795 :=
  batch_sound 3536 data3536 (RemFast.verifyBatchF_sound 3536 data3536 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3536

section Pack_Z6970ExpandedRemainderData3539

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3539 : List RunRow := [
  (8764445854,[(44,0), (213,3), (883,2)]),
  (8734094911,[(44,0), (213,3), (882,2)]),
  (8703794219,[(43,0), (213,3), (882,2)])
]

theorem rem3539_3542 : remainderChunk 3539 3 ≤ 26202334984 :=
  batch_sound 3539 data3539 (RemFast.verifyBatchF_sound 3539 data3539 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3539

section Pack_Z6970ExpandedRemainderData3542

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3542 : List RunRow := [
  (8673550335,[(42,0), (214,3), (881,2)]),
  (8643356430,[(42,0), (213,3), (881,2)]),
  (8613217951,[(41,0), (214,3), (880,2)])
]

theorem rem3542_3545 : remainderChunk 3542 3 ≤ 25930124716 :=
  batch_sound 3542 data3542 (RemFast.verifyBatchF_sound 3542 data3542 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3542

section Pack_Z6970ExpandedRemainderData3545

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3545 : List RunRow := [
  (8583129807,[(40,0), (214,3), (880,2)]),
  (8553098521,[(39,0), (215,3), (879,2)]),
  (8523115470,[(39,0), (214,3), (879,2)])
]

theorem rem3545_3548 : remainderChunk 3545 3 ≤ 25659343798 :=
  batch_sound 3545 data3545 (RemFast.verifyBatchF_sound 3545 data3545 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3545

section Pack_Z6970ExpandedRemainderData3548

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3548 : List RunRow := [
  (8493189281,[(38,0), (215,3), (878,2)]),
  (8463312996,[(37,0), (215,3), (878,2)]),
  (8433492018,[(37,0), (215,3), (877,2)])
]

theorem rem3548_3551 : remainderChunk 3548 3 ≤ 25389994295 :=
  batch_sound 3548 data3548 (RemFast.verifyBatchF_sound 3548 data3548 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3548

section Pack_Z6970ExpandedRemainderData3551

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3551 : List RunRow := [
  (8403720440,[(36,0), (215,3), (877,2)]),
  (8374005808,[(35,0), (216,3), (876,2)]),
  (8344339041,[(35,0), (215,3), (876,2)])
]

theorem rem3551_3554 : remainderChunk 3551 3 ≤ 25122065289 :=
  batch_sound 3551 data3551 (RemFast.verifyBatchF_sound 3551 data3551 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3551

section Pack_Z6970ExpandedRemainderData3554

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3554 : List RunRow := [
  (8314728960,[(34,0), (216,3), (875,2)]),
  (8285168123,[(33,0), (216,3), (875,2)]),
  (8255662454,[(33,0), (216,3), (874,2)])
]

theorem rem3554_3557 : remainderChunk 3554 3 ≤ 24855559537 :=
  batch_sound 3554 data3554 (RemFast.verifyBatchF_sound 3554 data3554 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3554

section Pack_Z6970ExpandedRemainderData3557

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3557 : List RunRow := [
  (8226205759,[(32,0), (216,3), (874,2)]),
  (8196805696,[(32,0), (216,3), (873,2)]),
  (8167452930,[(31,0), (216,3), (873,2)])
]

theorem rem3557_3560 : remainderChunk 3557 3 ≤ 24590464385 :=
  batch_sound 3557 data3557 (RemFast.verifyBatchF_sound 3557 data3557 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3557

section Pack_Z6970ExpandedRemainderData3560

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3560 : List RunRow := [
  (8138157211,[(30,0), (217,3), (872,2)]),
  (8108909053,[(30,0), (216,3), (872,2)]),
  (8079717097,[(29,0), (217,3), (871,2)])
]

theorem rem3560_3563 : remainderChunk 3560 3 ≤ 24326783361 :=
  batch_sound 3560 data3560 (RemFast.verifyBatchF_sound 3560 data3560 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3560

section Pack_Z6970ExpandedRemainderData3563

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3563 : List RunRow := [
  (8049469140,[(28,0), (217,3), (871,2)]),
  (8020364371,[(28,0), (217,3), (870,2)]),
  (7991311922,[(27,0), (217,3), (870,2)])
]

theorem rem3563_3566 : remainderChunk 3563 3 ≤ 24061145433 :=
  batch_sound 3563 data3563 (RemFast.verifyBatchF_sound 3563 data3563 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3563

section Pack_Z6970ExpandedRemainderData3566

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3566 : List RunRow := [
  (7962311254,[(27,0), (217,3), (869,2)]),
  (7933361857,[(26,0), (217,3), (869,2)]),
  (7904464821,[(25,0), (218,3), (868,2)])
]

theorem rem3566_3569 : remainderChunk 3566 3 ≤ 23800137932 :=
  batch_sound 3566 data3566 (RemFast.verifyBatchF_sound 3566 data3566 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3566

section Pack_Z6970ExpandedRemainderData3569

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3569 : List RunRow := [
  (7875618390,[(25,0), (217,3), (868,2)]),
  (7846824061,[(24,0), (218,3), (867,2)]),
  (7818080967,[(24,0), (217,3), (867,2)])
]

theorem rem3569_3572 : remainderChunk 3569 3 ≤ 23540523418 :=
  batch_sound 3569 data3569 (RemFast.verifyBatchF_sound 3569 data3569 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3569

section Pack_Z6970ExpandedRemainderData3572

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3572 : List RunRow := [
  (7789389114,[(23,0), (218,3), (866,2)]),
  (7760749043,[(22,0), (218,3), (866,2)]),
  (7732159438,[(22,0), (218,3), (865,2)])
]

theorem rem3572_3575 : remainderChunk 3572 3 ≤ 23282297595 :=
  batch_sound 3572 data3572 (RemFast.verifyBatchF_sound 3572 data3572 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3572

section Pack_Z6970ExpandedRemainderData3575

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3575 : List RunRow := [
  (7703621460,[(21,0), (218,3), (865,2)]),
  (7675134492,[(21,0), (218,3), (864,2)]),
  (7646698368,[(20,0), (218,3), (864,2)])
]

theorem rem3575_3578 : remainderChunk 3575 3 ≤ 23025454320 :=
  batch_sound 3575 data3575 (RemFast.verifyBatchF_sound 3575 data3575 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3575

section Pack_Z6970ExpandedRemainderData3578

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3578 : List RunRow := [
  (7618313681,[(19,0), (219,3), (863,2)]),
  (7589979231,[(19,0), (218,3), (863,2)]),
  (7561696005,[(18,0), (219,3), (862,2)])
]

theorem rem3578_3581 : remainderChunk 3578 3 ≤ 22769988917 :=
  batch_sound 3578 data3578 (RemFast.verifyBatchF_sound 3578 data3578 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3578

section Pack_Z6970ExpandedRemainderData3581

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3581 : List RunRow := [
  (7533463541,[(18,0), (218,3), (862,2)]),
  (7505281547,[(17,0), (219,3), (861,2)]),
  (7477150384,[(16,0), (219,3), (861,2)])
]

theorem rem3581_3584 : remainderChunk 3581 3 ≤ 22515895472 :=
  batch_sound 3581 data3581 (RemFast.verifyBatchF_sound 3581 data3581 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3581

section Pack_Z6970ExpandedRemainderData3584

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private def data3584 : List RunRow := [
  (7449069818,[(16,0), (219,3), (860,2)]),
  (7421039545,[(15,0), (219,3), (860,2)]),
  (7393059978,[(14,0), (220,3), (859,2)])
]

theorem rem3584_3587 : remainderChunk 3584 3 ≤ 22263169341 :=
  batch_sound 3584 data3584 (RemFast.verifyBatchF_sound 3584 data3584 (by decide +kernel))

end ExpandedTaper6970
end Pack_Z6970ExpandedRemainderData3584

end ZMerged_Bundle6970_6ca6bf604b3acf4d

section ZMerged_Z6970ExpandedPlateau
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

namespace ExpandedTaper6970
open Finset
open Low48PrimaryPivot (band_card fee2 cutFee twiceTri)
open ExpandedPivotOpt6970 (Column Triple columnPoint pays charge)

def plateauRows (z : Column) : Finset BlockIndex :=
  univ.filter fun i => plateau i ∧ pays (k := cap i.1.val) i z

private theorem plateauRows_card_le_on (rows : Finset BlockIndex) (z : Column) :
    2 * ((rows.filter (fun i => plateau i ∧ pays (k := cap i.1.val) i z)).card : ℤ)
      ≤ triangle z := by
  let p := columnPoint z
  by_cases hp : p.index ≤ 1679
  · let T := ((Ico (0 : ℤ) (3000 + p.index)).product (Ico (1679 : ℤ) 3514)).filter
        fun x => (p.contact : ℤ) ≤ x.1-x.2 ∧ x.1-x.2 < 5000
    let encodeRow (i : BlockIndex) : ℤ × ℤ := (4678-i.2.val,i.1.val)
    have ht : (rows.filter (fun i => plateau i ∧ pays (k := cap i.1.val) i z)).card ≤ T.card := by
      refine card_le_card_of_injOn encodeRow ?_ ?_
      · intro i hi
        have hi₂ := i.2.isLt
        change i ∈ rows.filter (fun i => plateau i ∧ pays (k := cap i.1.val) i z) at hi
        have hm := ((Finset.mem_filter (s := rows)
          (p := fun i => plateau i ∧ pays (k := cap i.1.val) i z)).mp hi).2
        change (1679 ≤ i.1.val ∧ i.1.val < 3514) ∧
          p.index ≤ 1679 ∧ -( (i.2.val : ℤ)-1679) ≤ (p.index : ℤ) ∧
            p.contact < (3000-(i.1.val : ℤ)-((i.2.val : ℤ)-1679)).toNat at hm
        obtain ⟨⟨hq0,hq1⟩,_,hl,hc⟩ := hm
        apply mem_filter.mpr
        refine ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨by dsimp [encodeRow]; omega,by dsimp [encodeRow]; omega⟩,
          mem_Ico.mpr ⟨by dsimp [encodeRow]; omega,by dsimp [encodeRow]; omega⟩⟩,?_,?_⟩
        · change (p.contact : ℤ) ≤ 4678-(i.2.val : ℤ)-(i.1.val : ℤ)
          omega
        · change (4678-(i.2.val : ℤ)-(i.1.val : ℤ)) < 5000
          omega
      · intro i _ j _ hh
        have hi := congrArg Prod.snd hh
        have hj := congrArg Prod.fst hh
        change (i.1.val : ℤ) = j.1.val at hi
        change (4678 : ℤ)-(i.2.val : ℤ) = 4678-(j.2.val : ℤ) at hj
        apply Prod.ext <;> apply Fin.ext <;> omega
    apply le_trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ht) (by decide : (0 : ℤ) ≤ 2))
    apply le_of_eq
    have hcontact : p.contact ≤ 5000 := by
      rw [ExpandedPivotOpt6970.contact_eq_gain]
      have hs := min_le_left (p.room+p.floorChoice)
        (min (p.b+p.c-p.floorChoice) (p.b+(500-p.f)-2*p.floorChoice))
      change p.gainAt p.floorChoice ≤ p.room+p.floorChoice at hs
      have hb : p.floorChoice ≤ p.room := by
        unfold Triple.floorChoice Triple.fourthCap
        omega
      have hb' : p.floorChoice ≤ p.b/3 := by
        unfold Triple.floorChoice Triple.fourthCap
        omega
      unfold Triple.index Triple.room at *
      omega
    have he : 2 * (T.card : ℤ) = fee2 0 (3000+p.index) 1679 3514 p.contact 5000 :=
      band_card _ _ _ _ _ _ (by omega) (by decide) (by omega)
    rw [he]
    unfold fee2 cutFee triangle
    change (twiceTri _ - twiceTri _ - (twiceTri _ - twiceTri _)) -
      (twiceTri _ - twiceTri _ - (twiceTri _ - twiceTri _)) = _
    simp only [show (columnPoint z).index ≤ 1679 from hp, if_true]
    have hz (n : ℤ) (hn : n ≤ 0) : twiceTri n = 0 := by
      simp [twiceTri, max_eq_left hn]
    rw [hz (0 - ↑p.contact - 1679) (by omega), hz (0 - ↑p.contact - 3514) (by omega),
      hz (3000 + ↑p.index - 5000 - 1679) (by omega),
      hz (0 - 5000 - 1679) (by decide),
      hz (3000 + ↑p.index - 5000 - 3514) (by omega),
      hz (0 - 5000 - 3514) (by decide)]
    simp [p]
  · have hz : (rows.filter (fun i => plateau i ∧ pays (k := cap i.1.val) i z)) = ∅ := by
      ext i
      simp [pays, p, hp]
    simp [hz, triangle, p, hp]

theorem plateau_total :
    2 * (↑(∑ i : BlockIndex, if plateau i then ∑ z, charge (k := cap i.1.val) i z else 0) : ℤ) ≤
      ∑ z : Column, triangle z := by
  let f : BlockIndex → Column → ℤ := fun i z =>
    if plateau i ∧ pays (k := cap i.1.val) i z then 1 else 0
  have hwrite (i : BlockIndex) :
      ((if plateau i then ∑ z, charge (k := cap i.1.val) i z else 0 : ℕ) : ℤ) =
        ∑ z, f i z := by
    by_cases hp : plateau i
    · simp only [hp, if_true, Nat.cast_sum]
      apply sum_congr rfl
      intro z _
      by_cases hq : pays (k := cap i.1.val) i z <;> simp [f,charge,hp,hq]
    · simp [f,hp]
  push_cast only [Nat.cast_sum]
  simp_rw [hwrite]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro z _
  have he : (∑ i : BlockIndex, f i z) = ((plateauRows z).card : ℤ) :=
    (natCast_card_filter (fun i : BlockIndex => plateau i ∧ pays (k := cap i.1.val) i z) univ).symm
  rw [he]
  exact plateauRows_card_le_on univ z

end ExpandedTaper6970

end ZMerged_Z6970ExpandedPlateau

section ZMerged_Z6970ExpandedRankCombine
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ExpandedTaper6970

private theorem close_budget (a b d : ℕ) (hx : d ≤ a+b)
    (ha : 2*(a : ℤ) ≤ 277161303086208) (hb : b ≤ 220096817716710) :
    d ≤ 358677469259814 := by omega

private theorem choose_debit (atFull inPlateau : Prop) [Decidable atFull] [Decidable inPlateau]
    (r p : ℕ) (h : inPlateau → atFull) :
    (if atFull then min r p else r) ≤
      (if inPlateau then p else 0) + (if inPlateau then 0 else r) := by
  by_cases hp : inPlateau
  · simpa only [if_pos hp,if_pos (h hp),Nat.add_zero] using min_le_right r p
  · by_cases hq : atFull
    · simpa only [if_neg hp,if_pos hq,Nat.zero_add] using min_le_left r p
    · simp only [if_neg hp,if_neg hq,Nat.zero_add,le_refl]

private theorem debit_le_split (i : BlockIndex) :
    debit i ≤
      (if plateau i then ∑ z, ExpandedPivotOpt6970.charge (k := cap i.1.val) i z else 0) +
      (if plateau i then 0 else bound (cap i.1.val) i (power i)) := by
  have hk : plateau i → residualDegree (cap i.1.val) i = 1679 := by
    intro hi
    have h : 1679 ≤ i.1.val ∧ i.1.val < 3514 := hi
    simp only [residualDegree,cap,if_pos h.2,Nat.min_eq_right h.1]
  exact choose_debit (residualDegree (cap i.1.val) i = 1679) (plateau i)
    (bound (cap i.1.val) i (power i))
    (∑ z, ExpandedPivotOpt6970.charge (k := cap i.1.val) i z) hk

private theorem sum_debit_le_split (rows : Finset BlockIndex) :
    (∑ i ∈ rows, debit i) ≤
      (∑ i ∈ rows, if plateau i then ∑ z, ExpandedPivotOpt6970.charge (k := cap i.1.val) i z else 0) +
      ∑ i ∈ rows, if plateau i then 0 else bound (cap i.1.val) i (power i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => debit_le_split i

theorem rank_budget_of_certificates
    (hp : (∑ z : ExpandedPivotOpt6970.Column, triangle z) ≤ 277161303086208)
    (hr : TaperBudget.sumRange remainderRow 4025 ≤ 220096817716710) :
    (∑ i : BlockIndex, debit i) ≤ 358677469259814 := by
  exact close_budget _ _ _ (sum_debit_le_split Finset.univ)
    (plateau_total.trans hp) (remainder_total.trans_le hr)

end ExpandedTaper6970

end ZMerged_Z6970ExpandedRankCombine

section ZMerged_Z6970ExpandedRemainderData
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 0

namespace ExpandedTaper6970

private theorem joinRemainder (lo a b mid len x y z : ℕ)
    (hm : lo+a=mid) (hl : a+b=len) (hz : x+y=z)
    (hx : remainderChunk lo a ≤ x) (hy : remainderChunk mid b ≤ y) :
    remainderChunk lo len ≤ z := by
  rw [← hl,remainderChunk_add,hm,← hz]
  exact Nat.add_le_add hx hy

private theorem remainderChunk_zero_lo (n : ℕ) :
    remainderChunk 0 n = TaperBudget.sumRange remainderRow n := by
  unfold remainderChunk
  have h : (fun q => remainderRow (0+q)) = remainderRow := by
    funext q
    rw [Nat.zero_add]
  rw [h]

private theorem rem96_288 : remainderChunk 96 192 ≤ 799790750784 :=
  joinRemainder 96 96 96 192 192 155296549920 644494200864 799790750784
    (by decide) (by decide) (by decide) rem96_192 rem192_288

private theorem rem0_288 : remainderChunk 0 288 ≤ 810797786208 :=
  joinRemainder 0 96 192 96 288 11007035424 799790750784 810797786208
    (by decide) (by decide) (by decide) rem0_96 rem96_288

private theorem rem288_480 : remainderChunk 288 192 ≤ 5049771060288 :=
  joinRemainder 288 96 96 384 192 1667834401824 3381936658464 5049771060288
    (by decide) (by decide) (by decide) rem288_384 rem384_480

private theorem rem480_672 : remainderChunk 480 192 ≤ 15151511218334 :=
  joinRemainder 480 96 96 576 192 5907337336121 9244173882213 15151511218334
    (by decide) (by decide) (by decide) rem480_576 rem576_672

private theorem rem288_672 : remainderChunk 288 384 ≤ 20201282278622 :=
  joinRemainder 288 192 192 480 384 5049771060288 15151511218334 20201282278622
    (by decide) (by decide) (by decide) rem288_480 rem480_672

private theorem rem0_672 : remainderChunk 0 672 ≤ 21012080064830 :=
  joinRemainder 0 288 384 288 672 810797786208 20201282278622 21012080064830
    (by decide) (by decide) (by decide) rem0_288 rem288_672

private theorem rem768_960 : remainderChunk 768 192 ≤ 35218171894578 :=
  joinRemainder 768 96 96 864 192 16362498288108 18855673606470 35218171894578
    (by decide) (by decide) (by decide) rem768_864 rem864_960

private theorem rem672_960 : remainderChunk 672 288 ≤ 48192019919893 :=
  joinRemainder 672 96 192 768 288 12973848025315 35218171894578 48192019919893
    (by decide) (by decide) (by decide) rem672_768 rem768_960

private theorem rem960_1152 : remainderChunk 960 192 ≤ 41502324951159 :=
  joinRemainder 960 96 96 1056 192 20384531077536 21117793873623 41502324951159
    (by decide) (by decide) (by decide) rem960_1056 rem1056_1152

private theorem rem1152_1344 : remainderChunk 1152 192 ≤ 42047706202026 :=
  joinRemainder 1152 96 96 1248 192 21217664767672 20830041434354 42047706202026
    (by decide) (by decide) (by decide) rem1152_1248 rem1248_1344

private theorem rem960_1344 : remainderChunk 960 384 ≤ 83550031153185 :=
  joinRemainder 960 192 192 1152 384 41502324951159 42047706202026 83550031153185
    (by decide) (by decide) (by decide) rem960_1152 rem1152_1344

private theorem rem672_1344 : remainderChunk 672 672 ≤ 131742051073078 :=
  joinRemainder 672 288 384 960 672 48192019919893 83550031153185 131742051073078
    (by decide) (by decide) (by decide) rem672_960 rem960_1344

private theorem rem0_1344 : remainderChunk 0 1344 ≤ 152754131137908 :=
  joinRemainder 0 672 672 672 1344 21012080064830 131742051073078 152754131137908
    (by decide) (by decide) (by decide) rem0_672 rem672_1344

private theorem rem1440_1632 : remainderChunk 1440 192 ≤ 37055016628370 :=
  joinRemainder 1440 96 96 1536 192 19094994680055 17960021948315 37055016628370
    (by decide) (by decide) (by decide) rem1440_1536 rem1536_1632

private theorem rem1344_1632 : remainderChunk 1344 288 ≤ 57139567069522 :=
  joinRemainder 1344 96 192 1440 288 20084550441152 37055016628370 57139567069522
    (by decide) (by decide) (by decide) rem1344_1440 rem1440_1632

private theorem rem1632_3514 : remainderChunk 1632 1882 ≤ 8357536961092 :=
  joinRemainder 1632 47 1835 1679 1882 8357536961092 0 8357536961092
    (by decide) (by decide) (by decide) rem1632_1679 (le_of_eq remainderChunk_plateau)

private theorem rem3514_3521 : remainderChunk 3514 7 ≤ 66124452774 :=
  joinRemainder 3514 4 3 3518 7 37974636449 28149816325 66124452774
    (by decide) (by decide) (by decide) rem3514_3518 rem3518_3521

private theorem rem1632_3521 : remainderChunk 1632 1889 ≤ 8423661413866 :=
  joinRemainder 1632 1882 7 3514 1889 8357536961092 66124452774 8423661413866
    (by decide) (by decide) (by decide) rem1632_3514 rem3514_3521

private theorem rem1344_3521 : remainderChunk 1344 2177 ≤ 65563228483388 :=
  joinRemainder 1344 288 1889 1632 2177 57139567069522 8423661413866 65563228483388
    (by decide) (by decide) (by decide) rem1344_1632 rem1632_3521

private theorem rem3521_3527 : remainderChunk 3521 6 ≤ 55454392097 :=
  joinRemainder 3521 3 3 3524 6 27867584895 27586807202 55454392097
    (by decide) (by decide) (by decide) rem3521_3524 rem3524_3527

private theorem rem3527_3533 : remainderChunk 3527 6 ≤ 54337099668 :=
  joinRemainder 3527 3 3 3530 6 27307485468 27029614200 54337099668
    (by decide) (by decide) (by decide) rem3527_3530 rem3530_3533

private theorem rem3521_3533 : remainderChunk 3521 12 ≤ 109791491765 :=
  joinRemainder 3521 6 6 3527 12 55454392097 54337099668 109791491765
    (by decide) (by decide) (by decide) rem3521_3527 rem3527_3533

private theorem rem3533_3539 : remainderChunk 3533 6 ≤ 53230649761 :=
  joinRemainder 3533 3 3 3536 6 26753190966 26477458795 53230649761
    (by decide) (by decide) (by decide) rem3533_3536 rem3536_3539

private theorem rem3539_3545 : remainderChunk 3539 6 ≤ 52132459700 :=
  joinRemainder 3539 3 3 3542 6 26202334984 25930124716 52132459700
    (by decide) (by decide) (by decide) rem3539_3542 rem3542_3545

private theorem rem3533_3545 : remainderChunk 3533 12 ≤ 105363109461 :=
  joinRemainder 3533 6 6 3539 12 53230649761 52132459700 105363109461
    (by decide) (by decide) (by decide) rem3533_3539 rem3539_3545

private theorem rem3521_3545 : remainderChunk 3521 24 ≤ 215154601226 :=
  joinRemainder 3521 12 12 3533 24 109791491765 105363109461 215154601226
    (by decide) (by decide) (by decide) rem3521_3533 rem3533_3545

private theorem rem1344_3545 : remainderChunk 1344 2201 ≤ 65778383084614 :=
  joinRemainder 1344 2177 24 3521 2201 65563228483388 215154601226 65778383084614
    (by decide) (by decide) (by decide) rem1344_3521 rem3521_3545

private theorem rem0_3545 : remainderChunk 0 3545 ≤ 218532514222522 :=
  joinRemainder 0 1344 2201 1344 3545 152754131137908 65778383084614 218532514222522
    (by decide) (by decide) (by decide) rem0_1344 rem1344_3545

private theorem rem3548_3554 : remainderChunk 3548 6 ≤ 50512059584 :=
  joinRemainder 3548 3 3 3551 6 25389994295 25122065289 50512059584
    (by decide) (by decide) (by decide) rem3548_3551 rem3551_3554

private theorem rem3545_3554 : remainderChunk 3545 9 ≤ 76171403382 :=
  joinRemainder 3545 3 6 3548 9 25659343798 50512059584 76171403382
    (by decide) (by decide) (by decide) rem3545_3548 rem3548_3554

private theorem rem3554_3560 : remainderChunk 3554 6 ≤ 49446023922 :=
  joinRemainder 3554 3 3 3557 6 24855559537 24590464385 49446023922
    (by decide) (by decide) (by decide) rem3554_3557 rem3557_3560

private theorem rem3560_3566 : remainderChunk 3560 6 ≤ 48387928794 :=
  joinRemainder 3560 3 3 3563 6 24326783361 24061145433 48387928794
    (by decide) (by decide) (by decide) rem3560_3563 rem3563_3566

private theorem rem3554_3566 : remainderChunk 3554 12 ≤ 97833952716 :=
  joinRemainder 3554 6 6 3560 12 49446023922 48387928794 97833952716
    (by decide) (by decide) (by decide) rem3554_3560 rem3560_3566

private theorem rem3545_3566 : remainderChunk 3545 21 ≤ 174005356098 :=
  joinRemainder 3545 9 12 3554 21 76171403382 97833952716 174005356098
    (by decide) (by decide) (by decide) rem3545_3554 rem3554_3566

private theorem rem3569_3575 : remainderChunk 3569 6 ≤ 46822821013 :=
  joinRemainder 3569 3 3 3572 6 23540523418 23282297595 46822821013
    (by decide) (by decide) (by decide) rem3569_3572 rem3572_3575

private theorem rem3566_3575 : remainderChunk 3566 9 ≤ 70622958945 :=
  joinRemainder 3566 3 6 3569 9 23800137932 46822821013 70622958945
    (by decide) (by decide) (by decide) rem3566_3569 rem3569_3575

private theorem rem3575_3581 : remainderChunk 3575 6 ≤ 45795443237 :=
  joinRemainder 3575 3 3 3578 6 23025454320 22769988917 45795443237
    (by decide) (by decide) (by decide) rem3575_3578 rem3578_3581

private theorem rem3581_3587 : remainderChunk 3581 6 ≤ 44779064813 :=
  joinRemainder 3581 3 3 3584 6 22515895472 22263169341 44779064813
    (by decide) (by decide) (by decide) rem3581_3584 rem3584_3587

private theorem rem3575_3587 : remainderChunk 3575 12 ≤ 90574508050 :=
  joinRemainder 3575 6 6 3581 12 45795443237 44779064813 90574508050
    (by decide) (by decide) (by decide) rem3575_3581 rem3581_3587

private theorem rem3566_3587 : remainderChunk 3566 21 ≤ 161197466995 :=
  joinRemainder 3566 9 12 3575 21 70622958945 90574508050 161197466995
    (by decide) (by decide) (by decide) rem3566_3575 rem3575_3587

private theorem rem3545_3587 : remainderChunk 3545 42 ≤ 335202823093 :=
  joinRemainder 3545 21 21 3566 42 174005356098 161197466995 335202823093
    (by decide) (by decide) (by decide) rem3545_3566 rem3566_3587

private theorem rem3590_3596 : remainderChunk 3590 6 ≤ 43265550743 :=
  joinRemainder 3590 3 3 3593 6 21757170307 21508380436 43265550743
    (by decide) (by decide) (by decide) rem3590_3593 rem3593_3596

private theorem rem3587_3596 : remainderChunk 3587 9 ≤ 65274348939 :=
  joinRemainder 3587 3 6 3590 9 22008798196 43265550743 65274348939
    (by decide) (by decide) (by decide) rem3587_3590 rem3590_3596

private theorem rem3596_3602 : remainderChunk 3596 6 ≤ 42275769304 :=
  joinRemainder 3596 3 3 3599 6 21260931731 21014837573 42275769304
    (by decide) (by decide) (by decide) rem3596_3599 rem3599_3602

private theorem rem3602_3608 : remainderChunk 3602 6 ≤ 41296764211 :=
  joinRemainder 3602 3 3 3605 6 20770083726 20526680485 41296764211
    (by decide) (by decide) (by decide) rem3602_3605 rem3605_3608

private theorem rem3596_3608 : remainderChunk 3596 12 ≤ 83572533515 :=
  joinRemainder 3596 6 6 3602 12 42275769304 41296764211 83572533515
    (by decide) (by decide) (by decide) rem3596_3602 rem3602_3608

private theorem rem3587_3608 : remainderChunk 3587 21 ≤ 148846882454 :=
  joinRemainder 3587 9 12 3596 21 65274348939 83572533515 148846882454
    (by decide) (by decide) (by decide) rem3587_3596 rem3596_3608

private theorem rem3608_3614 : remainderChunk 3608 6 ≤ 40326571519 :=
  joinRemainder 3608 3 3 3611 6 20284607296 20041964223 40326571519
    (by decide) (by decide) (by decide) rem3608_3611 rem3611_3614

private theorem rem3614_3620 : remainderChunk 3614 6 ≤ 39359053663 :=
  joinRemainder 3614 3 3 3617 6 19798641410 19560412253 39359053663
    (by decide) (by decide) (by decide) rem3614_3617 rem3617_3620

private theorem rem3608_3620 : remainderChunk 3608 12 ≤ 79685625182 :=
  joinRemainder 3608 6 6 3614 12 40326571519 39359053663 79685625182
    (by decide) (by decide) (by decide) rem3608_3614 rem3614_3620

private theorem rem3620_3626 : remainderChunk 3620 6 ≤ 38411412316 :=
  joinRemainder 3620 3 3 3623 6 19323502996 19087909320 38411412316
    (by decide) (by decide) (by decide) rem3620_3623 rem3623_3626

private theorem rem3626_3632 : remainderChunk 3626 6 ≤ 37474281745 :=
  joinRemainder 3626 3 3 3629 6 18853627677 18620654068 37474281745
    (by decide) (by decide) (by decide) rem3626_3629 rem3629_3632

private theorem rem3620_3632 : remainderChunk 3620 12 ≤ 75885694061 :=
  joinRemainder 3620 6 6 3626 12 38411412316 37474281745 75885694061
    (by decide) (by decide) (by decide) rem3620_3626 rem3626_3632

private theorem rem3608_3632 : remainderChunk 3608 24 ≤ 155571319243 :=
  joinRemainder 3608 12 12 3620 24 79685625182 75885694061 155571319243
    (by decide) (by decide) (by decide) rem3608_3620 rem3620_3632

private theorem rem3587_3632 : remainderChunk 3587 45 ≤ 304418201697 :=
  joinRemainder 3587 21 24 3608 45 148846882454 155571319243 304418201697
    (by decide) (by decide) (by decide) rem3587_3608 rem3608_3632

private theorem rem3545_3632 : remainderChunk 3545 87 ≤ 639621024790 :=
  joinRemainder 3545 42 45 3587 87 335202823093 304418201697 639621024790
    (by decide) (by decide) (by decide) rem3545_3587 rem3587_3632

private theorem rem0_3632 : remainderChunk 0 3632 ≤ 219172135247312 :=
  joinRemainder 0 3545 87 3545 3632 218532514222522 639621024790 219172135247312
    (by decide) (by decide) (by decide) rem0_3545 rem3545_3632

private theorem rem3635_3642 : remainderChunk 3635 7 ≤ 42004543047 :=
  joinRemainder 3635 3 4 3638 7 18158617592 23845925455 42004543047
    (by decide) (by decide) (by decide) rem3635_3638 rem3638_3642

private theorem rem3632_3642 : remainderChunk 3632 10 ≤ 60393528314 :=
  joinRemainder 3632 3 7 3635 10 18388985267 42004543047 60393528314
    (by decide) (by decide) (by decide) rem3632_3635 rem3635_3642

private theorem rem3642_3650 : remainderChunk 3642 8 ≤ 46481621966 :=
  joinRemainder 3642 4 4 3646 8 23441495820 23040126146 46481621966
    (by decide) (by decide) (by decide) rem3642_3646 rem3646_3650

private theorem rem3650_3658 : remainderChunk 3650 8 ≤ 44888343300 :=
  joinRemainder 3650 4 4 3654 8 22641808335 22246534965 44888343300
    (by decide) (by decide) (by decide) rem3650_3654 rem3654_3658

private theorem rem3642_3658 : remainderChunk 3642 16 ≤ 91369965266 :=
  joinRemainder 3642 8 8 3650 16 46481621966 44888343300 91369965266
    (by decide) (by decide) (by decide) rem3642_3650 rem3650_3658

private theorem rem3632_3658 : remainderChunk 3632 26 ≤ 151763493580 :=
  joinRemainder 3632 10 16 3642 26 60393528314 91369965266 151763493580
    (by decide) (by decide) (by decide) rem3632_3642 rem3642_3658

private theorem rem3662_3670 : remainderChunk 3662 8 ≤ 42524323710 :=
  joinRemainder 3662 4 4 3666 8 21456755654 21067568056 42524323710
    (by decide) (by decide) (by decide) rem3662_3666 rem3666_3670

private theorem rem3658_3670 : remainderChunk 3658 12 ≤ 64378623003 :=
  joinRemainder 3658 4 8 3662 12 21854299293 42524323710 64378623003
    (by decide) (by decide) (by decide) rem3658_3662 rem3662_3670

private theorem rem3670_3678 : remainderChunk 3670 8 ≤ 40987918592 :=
  joinRemainder 3670 4 4 3674 8 20684155796 20303762796 40987918592
    (by decide) (by decide) (by decide) rem3670_3674 rem3674_3678

private theorem rem3678_3686 : remainderChunk 3678 8 ≤ 39478408461 :=
  joinRemainder 3678 4 4 3682 8 19926385887 19552022574 39478408461
    (by decide) (by decide) (by decide) rem3678_3682 rem3682_3686

private theorem rem3670_3686 : remainderChunk 3670 16 ≤ 80466327053 :=
  joinRemainder 3670 8 8 3678 16 40987918592 39478408461 80466327053
    (by decide) (by decide) (by decide) rem3670_3678 rem3678_3686

private theorem rem3658_3686 : remainderChunk 3658 28 ≤ 144844950056 :=
  joinRemainder 3658 12 16 3670 28 64378623003 80466327053 144844950056
    (by decide) (by decide) (by decide) rem3658_3670 rem3670_3686

private theorem rem3632_3686 : remainderChunk 3632 54 ≤ 296608443636 :=
  joinRemainder 3632 26 28 3658 54 151763493580 144844950056 296608443636
    (by decide) (by decide) (by decide) rem3632_3658 rem3658_3686

private theorem rem3690_3698 : remainderChunk 3690 8 ≤ 37233184076 :=
  joinRemainder 3690 4 4 3694 8 18799378755 18433805321 37233184076
    (by decide) (by decide) (by decide) rem3690_3694 rem3694_3698

private theorem rem3686_3698 : remainderChunk 3686 12 ≤ 56407471335 :=
  joinRemainder 3686 4 8 3690 12 19174287259 37233184076 56407471335
    (by decide) (by decide) (by decide) rem3686_3690 rem3690_3698

private theorem rem3698_3706 : remainderChunk 3698 8 ≤ 35782945457 :=
  joinRemainder 3698 4 4 3702 8 18071245372 17711700085 35782945457
    (by decide) (by decide) (by decide) rem3698_3702 rem3702_3706

private theorem rem3706_3714 : remainderChunk 3706 8 ≤ 34353258811 :=
  joinRemainder 3706 4 4 3710 8 17355171341 16998087470 34353258811
    (by decide) (by decide) (by decide) rem3706_3710 rem3710_3714

private theorem rem3698_3714 : remainderChunk 3698 16 ≤ 70136204268 :=
  joinRemainder 3698 8 8 3706 16 35782945457 34353258811 70136204268
    (by decide) (by decide) (by decide) rem3698_3706 rem3706_3714

private theorem rem3686_3714 : remainderChunk 3686 28 ≤ 126543675603 :=
  joinRemainder 3686 12 16 3698 28 56407471335 70136204268 126543675603
    (by decide) (by decide) (by decide) rem3686_3698 rem3698_3714

private theorem rem3714_3723 : remainderChunk 3714 9 ≤ 36944134342 :=
  joinRemainder 3714 4 5 3718 9 16636758446 20307375896 36944134342
    (by decide) (by decide) (by decide) rem3714_3718 rem3718_3723

private theorem rem3723_3733 : remainderChunk 3723 10 ≤ 39008725965 :=
  joinRemainder 3723 5 5 3728 10 19770052684 19238673281 39008725965
    (by decide) (by decide) (by decide) rem3723_3728 rem3728_3733

private theorem rem3714_3733 : remainderChunk 3714 19 ≤ 75952860307 :=
  joinRemainder 3714 9 10 3723 19 36944134342 39008725965 75952860307
    (by decide) (by decide) (by decide) rem3714_3723 rem3723_3733

private theorem rem3733_3743 : remainderChunk 3733 10 ≤ 36887321813 :=
  joinRemainder 3733 5 5 3738 10 18713253573 18174068240 36887321813
    (by decide) (by decide) (by decide) rem3733_3738 rem3738_3743

private theorem rem3743_3753 : remainderChunk 3743 10 ≤ 34812927845 :=
  joinRemainder 3743 5 5 3748 10 17660312675 17152615170 34812927845
    (by decide) (by decide) (by decide) rem3743_3748 rem3748_3753

private theorem rem3733_3753 : remainderChunk 3733 20 ≤ 71700249658 :=
  joinRemainder 3733 10 10 3743 20 36887321813 34812927845 71700249658
    (by decide) (by decide) (by decide) rem3733_3743 rem3743_3753

private theorem rem3714_3753 : remainderChunk 3714 39 ≤ 147653109965 :=
  joinRemainder 3714 19 20 3733 39 75952860307 71700249658 147653109965
    (by decide) (by decide) (by decide) rem3714_3733 rem3733_3753

private theorem rem3686_3753 : remainderChunk 3686 67 ≤ 274196785568 :=
  joinRemainder 3686 28 39 3714 67 126543675603 147653109965 274196785568
    (by decide) (by decide) (by decide) rem3686_3714 rem3714_3753

private theorem rem3632_3753 : remainderChunk 3632 121 ≤ 570805229204 :=
  joinRemainder 3632 54 67 3686 121 296608443636 274196785568 570805229204
    (by decide) (by decide) (by decide) rem3632_3686 rem3686_3753

private theorem rem3758_3768 : remainderChunk 3758 10 ≤ 31800134349 :=
  joinRemainder 3758 5 5 3763 10 16155392780 15644741569 31800134349
    (by decide) (by decide) (by decide) rem3758_3763 rem3763_3768

private theorem rem3753_3768 : remainderChunk 3753 15 ≤ 48451082161 :=
  joinRemainder 3753 5 10 3758 15 16650947812 31800134349 48451082161
    (by decide) (by decide) (by decide) rem3753_3758 rem3758_3768

private theorem rem3768_3779 : remainderChunk 3768 11 ≤ 32725059898 :=
  joinRemainder 3768 5 6 3773 11 15161192363 17563867535 32725059898
    (by decide) (by decide) (by decide) rem3768_3773 rem3773_3779

private theorem rem3779_3791 : remainderChunk 3779 12 ≤ 33095310631 :=
  joinRemainder 3779 6 6 3785 12 16887246220 16208064411 33095310631
    (by decide) (by decide) (by decide) rem3779_3785 rem3785_3791

private theorem rem3768_3791 : remainderChunk 3768 23 ≤ 65820370529 :=
  joinRemainder 3768 11 12 3779 23 32725059898 33095310631 65820370529
    (by decide) (by decide) (by decide) rem3768_3779 rem3779_3791

private theorem rem3753_3791 : remainderChunk 3753 38 ≤ 114271452690 :=
  joinRemainder 3753 15 23 3768 38 48451082161 65820370529 114271452690
    (by decide) (by decide) (by decide) rem3753_3768 rem3768_3791

private theorem rem3797_3809 : remainderChunk 3797 12 ≤ 29158365070 :=
  joinRemainder 3797 6 6 3803 12 14895620889 14262744181 29158365070
    (by decide) (by decide) (by decide) rem3797_3803 rem3803_3809

private theorem rem3791_3809 : remainderChunk 3791 18 ≤ 44698015831 :=
  joinRemainder 3791 6 12 3797 18 15539650761 29158365070 44698015831
    (by decide) (by decide) (by decide) rem3791_3797 rem3797_3809

private theorem rem3809_3823 : remainderChunk 3809 14 ≤ 30835738085 :=
  joinRemainder 3809 7 7 3816 14 15841168227 14994569858 30835738085
    (by decide) (by decide) (by decide) rem3809_3816 rem3816_3823

private theorem rem3823_3837 : remainderChunk 3823 14 ≤ 27578039893 :=
  joinRemainder 3823 7 7 3830 14 14184686812 13393353081 27578039893
    (by decide) (by decide) (by decide) rem3823_3830 rem3830_3837

private theorem rem3809_3837 : remainderChunk 3809 28 ≤ 58413777978 :=
  joinRemainder 3809 14 14 3823 28 30835738085 27578039893 58413777978
    (by decide) (by decide) (by decide) rem3809_3823 rem3823_3837

private theorem rem3791_3837 : remainderChunk 3791 46 ≤ 103111793809 :=
  joinRemainder 3791 18 28 3809 46 44698015831 58413777978 103111793809
    (by decide) (by decide) (by decide) rem3791_3809 rem3809_3837

private theorem rem3753_3837 : remainderChunk 3753 84 ≤ 217383246499 :=
  joinRemainder 3753 38 46 3791 84 114271452690 103111793809 217383246499
    (by decide) (by decide) (by decide) rem3753_3791 rem3791_3837

private theorem rem3845_3861 : remainderChunk 3845 16 ≤ 25736030148 :=
  joinRemainder 3845 8 8 3853 16 13343796242 12392233906 25736030148
    (by decide) (by decide) (by decide) rem3845_3853 rem3853_3861

private theorem rem3837_3861 : remainderChunk 3837 24 ≤ 40065063383 :=
  joinRemainder 3837 8 16 3845 24 14329033235 25736030148 40065063383
    (by decide) (by decide) (by decide) rem3837_3845 rem3845_3861

private theorem rem3861_3879 : remainderChunk 3861 18 ≤ 24483241704 :=
  joinRemainder 3861 9 9 3870 18 12808188777 11675052927 24483241704
    (by decide) (by decide) (by decide) rem3861_3870 rem3870_3879

private theorem rem3879_3899 : remainderChunk 3879 20 ≤ 22093946548 :=
  joinRemainder 3879 10 10 3889 20 11702938776 10391007772 22093946548
    (by decide) (by decide) (by decide) rem3879_3889 rem3889_3899

private theorem rem3861_3899 : remainderChunk 3861 38 ≤ 46577188252 :=
  joinRemainder 3861 18 20 3879 38 24483241704 22093946548 46577188252
    (by decide) (by decide) (by decide) rem3861_3879 rem3879_3899

private theorem rem3837_3899 : remainderChunk 3837 62 ≤ 86642251635 :=
  joinRemainder 3837 24 38 3861 62 40065063383 46577188252 86642251635
    (by decide) (by decide) (by decide) rem3837_3861 rem3861_3899

private theorem rem3899_3922 : remainderChunk 3899 23 ≤ 19384828260 :=
  joinRemainder 3899 11 12 3910 23 10037455957 9347372303 19384828260
    (by decide) (by decide) (by decide) rem3899_3910 rem3910_3922

private theorem rem3922_3952 : remainderChunk 3922 30 ≤ 16906145312 :=
  joinRemainder 3922 14 16 3936 30 8979722220 7926423092 16906145312
    (by decide) (by decide) (by decide) rem3922_3936 rem3936_3952

private theorem rem3899_3952 : remainderChunk 3899 53 ≤ 36290973572 :=
  joinRemainder 3899 23 30 3922 53 19384828260 16906145312 36290973572
    (by decide) (by decide) (by decide) rem3899_3922 rem3922_3952

private theorem rem3952_3997 : remainderChunk 3952 45 ≤ 11681618316 :=
  joinRemainder 3952 19 26 3971 45 6617484546 5064133770 11681618316
    (by decide) (by decide) (by decide) rem3952_3971 rem3971_3997

private theorem rem3997_4025 : remainderChunk 3997 28 ≤ 1879150172 :=
  joinRemainder 3997 26 2 4023 28 1826926878 52223294 1879150172
    (by decide) (by decide) (by decide) rem3997_4023 rem4023_4025

private theorem rem3952_4025 : remainderChunk 3952 73 ≤ 13560768488 :=
  joinRemainder 3952 45 28 3997 73 11681618316 1879150172 13560768488
    (by decide) (by decide) (by decide) rem3952_3997 rem3997_4025

private theorem rem3899_4025 : remainderChunk 3899 126 ≤ 49851742060 :=
  joinRemainder 3899 53 73 3952 126 36290973572 13560768488 49851742060
    (by decide) (by decide) (by decide) rem3899_3952 rem3952_4025

private theorem rem3837_4025 : remainderChunk 3837 188 ≤ 136493993695 :=
  joinRemainder 3837 62 126 3899 188 86642251635 49851742060 136493993695
    (by decide) (by decide) (by decide) rem3837_3899 rem3899_4025

private theorem rem3753_4025 : remainderChunk 3753 272 ≤ 353877240194 :=
  joinRemainder 3753 84 188 3837 272 217383246499 136493993695 353877240194
    (by decide) (by decide) (by decide) rem3753_3837 rem3837_4025

private theorem rem3632_4025 : remainderChunk 3632 393 ≤ 924682469398 :=
  joinRemainder 3632 121 272 3753 393 570805229204 353877240194 924682469398
    (by decide) (by decide) (by decide) rem3632_3753 rem3753_4025

private theorem rem0_4025 : remainderChunk 0 4025 ≤ 220096817716710 :=
  joinRemainder 0 3632 393 3632 4025 219172135247312 924682469398 220096817716710
    (by decide) (by decide) (by decide) rem0_3632 rem3632_4025

theorem exact_remainder_le : TaperBudget.sumRange remainderRow 4025 ≤ 220096817716710 := by
  rw [← remainderChunk_zero_lo]
  exact rem0_4025

end ExpandedTaper6970

end ZMerged_Z6970ExpandedRemainderData

section ZMerged_Z6970PlateauFastPath
set_option Elab.async false

-- merged module Z6970ExpandedHceilH2307
section Merged_Z6970ExpandedHceilH2307

set_option Elab.async false
set_option autoImplicit false

namespace ExpandedOrderH2307
open ExpandedTaper6970
open scoped BigOperators

theorem hceil_of_plateau
    (hp : (∑ z : ExpandedPivotOpt6970.Column, triangle z) ≤ 277161303086208) :
    layerWidth * (21230822871131 - 1) < sourceRank :=
  certified_hceil (rank_budget_of_certificates hp exact_remainder_le)

end ExpandedOrderH2307

end Merged_Z6970ExpandedHceilH2307

-- merged module Z6970PlateauIntegral
section Merged_Z6970PlateauIntegral

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ExpandedPlateauIntegral6970
open Finset KoalaPiecewiseTriangle KoalaLinearWindow
open scoped BigOperators

def poly (a d : ℤ) (n : ℕ) : ℤ :=
  let k : ℤ := n
  6*k*a*(a+1) + 3*d*(2*a+1)*k*(k-1) + d*d*k*(k-1)*(2*k-1)

theorem poly_eq (a d : ℤ) (n : ℕ) :
    6 * (∑ i ∈ range n, (a+d*(i:ℤ))*(a+d*(i:ℤ)+1)) = poly a d n := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [poly, Nat.cast_succ]
    ring

def clipped (s : Span) (l : Line) : ℤ :=
  let pos := s.keep l
  poly (l.at pos.lo) l.d pos.size / 6

theorem clipped_eq (s : Span) (l : Line) :
    clipped s l = ∑ x ∈ s.finset, Low48PrimaryPivot.twiceTri (l.at x) := by
  rw [split_sum s l (fun x => Low48PrimaryPivot.twiceTri (l.at x))]
  have hn : (∑ x ∈ (s.split l).2.finset, Low48PrimaryPivot.twiceTri (l.at x)) = 0 := by
    apply sum_eq_zero
    intro x hx
    have ht := ((mem_keep _ _ _).mp hx).2
    change 0 ≤ -l.a-1 + (-l.d)*x at ht
    simp only [neg_mul] at ht
    simp [Low48PrimaryPivot.twiceTri, max_eq_left (show l.at x ≤ 0 by unfold Line.at; omega)]
  rw [hn,add_zero]
  change _ = ∑ x ∈ (s.keep l).finset, _
  rw [sum_congr rfl (g := fun x => l.at x * (l.at x + 1)) (by
    intro x hx
    exact congrArg (fun z : ℤ => z*(z+1)) (max_eq_right ((mem_keep _ _ _).mp hx).2))]
  rw [Span.sum_eq_range]
  let pos := s.keep l
  have hv (i : ℕ) : l.at (pos.lo + (i:ℤ)) = l.at pos.lo + l.d*(i:ℤ) := by
    simp [Line.at,mul_add,add_assoc]
  change poly (l.at pos.lo) l.d pos.size / 6 = ∑ i ∈ range pos.size, l.at (pos.lo+(i:ℤ))*(l.at (pos.lo+(i:ℤ))+1)
  simp_rw [hv]
  have h := poly_eq (l.at pos.lo) l.d pos.size
  omega

def delta (z : ℤ) : ℤ :=
  Low48PrimaryPivot.twiceTri z - Low48PrimaryPivot.twiceTri (z-1835)

def bill (s : Span) (l : Line) : ℤ :=
  clipped s l - clipped s ⟨l.a-1835,l.d⟩

theorem bill_eq (s : Span) (l : Line) :
    bill s l = ∑ x ∈ s.finset, delta (l.at x) := by
  unfold bill delta
  rw [clipped_eq,clipped_eq,sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  congr 1
  simp [Line.at]
  ring

def value (v x : ℤ) : List Line → ℤ
  | [] => v
  | k :: ks => value (max v (k.at x)) x ks

def receipt (s : Span) (l : Line) : List Line → ℤ
  | [] => bill s l
  | k :: ks =>
    if s.hi ≤ s.lo then 0 else
      let cut := s.split (l.sub k)
      receipt cut.1 l ks + receipt cut.2 k ks

theorem receipt_eq (s : Span) (l : Line) (ls : List Line) :
    receipt s l ls = ∑ x ∈ s.finset, delta (value (l.at x) x ls) := by
  induction ls generalizing s l with
  | nil => exact bill_eq s l
  | cons k ks ih =>
    by_cases he : s.hi ≤ s.lo
    · have hz : s.finset = ∅ := Finset.Ico_eq_empty_of_le he
      simp [receipt,he,hz]
    simp only [receipt,if_neg he]
    rw [ih,ih,split_sum s (l.sub k) (fun x => delta (value (l.at x) x (k::ks)))]
    congr 1
    · apply sum_congr rfl
      intro x hx
      have ht := ((mem_keep _ _ _).mp hx).2
      change 0 ≤ (l.a-k.a)+(l.d-k.d)*x at ht
      rw [sub_mul] at ht
      have hk : k.at x ≤ l.at x := by unfold Line.at; omega
      simp [value,max_eq_left hk]
    · apply sum_congr rfl
      intro x hx
      have ht := ((mem_keep _ _ _).mp hx).2
      change 0 ≤ -(l.a-k.a)-1 + (-(l.d-k.d))*x at ht
      rw [neg_mul,sub_mul] at ht
      have hk : l.at x ≤ k.at x := by unfold Line.at; omega
      simp [value,max_eq_right hk]

end ExpandedPlateauIntegral6970

end Merged_Z6970PlateauIntegral

-- merged module Z6970PlateauLines
section Merged_Z6970PlateauLines

set_option Elab.async false
set_option autoImplicit false

namespace ExpandedPlateauSum6970
open KoalaPiecewiseTriangle (Line)
open KoalaLinearWindow (Span)
open ExpandedPlateauIntegral6970 (receipt)

def lines (c f r : ℤ) : Line × List Line :=
  let w := 1679-2*c-3*f
  let u := 500-f
  let base := 1321+2*r+c+f-w
  (⟨base-r-min c u,3⟩, [⟨base-(w+c)/2,6⟩, ⟨base-(2*w-r+u)/3,7⟩,
    ⟨base-w+r,8⟩, ⟨base-w+r-u,9⟩, ⟨base-2*w+2*r,12⟩])

def spanLength (c f r : ℕ) : ℕ := (1682 - (r+2*c+3*f))/3

def strip (f c r : ℕ) : ℤ :=
  let n := spanLength c f r
  if n = 0 then 0 else
    let l := lines c f r
    receipt (⟨0,n⟩ : Span) l.1 l.2

def sumN (k : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m+1 => sumN k m + k m

theorem sumN_eq (k : ℕ → ℤ) (n : ℕ) : sumN k n = ∑ i ∈ Finset.range n, k i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,Finset.sum_range_succ,ih]

def column (f c : ℕ) : ℤ := strip f c 0 + strip f c 1 + strip f c 2
def row (f : ℕ) : ℤ := sumN (column f) ((1681-3*f)/2)
def chunk (f len : ℕ) : ℤ := sumN (fun i => row (f+i)) len

theorem chunk_add (f a b : ℕ) : chunk f (a+b) = chunk f a + chunk (f+a) b := by
  simp only [chunk,sumN_eq,Finset.sum_range_add,Nat.add_assoc]

end ExpandedPlateauSum6970

end Merged_Z6970PlateauLines

-- merged module Z6970PlateauGain
section Merged_Z6970PlateauGain

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace ExpandedPlateauSum6970
open ExpandedPivotOpt6970 (Triple)
open KoalaPiecewiseTriangle (Line)

private theorem nat_from_lower {a b : ℕ} (h : ∀ n, n ≤ a ↔ n ≤ b) : a=b :=
  le_antisymm ((h a).mp le_rfl) ((h b).mpr le_rfl)

private theorem gain_closed (w k p q : ℕ) :
    let u := min k (min ((p-w)/2) ((q-w)/3))
    min (w+u) (min (p-u) (q-2*u)) =
      min (w+k) (min p (min q (min ((w+p)/2) ((2*w+q)/3)))) := by
  dsimp only
  apply nat_from_lower
  intro n
  let u := min k (min ((p-w)/2) ((q-w)/3))
  change n ≤ min (w+u) (min (p-u) (q-2*u)) ↔ _
  simp only [le_min_iff]
  have hcup : u ≤ k := min_le_left _ _
  have hp0 : u ≤ (p-w)/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hq0 : u ≤ (q-w)/3 := le_trans (min_le_right _ _) (min_le_right _ _)
  by_cases hp : p < w
  · have hz : u=0 := by omega
    rw [hz]
    omega
  by_cases hq : q < w
  · have hz : u=0 := by omega
    rw [hz]
    omega
  constructor
  · rintro ⟨ha,hb,hc⟩
    omega
  · rintro ⟨hk,hp',hq',hpq,hqq⟩
    have hcap : n-w ≤ u := by
      apply le_min (by omega) (le_min (by omega) (by omega))
    omega

theorem contact_gain (p : Triple) :
    p.contact = p.c+2*p.f+p.room +
      min (p.room + min (min (p.b/3) p.room) (500-p.f))
        (min (p.b+p.c) (min (p.b+(500-p.f))
          (min ((p.room+(p.b+p.c))/2) ((2*p.room+(p.b+(500-p.f)))/3)))) := by
  rw [ExpandedPivotOpt6970.contact_eq_gain]
  exact congrArg (fun z : ℕ => p.c+2*p.f+p.room+z)
    (gain_closed p.room p.fourthCap (p.b+p.c) (p.b+(500-p.f)))

private theorem amin (a b c : ℕ) : a+min b c = min (a+b) (a+c) := by omega
private theorem dmin (a : ℤ) (b c : ℕ) : a-((min b c : ℕ):ℤ) = max (a-b) (a-c) := by omega

theorem exact_argument (c f r x : ℕ) (hr : r < 3) (hf : f ≤ 500)
    (hi : 3*x+r+2*c+3*f ≤ 1679) :
    let p : Triple := ⟨3*x+r,c,f⟩
    let L := lines c f r
    3000+(p.index : ℤ)-(p.contact : ℤ)-1679 = ExpandedPlateauIntegral6970.value (L.1.at x) x L.2 := by
  let p : Triple := ⟨3*x+r,c,f⟩
  let a : ℤ := 1321+(p.index:ℤ)-((p.c+2*p.f+p.room:ℕ):ℤ)
  let w : ℤ := 1679-2*(c:ℤ)-3*(f:ℤ)
  let u : ℤ := 500-(f:ℤ)
  let z : ℤ := 1321+2*(r:ℤ)+c+f-w
  let b := p.b
  let v := p.room
  let C := 500-f
  let pr := fun n : ℕ => a-(n:ℤ)
  let A := pr (v+b/3)
  let B := pr (v+v)
  let D := pr (v+C)
  let E := pr (b+c)
  let F := pr (b+C)
  let G := pr ((v+(b+c))/2)
  let H := pr ((2*v+(b+C))/3)
  change 3000+(p.index:ℤ)-(p.contact:ℤ)-1679 = _
  have form : 3000+(p.index:ℤ)-(p.contact:ℤ)-1679 =
      max (max (max (max (max (max E F) G) H) A) D) B := by
    rw [contact_gain]
    push_cast only [Nat.cast_add]
    have h (t : ℕ) : 3000+(p.index:ℤ)-
        (((p.c:ℤ)+((2*p.f:ℕ):ℤ))+(p.room:ℤ)+(t:ℤ))-1679 = pr t := by
      dsimp [pr,a]
      push_cast
      ring
    rw [h]
    dsimp only [A,B,D,E,F,G,H,pr,b,v,C]
    simp only [amin,dmin]
    simp only [show p.c = c from rfl, show p.f = f from rfl]
    ac_rfl
  have cg : (p.room:ℤ) = w-(3*x+r:ℕ) := by dsimp [p,w,Triple.room,Triple.index];omega
  have ci : (p.index:ℤ) = 3*(x:ℤ)+r+2*c+3*f := by simp [p,Triple.index]
  have hA : A = z-w+r+8*(x:ℤ) := by dsimp [A,pr,a,z,b,v,w,p,Triple.room,Triple.index]; omega
  have hB : B = z-2*w+2*r+12*(x:ℤ) := by dsimp [B,pr,a,z,v,w,p,Triple.room,Triple.index]; omega
  have hD : D = z-w+r-u+9*(x:ℤ) := by dsimp [D,pr,a,z,b,v,u,w,p,C,Triple.room,Triple.index]; omega
  have hEF : max E F = z-r-min (c:ℤ) u+3*(x:ℤ) := by
    dsimp [E,F,pr,a,z,b,v,u,w,p,C,Triple.room,Triple.index]
    omega
  have hG : G = z-(w+c)/2+6*(x:ℤ) := by dsimp [G,pr,a,z,b,v,w,p,Triple.room,Triple.index]; omega
  have hH : H = z-(2*w-r+u)/3+7*(x:ℤ) := by dsimp [H,pr,a,z,b,v,w,u,C,p,Triple.room,Triple.index]; omega
  rw [form,hEF,hG,hH,hA,hD,hB]
  rfl

end ExpandedPlateauSum6970

end Merged_Z6970PlateauGain

-- merged module Z6970PlateauBridge
section Merged_Z6970PlateauBridge

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace ExpandedPlateauSum6970
open ExpandedPivotOpt6970 (Column Triple columnPoint)
open ExpandedTaper6970 (triangle)
open ExpandedPlateauIntegral6970 (value delta receipt_eq)
open KoalaLinearWindow (Span)
open Finset
open scoped BigOperators

private def splitIndex : Fin 3 × Fin 560 ≃ Fin 1680 where
  toFun q := ⟨3*q.2.val+q.1.val,by have := q.1.isLt; have := q.2.isLt; omega⟩
  invFun b := ⟨⟨b.val%3,by omega⟩,⟨b.val/3,by have := b.isLt; omega⟩⟩
  left_inv q := by
    obtain ⟨r,t⟩ := q
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> have := r.isLt <;> omega
  right_inv b := by apply Fin.ext; dsimp; omega

private theorem span_ok (c f r x : ℕ) :
    x < spanLength c f r ↔ 3*x+r+2*c+3*f ≤ 1679 := by
  unfold spanLength
  omega

private theorem cut_sum (n cap : ℕ) (g : ℕ → ℤ) (hn : n ≤ cap) :
    (∑ x : Fin cap, if x.val < n then g x.val else 0) = ∑ x ∈ range n, g x := by
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < n then g x else 0)]
  have hcut : (range cap).filter (fun i => i < n) = range n := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter, hcut]

private theorem residue_eq (f : Fin 501) (c : Fin 840) (r : Fin 3) :
    (∑ x : Fin 560, triangle (f,c,splitIndex (r,x))) = strip f.val c.val r.val := by
  let n := spanLength c.val f.val r.val
  let L := lines c.val f.val r.val
  let g (x : ℕ) := delta (value (L.1.at x) x L.2)
  have hn : n ≤ 560 := by dsimp [n,spanLength]; omega
  have atx (x : Fin 560) : triangle (f,c,splitIndex (r,x)) =
      if x.val < n then g x.val else 0 := by
    have hidx : (columnPoint (f,c,splitIndex (r,x))).index = 3*x.val+r.val+2*c.val+3*f.val := rfl
    by_cases h : x.val < n
    · have bound := (span_ok c.val f.val r.val x.val).mp h
      have fee := exact_argument c.val f.val r.val x.val r.isLt (by have := f.isLt;omega) bound
      let P : Triple := columnPoint (f,c,splitIndex (r,x))
      change 3000+(P.index : ℤ)-(P.contact : ℤ)-1679 = _ at fee
      rw [if_pos h]
      unfold triangle
      dsimp only
      rw [if_pos (hidx.trans_le bound)]
      change Low48PrimaryPivot.twiceTri (3000+(P.index:ℤ)-(P.contact:ℤ)-1679) -
        Low48PrimaryPivot.twiceTri (3000+(P.index:ℤ)-(P.contact:ℤ)-3514) = _
      have he : 3000+(P.index:ℤ)-(P.contact:ℤ)-3514 =
          (3000+(P.index:ℤ)-(P.contact:ℤ)-1679)-1835 := by ring
      rw [he,fee]
      rfl
    · have high : ¬ (columnPoint (f,c,splitIndex (r,x))).index ≤ 1679 := by
        rw [hidx,←span_ok]
        exact h
      simp [triangle,high,h]
  rw [sum_congr rfl (fun x _ => atx x), cut_sum n 560 g hn]
  unfold strip
  by_cases hz : n = 0
  · simp only [show spanLength c.val f.val r.val = 0 from hz,ite_true]
    simp [hz]
  · rw [if_neg hz,receipt_eq,Span.sum_eq_range]
    simp [n,L,g,Span.size]

private theorem inner_eq (f : Fin 501) (c : Fin 840) :
    (∑ b : Fin 1680, triangle (f,c,b)) = column f.val c.val := by
  rw [←splitIndex.sum_comp (fun b => triangle (f,c,b)),Fintype.sum_prod_type]
  simp_rw [residue_eq]
  simp [Fin.sum_univ_succ,column,add_assoc]

theorem global_sum : (∑ q : Column, triangle q) = chunk 0 501 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,inner_eq]
  have outer (f : Fin 501) : (∑ c : Fin 840, column f.val c.val) = row f.val := by
    let n := (1681-3*f.val)/2
    have hn : n ≤ 840 := by dsimp [n]; omega
    have elem (c : Fin 840) : column f.val c.val = if c.val < n then column f.val c.val else 0 := by
      split
      · rfl
      · rename_i h
        have zero (r : ℕ) : spanLength c.val f.val r = 0 := by
          dsimp [n] at h
          unfold spanLength
          omega
        simp [column,strip,zero]
    rw [sum_congr rfl (fun c _ => elem c),cut_sum n 840 (column f.val) hn]
    exact (sumN_eq (column f.val) n).symm
  simp_rw [outer]
  rw [Fin.sum_univ_eq_sum_range (fun x => row x)]
  simp [chunk,sumN_eq]

end ExpandedPlateauSum6970

end Merged_Z6970PlateauBridge

-- merged module Z6970PlateauChunk
section Merged_Z6970PlateauChunk

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem chunk_one (f : ℕ) : chunk f 1 = row f := by simp [chunk,sumN]

theorem join_chunk {f a b : ℕ} {u v : ℤ} (left : chunk f a = u) (right : chunk (f+a) b = v) :
    chunk f (a+b) = u+v := by rw [chunk_add,left,right]

end ExpandedPlateauSum6970

end Merged_Z6970PlateauChunk

-- merged module Z6970PlateauColumnChunk
section Merged_Z6970PlateauColumnChunk
set_option Elab.async false
set_option autoImplicit false

namespace ExpandedPlateauSum6970

def columnChunk (f start len : ℕ) : ℤ := sumN (fun i => column f (start+i)) len


theorem one_from_columns (f : ℕ) : chunk f 1 = columnChunk f 0 ((1681-3*f)/2) := by
  rw [chunk_one]
  simp [row,columnChunk]

end ExpandedPlateauSum6970

end Merged_Z6970PlateauColumnChunk

-- merged module Z6970PlateauEnvelope
section Merged_Z6970PlateauEnvelope

set_option Elab.async false
set_option autoImplicit false

namespace ExpandedPlateauEnvelope6970
open KoalaPiecewiseTriangle (Line)
open KoalaLinearWindow (Span)
open ExpandedPlateauIntegral6970 (poly clipped bill delta)
open ExpandedPlateauSum6970 (sumN spanLength lines)

def cross (l k : Line) : ℤ := -((k.a-l.a)/(k.d-l.d))

def switchAt (bound : ℤ) (l : Line) : List Line → ℤ
  | [] => bound
  | k :: ks => min (cross l k) (switchAt bound l ks)

def clippedFast (lo hi : ℤ) (l : Line) : ℤ :=
  let start := max lo (-(l.a/l.d))
  if hi ≤ start then 0 else poly (l.a + l.d*start) l.d (hi-start).toNat / 6

def billFast (lo hi : ℤ) (l : Line) : ℤ :=
  if hi ≤ lo then 0 else
    clippedFast lo hi l - clippedFast lo hi ⟨l.a-1835,l.d⟩

def integrate (lo hi : ℤ) (l : Line) : List Line → ℤ
  | [] => billFast lo hi l
  | k :: ks =>
    if hi ≤ lo then 0 else
      let t := switchAt hi l (k :: ks)
      billFast lo t l + integrate (max lo t) hi k ks

def strip (f c r : ℕ) : ℤ :=
  let n := spanLength c f r
  if n = 0 then 0 else
    let l := lines c f r
    integrate 0 n l.1 l.2

def column (f c : ℕ) : ℤ := strip f c 0 + strip f c 1 + strip f c 2

def columns (f start len : ℕ) : ℤ := sumN (fun i => column f (start+i)) len

end ExpandedPlateauEnvelope6970

end Merged_Z6970PlateauEnvelope

-- merged module Z6970PlateauNatural
section Merged_Z6970PlateauNatural
set_option Elab.async false

set_option autoImplicit false
namespace ExpandedPlateauNatural6970

structure Ray where
  base : ℕ
  slope : ℕ

def ceiling (n d : ℕ) : ℕ := (n + (d - 1)) / d

def stop (hi : ℕ) (l : Ray) : List Ray → ℕ
  | [] => hi
  | k :: ks => min (ceiling (l.base-k.base) (k.slope-l.slope)) (stop hi l ks)

def polynomial (a d n : ℕ) : ℕ :=
  6*n*a*(a+1) + 3*d*(2*a+1)*n*(n-1) + d*d*n*(n-1)*(2*n-1)

def clipped (offset lo hi : ℕ) (l : Ray) : ℕ :=
  let start := max lo (ceiling (offset-l.base) l.slope)
  if hi ≤ start then 0 else
    polynomial (l.base+l.slope*start-offset) l.slope (hi-start) / 6

def bill (lo hi : ℕ) (l : Ray) : ℕ :=
  if hi ≤ lo then 0 else clipped 10000 lo hi l - clipped 11835 lo hi l

def integrate (lo hi : ℕ) (l : Ray) : List Ray → ℕ
  | [] => bill lo hi l
  | k :: ks => if hi ≤ lo then 0 else
      let t := stop hi l (k::ks)
      bill lo t l + integrate (max lo t) hi k ks

def strip (f c r : ℕ) : ℕ :=
  let n := ExpandedPlateauSum6970.spanLength c f r
  if n = 0 then 0 else
    let w := 1679-2*c-3*f
    let u := 500-f
    let base := 11321+2*r+c+f-w
    integrate 0 n ⟨base-r-min c u,3⟩ [⟨base-(w+c)/2,6⟩, ⟨base-(2*w+u-r)/3,7⟩,
      ⟨base+r-w,8⟩, ⟨base+r-w-u,9⟩, ⟨base+2*r-2*w,12⟩]

def column (f c : ℕ) : ℕ := strip f c 0 + strip f c 1 + strip f c 2

def columns (f start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => columns f start n + column f (start+n)

end ExpandedPlateauNatural6970

end Merged_Z6970PlateauNatural

-- merged module Z6970PlateauEnvelopeFacts
section Merged_Z6970PlateauEnvelopeFacts

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ExpandedPlateauEnvelope6970
open KoalaPiecewiseTriangle (Line)
open KoalaLinearWindow (Span)
open ExpandedPlateauIntegral6970 (poly clipped bill delta value)
open Finset
open scoped BigOperators

theorem crosses (l k : Line) (x : ℤ) (h : l.d < k.d) :
    cross l k ≤ x ↔ l.at x ≤ k.at x := by
  unfold cross
  rw [neg_le, Int.le_ediv_iff_mul_le (show 0 < k.d-l.d by omega), neg_mul,
    mul_sub, mul_comm x k.d, mul_comm x l.d]
  unfold Line.at
  omega

theorem switch_le (hi : ℤ) (l : Line) (ls : List Line) : switchAt hi l ls ≤ hi := by
  induction ls with
  | nil => exact le_rfl
  | cons k ks ih => exact (min_le_right _ _).trans ih

theorem switch_iff (hi x : ℤ) (l : Line) (ls : List Line)
    (hd : ∀ k ∈ ls, l.d < k.d) :
    switchAt hi l ls ≤ x ↔ hi ≤ x ∨ ∃ k ∈ ls, l.at x ≤ k.at x := by
  induction ls with
  | nil => simp [switchAt]
  | cons k ks ih =>
    have h := ih (fun t ht => hd t (List.mem_cons_of_mem _ ht))
    rw [switchAt, min_le_iff, crosses _ _ _ (hd k (by simp)), h]
    constructor
    · rintro (hk | hb | ⟨a,ha,ht⟩)
      · exact Or.inr ⟨k,by simp,hk⟩
      · exact Or.inl hb
      · exact Or.inr ⟨a,List.mem_cons_of_mem _ ha,ht⟩
    · rintro (hb | ⟨a,ha,ht⟩)
      · exact Or.inr (Or.inl hb)
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact Or.inl ht
        · exact Or.inr (Or.inr ⟨a,ha,ht⟩)

def top (x : ℤ) (l : Line) : List Line → ℤ
  | [] => l.at x
  | k :: ks => max (l.at x) (top x k ks)

theorem value_top (v x : ℤ) (l : Line) (ls : List Line) :
    value v x (l :: ls) = max v (top x l ls) := by
  induction ls generalizing v l with
  | nil => rfl
  | cons k ks ih =>
    change value (max v (l.at x)) x (k :: ks) = max v (max (l.at x) (top x k ks))
    rw [ih, max_assoc]

theorem top_le (x v : ℤ) (l : Line) (ls : List Line)
    (h : ∀ a ∈ l :: ls, a.at x ≤ v) : top x l ls ≤ v := by
  induction ls generalizing l with
  | nil => exact h l (by simp)
  | cons k ks ih =>
    exact max_le (h l (by simp)) (ih k (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem le_top (x : ℤ) (l a : Line) (ls : List Line) (ha : a ∈ l :: ls) :
    a.at x ≤ top x l ls := by
  induction ls generalizing l with
  | nil => simp only [List.mem_singleton] at ha; subst a; exact le_rfl
  | cons k ks ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst a; exact le_max_left _ _
    · exact (ih k h).trans (le_max_right _ _)

theorem clipped_fast_eq (lo hi : ℤ) (l : Line) (hd : 0 < l.d) :
    clippedFast lo hi l = clipped (⟨lo,hi⟩ : Span) l := by
  simp only [clippedFast,clipped,Span.keep,if_pos hd,Span.size,Line.at]
  split
  · rename_i h
    have hz : (hi - max lo (-(l.a/l.d))).toNat = 0 := Int.toNat_of_nonpos (by omega)
    simp [hz,poly]
  · rfl

theorem bill_sum (lo hi : ℤ) (l : Line) (hd : 0 < l.d) :
    billFast lo hi l = ∑ x ∈ (⟨lo,hi⟩ : Span).finset, delta (l.at x) := by
  unfold billFast
  split
  · rename_i h
    simp [Span.finset,Ico_eq_empty_of_le h]
  · rw [clipped_fast_eq lo hi l hd, clipped_fast_eq lo hi (⟨l.a-1835,l.d⟩ : Line) hd]
    exact ExpandedPlateauIntegral6970.bill_eq _ _

theorem cut_sum (lo hi t : ℤ) (g : ℤ → ℤ) (h : t ≤ hi) :
    (∑ x ∈ (⟨lo,hi⟩ : Span).finset, g x) =
      (∑ x ∈ (⟨lo,t⟩ : Span).finset, g x) +
      ∑ x ∈ (⟨max lo t,hi⟩ : Span).finset, g x := by
  have hu : Ico lo t ∪ Ico (max lo t) hi = Ico lo hi := by
    ext x
    simp only [mem_union,mem_Ico,max_le_iff]
    omega
  have hd : Disjoint (Ico lo t) (Ico (max lo t) hi) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [mem_Ico,max_le_iff] at hx hy
    omega
  unfold Span.finset
  rw [← hu, sum_union hd]

end ExpandedPlateauEnvelope6970

end Merged_Z6970PlateauEnvelopeFacts

-- merged module Z6970PlateauEnvelopeSound
section Merged_Z6970PlateauEnvelopeSound

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace ExpandedPlateauEnvelope6970
open KoalaPiecewiseTriangle (Line)
open KoalaLinearWindow (Span)
open ExpandedPlateauIntegral6970 (delta value receipt_eq)
open ExpandedPlateauSum6970 (lines sumN spanLength)
open Finset
open scoped BigOperators

theorem integrate_sum (lo hi : ℤ) (l : Line) (ls : List Line)
    (pos : ∀ k ∈ l::ls, 0 < k.d) (ord : (l::ls).Pairwise (fun a b => a.d < b.d)) :
    integrate lo hi l ls = ∑ x ∈ (⟨lo,hi⟩ : Span).finset, delta (top x l ls) := by
  induction ls generalizing lo hi l with
  | nil => exact bill_sum lo hi l (pos l (by simp))
  | cons k ks ih =>
    by_cases empty : hi ≤ lo
    · simp [integrate,empty,Span.finset,Ico_eq_empty_of_le empty]
    let t := switchAt hi l (k::ks)
    obtain ⟨higher,sorted⟩ := List.pairwise_cons.mp ord
    have boundary (x : ℤ) := switch_iff hi x l (k::ks) higher
    have left (x : ℤ) (hx : x ∈ (⟨lo,t⟩ : Span).finset) :
        top x l (k::ks) = l.at x := by
      apply max_eq_left
      apply top_le
      intro a ha
      by_contra! h
      have passed : t ≤ x := (boundary x).mpr (Or.inr ⟨a,ha,h.le⟩)
      have before : x < t := (mem_Ico.mp hx).2
      exact (not_lt_of_ge passed) before
    have right (x : ℤ) (hx : x ∈ (⟨max lo t,hi⟩ : Span).finset) :
        top x l (k::ks) = top x k ks := by
      apply max_eq_right
      obtain ⟨lb,ub⟩ := mem_Ico.mp hx
      obtain h | ⟨a,ha,ht⟩ := (boundary x).mp ((le_max_right lo t).trans lb)
      · exact False.elim ((not_lt_of_ge h) (show x < hi from ub))
      · exact ht.trans (le_top x k a ks ha)
    simp only [integrate,if_neg empty]
    change billFast lo t l + integrate (max lo t) hi k ks = _
    rw [bill_sum lo t l (pos l (by simp)),
      ih (max lo t) hi k (fun a ha => pos a (List.mem_cons_of_mem _ ha)) sorted,
      cut_sum lo hi t (fun x => delta (top x l (k::ks))) (switch_le hi l (k::ks))]
    congr 1
    · exact sum_congr rfl (fun x hx => congrArg delta (left x hx).symm)
    · exact sum_congr rfl (fun x hx => congrArg delta (right x hx).symm)

theorem equivalent_strip (f c r : ℕ) : strip f c r = ExpandedPlateauSum6970.strip f c r := by
  by_cases h : spanLength c f r = 0
  · simp [strip,ExpandedPlateauSum6970.strip,h]
  · simp only [strip,ExpandedPlateauSum6970.strip,h,ite_false]
    let ls := lines (c:ℤ) (f:ℤ) (r:ℤ)
    have pos : ∀ k ∈ ls.1::ls.2, 0 < k.d := by
      simp [ls,lines]
    have ord : (ls.1::ls.2).Pairwise (fun a b => a.d < b.d) := by
      simp [ls,lines]
    change integrate 0 _ ls.1 ls.2 = ExpandedPlateauIntegral6970.receipt _ ls.1 ls.2
    rw [integrate_sum _ _ _ _ pos ord, receipt_eq]
    apply sum_congr rfl
    intro x _
    congr 1
    cases ht : ls.2 with
    | nil => rfl
    | cons k ks => exact (value_top (ls.1.at x) x k ks).symm

theorem equivalent_columns (f start len : ℕ) :
    ExpandedPlateauSum6970.columnChunk f start len = columns f start len := by
  unfold ExpandedPlateauSum6970.columnChunk columns
  congr 1
  funext i
  simp only [column,ExpandedPlateauSum6970.column,equivalent_strip]

end ExpandedPlateauEnvelope6970

end Merged_Z6970PlateauEnvelopeSound

-- merged module Z6970PlateauNaturalModel
section Merged_Z6970PlateauNaturalModel
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ExpandedPlateauNatural6970
open KoalaPiecewiseTriangle (Line)

def toLine (l : Ray) : Line := ⟨(l.base:ℤ)-10000, l.slope⟩

def rays (f c r : ℕ) : Ray × List Ray :=
  let w := 1679-2*c-3*f
  let u := 500-f
  let base := 11321+2*r+c+f-w
  (⟨base-r-min c u,3⟩, [⟨base-(w+c)/2,6⟩, ⟨base-(2*w+u-r)/3,7⟩,
      ⟨base+r-w,8⟩, ⟨base+r-w-u,9⟩, ⟨base+2*r-2*w,12⟩])

theorem mapped_rays (f c r : ℕ) (hf : f ≤ 500) (hr : r ≤ 2)
    (h : ExpandedPlateauSum6970.spanLength c f r ≠ 0) :
    (toLine (rays f c r).1, (rays f c r).2.map toLine) =
      ExpandedPlateauSum6970.lines (c:ℤ) (f:ℤ) (r:ℤ) := by
  have hc : r+2*c+3*f ≤ 1679 := by unfold ExpandedPlateauSum6970.spanLength at h; omega
  simp only [rays, toLine, ExpandedPlateauSum6970.lines, List.map_cons, List.map_nil,
    Prod.mk.injEq, List.cons.injEq, Line.mk.injEq, Nat.cast_ofNat, and_true]
  repeat' constructor
  all_goals omega

theorem natural_integral
    (hb : ∀ (a b : ℕ) (k : Ray), 0 < k.slope → (bill a b k : ℤ) = ExpandedPlateauEnvelope6970.billFast a b (toLine k))
    (hs : ∀ (h : ℕ) (l : Ray) (ks : List Ray), (∀ k ∈ ks, l.slope < k.slope) → stop h l ks = (ExpandedPlateauEnvelope6970.switchAt (h:ℤ) (toLine l) (ks.map toLine)).toNat)
    (lo hi : ℕ) (l : Ray) (ls : List Ray) (pos : ∀ k ∈ l :: ls, 0 < k.slope)
    (ord : (l::ls).Pairwise (fun a b => a.slope < b.slope)) :
    (integrate lo hi l ls : ℤ) = ExpandedPlateauEnvelope6970.integrate lo hi (toLine l) (ls.map toLine) := by
  induction ls generalizing lo hi l with
  | nil => exact hb lo hi l (pos l (by simp))
  | cons k ks ih =>
    by_cases empty : hi ≤ lo
    · have h : (hi:ℤ) ≤ lo := by exact_mod_cast empty
      simp [integrate, ExpandedPlateauEnvelope6970.integrate, empty, h]
    · have h : ¬(hi:ℤ) ≤ lo := by exact_mod_cast empty
      have left := pos l (by simp)
      have right : ∀ j ∈ k::ks, 0 < j.slope := fun j hj => pos j (List.mem_cons_of_mem _ hj)
      obtain ⟨higher,sorted⟩ := List.pairwise_cons.mp ord
      let t := ExpandedPlateauEnvelope6970.switchAt (hi:ℤ) (toLine l) ((k::ks).map toLine)
      have ht : stop hi l (k::ks) = t.toNat := hs hi l (k::ks) higher
      have hm : ((max lo t.toNat : ℕ) : ℤ) = max (lo:ℤ) t := by omega
      simp only [integrate, if_neg empty, Nat.cast_add, List.map_cons, ExpandedPlateauEnvelope6970.integrate, if_neg h]
      rw [ht, hb lo t.toNat l left, ih (max lo t.toNat) hi k right sorted, hm]
      suffices same : ExpandedPlateauEnvelope6970.billFast (lo:ℤ) (t.toNat:ℤ) (toLine l) = ExpandedPlateauEnvelope6970.billFast (lo:ℤ) t (toLine l) from
        congrArg (fun z : ℤ => z + ExpandedPlateauEnvelope6970.integrate (max (lo:ℤ) t) hi (toLine k) (ks.map toLine)) same
      by_cases ht0 : 0 ≤ t
      · rw [Int.toNat_of_nonneg ht0]
      · have ht1 : t ≤ lo := by omega
        have ht2 : ((t.toNat:ℕ):ℤ) ≤ lo := by omega
        simp [ExpandedPlateauEnvelope6970.billFast,ht1,ht2]

end ExpandedPlateauNatural6970

end Merged_Z6970PlateauNaturalModel

-- merged module Z6970PlateauNaturalBill
section Merged_Z6970PlateauNaturalBill

set_option Elab.async false
set_option autoImplicit false

namespace ExpandedPlateauNatural6970

open KoalaPiecewiseTriangle (Line)
open ExpandedPlateauEnvelope6970 (clippedFast billFast clipped_fast_eq)

private theorem ceiling_cast (offset base d : ℕ) (hd : 0 < d) :
    (ceiling (offset - base) d : ℤ) = max 0 (-(((base : ℤ) - offset) / d)) := by
  have pos : (0 : ℤ) < d := by exact_mod_cast hd
  by_cases h : base ≤ offset
  · have hb : (base : ℤ) ≤ offset := by exact_mod_cast h
    have nonneg : 0 ≤ -(((base : ℤ) - offset) / d) := by
      have q : ((base : ℤ) - offset) / d < 1 :=
        (Int.ediv_lt_iff_lt_mul pos).mpr (by simp; omega)
      omega
    rw [max_eq_right nonneg]
    have cast : (ceiling (offset - base) d : ℤ) =
        ((offset : ℤ) - base + ((d : ℤ) - 1)) / d := by
      simp only [ceiling, Int.natCast_ediv, Nat.cast_add, Nat.cast_sub h,
        Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    rw [cast]
    apply le_antisymm
    · rw [Int.ediv_le_iff_le_mul pos]
      have q := Int.ediv_mul_le ((base : ℤ) - offset) (by omega : (d : ℤ) ≠ 0)
      rw [neg_mul]
      omega
    · apply Int.le_of_lt_add_one
      rw [Int.lt_add_one_iff, neg_le, Int.le_ediv_iff_mul_le pos]
      have q := (Int.ediv_le_iff_le_mul pos).mp
        (le_rfl : ((offset : ℤ) - base + ((d : ℤ) - 1)) / d ≤ _)
      rw [neg_mul]
      omega
  · have hb : (offset : ℤ) ≤ base := by exact_mod_cast (Nat.le_of_not_ge h)
    have gn : 0 ≤ ((base : ℤ) - offset) / d := Int.ediv_nonneg (by omega) (by omega)
    rw [max_eq_left (by omega), Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)]
    have zero : ceiling 0 d = 0 := by
      simpa only [ceiling, Nat.zero_add] using Nat.div_eq_of_lt (show d - 1 < d by omega)
    simp only [zero, Nat.cast_zero]

private theorem clipped_cast (offset lo hi : ℕ) (l : Ray) (hd : 0 < l.slope) :
    (clipped offset lo hi l : ℤ) =
      clippedFast lo hi (⟨(l.base : ℤ) - offset, (l.slope : ℤ)⟩ : Line) := by
  let start := max lo (ceiling (offset - l.base) l.slope)
  have start_cast : (start : ℤ) = max (lo : ℤ) (-(((l.base : ℤ) - offset) / l.slope)) := by
    change ((max lo (ceiling (offset - l.base) l.slope) : ℕ) : ℤ) = _
    rw [Nat.cast_max, ceiling_cast _ _ _ hd, ← max_assoc, max_eq_left (by omega : (0 : ℤ) ≤ lo)]
  have slope_pos : (0 : ℤ) < l.slope := by exact_mod_cast hd
  have start_pos : (offset : ℤ) ≤ l.base + (l.slope : ℤ) * start := by
    have cutoff : -(((l.base : ℤ) - offset) / l.slope) ≤ (start : ℤ) := by
      rw [start_cast]
      exact le_max_right _ _
    rw [neg_le, Int.le_ediv_iff_mul_le slope_pos, neg_mul] at cutoff
    rw [mul_comm (l.slope : ℤ)]
    omega
  simp only [clipped, clippedFast]
  rw [← start_cast]
  change (↑(if hi ≤ start then 0 else polynomial (l.base + l.slope * start - offset) l.slope (hi - start) / 6) : ℤ) =
    if (hi : ℤ) ≤ start then 0 else
      ExpandedPlateauIntegral6970.poly ((l.base : ℤ) - offset + l.slope * start) l.slope
        ((hi : ℤ) - start).toNat / 6
  by_cases h : hi ≤ start
  · have ht : (hi : ℤ) ≤ start := by exact_mod_cast h
    simp [h, ht]
  · have ht : ¬ (hi : ℤ) ≤ start := by exact_mod_cast h
    have hr : ((hi : ℤ) - start).toNat = hi - start := by
      rw [← Nat.cast_sub (show start ≤ hi by omega)]
      simp
    have ho : offset ≤ l.base + l.slope * start := by exact_mod_cast start_pos
    have h₁ : 1 ≤ hi - start := by omega
    have h₂ : 1 ≤ 2 * (hi - start) := by omega
    simp only [h, ht, ite_false, hr, Int.natCast_ediv, polynomial, ExpandedPlateauIntegral6970.poly]
    push_cast [Nat.cast_sub ho, Nat.cast_sub h₁, Nat.cast_sub h₂]
    congr 1
    ring

private theorem clipped_mono (lo hi : ℕ) (l : Ray) (hd : 0 < l.slope) :
    clipped 11835 lo hi l ≤ clipped 10000 lo hi l := by
  have hp : (0 : ℤ) < l.slope := by exact_mod_cast hd
  suffices h : (clipped 11835 lo hi l : ℤ) ≤ clipped 10000 lo hi l by exact_mod_cast h
  rw [clipped_cast _ _ _ _ hd, clipped_cast _ _ _ _ hd,
    clipped_fast_eq _ _ _ hp, clipped_fast_eq _ _ _ hp,
    ExpandedPlateauIntegral6970.clipped_eq, ExpandedPlateauIntegral6970.clipped_eq]
  apply Finset.sum_le_sum
  intro x _
  simp only [Low48PrimaryPivot.twiceTri, Line.at]
  have h : max (0 : ℤ) ((l.base : ℤ) - 11835 + l.slope * x) ≤
      max 0 ((l.base : ℤ) - 10000 + l.slope * x) := max_le_max le_rfl (by omega)
  exact mul_le_mul h (by omega) (by positivity) (le_max_left _ _)

theorem bill_eq (lo hi : ℕ) (l : Ray) (hd : 0 < l.slope) :
    (bill lo hi l : ℤ) = billFast lo hi (⟨(l.base : ℤ) - 10000, (l.slope : ℤ)⟩ : Line) := by
  by_cases h : hi ≤ lo
  · have ht : (hi : ℤ) ≤ lo := by exact_mod_cast h
    simp [bill, billFast, h, ht]
  · have ht : ¬ (hi : ℤ) ≤ lo := by exact_mod_cast h
    simp only [bill, billFast, h, ht, ite_false]
    rw [Nat.cast_sub (clipped_mono lo hi l hd), clipped_cast _ _ _ _ hd, clipped_cast _ _ _ _ hd]
    have off : (l.base : ℤ) - 11835 = (l.base : ℤ) - 10000 - 1835 := by ring
    simpa only [Nat.cast_ofNat, off]

end ExpandedPlateauNatural6970

end Merged_Z6970PlateauNaturalBill

-- merged module Z6970PlateauNaturalSwitch
section Merged_Z6970PlateauNaturalSwitch

set_option Elab.async false
set_option autoImplicit false

namespace ExpandedPlateauNatural6970

def signed (l : Ray) : KoalaPiecewiseTriangle.Line :=
  ⟨(l.base : ℤ) - 10000, (l.slope : ℤ)⟩

/-- Integer ceiling followed by truncation at zero equals the natural ceiling
of the truncated numerator. -/
theorem ceiling_eq (a b d : ℕ) (hd : 0 < d) :
    ceiling (a - b) d = (-(((b : ℤ) - a) / (d : ℤ))).toNat := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  by_cases hab : a ≤ b
  · have hn : (0 : ℤ) ≤ (b : ℤ) - a := by omega
    have hq := Int.ediv_nonneg hn hd'.le
    rw [Int.toNat_of_nonpos (neg_nonpos.mpr hq)]
    simp only [ceiling, Nat.sub_eq_zero_of_le hab, zero_add]
    exact Nat.div_eq_of_lt (by omega)
  · have ba : b ≤ a := by omega
    have one : 1 ≤ d := by omega
    let q : ℤ := ((b : ℤ) - a) / (d : ℤ)
    have bounds : q * (d : ℤ) ≤ (b : ℤ) - a ∧
        (b : ℤ) - a < q * (d : ℤ) + d :=
      (Int.ediv_eq_iff_of_pos hd').mp rfl
    have inv : (((a : ℤ) - b) + ((d : ℤ) - 1)) / (d : ℤ) = -q := by
      apply (Int.ediv_eq_iff_of_pos hd').mpr
      rw [neg_mul]
      omega
    have cast : (ceiling (a - b) d : ℤ) = -q := by
      unfold ceiling
      rw [Int.natCast_ediv, Nat.cast_add, Nat.cast_sub ba, Nat.cast_sub one, Nat.cast_one]
      exact inv
    simpa only [Int.toNat_natCast] using congrArg Int.toNat cast

private theorem cross_eq (l k : Ray) (ord : l.slope < k.slope) :
    ceiling (l.base - k.base) (k.slope - l.slope) =
      (ExpandedPlateauEnvelope6970.cross (signed l) (signed k)).toNat := by
  have base : ((k.base : ℤ) - 10000) - ((l.base : ℤ) - 10000) = (k.base : ℤ) - l.base := by ring
  unfold ExpandedPlateauEnvelope6970.cross signed
  dsimp only
  rw [base, ← Nat.cast_sub ord.le]
  exact ceiling_eq l.base k.base _ (by omega)

private theorem min_toNat (a b : ℤ) :
    (min a b).toNat = min a.toNat b.toNat := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (Int.toNat_le_toNat h)]
  · have h' : b ≤ a := le_of_not_ge h
    rw [min_eq_right h', min_eq_right (Int.toNat_le_toNat h')]

theorem stop_eq (hi : ℕ) (l : Ray) (ls : List Ray)
    (ord : ∀ k ∈ ls, l.slope < k.slope) :
    stop hi l ls =
      (ExpandedPlateauEnvelope6970.switchAt (hi : ℤ) (signed l) (ls.map signed)).toNat := by
  induction ls with
  | nil => simp [stop, ExpandedPlateauEnvelope6970.switchAt]
  | cons k ks ih =>
    have first := ord k List.mem_cons_self
    have later := ih (fun j hj => ord j (List.mem_cons_of_mem k hj))
    simp only [stop, List.map_cons, ExpandedPlateauEnvelope6970.switchAt, min_toNat]
    rw [cross_eq l k first, later]

end ExpandedPlateauNatural6970

end Merged_Z6970PlateauNaturalSwitch

-- merged module Z6970PlateauNaturalSound
section Merged_Z6970PlateauNaturalSound
set_option Elab.async false

set_option autoImplicit false
namespace ExpandedPlateauNatural6970
open ExpandedPlateauSum6970 (spanLength)

theorem strip_eq (f c r : ℕ) (hf : f ≤ 500) (hr : r ≤ 2) :
    (strip f c r : ℤ) = ExpandedPlateauEnvelope6970.strip f c r := by
  by_cases empty : spanLength c f r = 0
  · simp [strip, ExpandedPlateauEnvelope6970.strip,empty]
  · simp only [strip, ExpandedPlateauEnvelope6970.strip, empty, ite_false]
    let pair := rays f c r
    change (integrate 0 (spanLength c f r) pair.1 pair.2 : ℤ) = _
    have mapped := mapped_rays f c r hf hr empty
    have m1 : toLine pair.1 = (ExpandedPlateauSum6970.lines (c:ℤ) f r).1 := congrArg Prod.fst mapped
    have m2 : pair.2.map toLine = (ExpandedPlateauSum6970.lines (c:ℤ) f r).2 := congrArg Prod.snd mapped
    rw [natural_integral bill_eq stop_eq 0 (spanLength c f r) pair.1 pair.2 (by simp [pair,rays]) (by simp [pair,rays]),m1,m2]
    rfl

theorem column_eq (f c : ℕ) (hf : f ≤ 500) :
    (column f c : ℤ) = ExpandedPlateauEnvelope6970.column f c := by
  simp only [column, ExpandedPlateauEnvelope6970.column, Nat.cast_add, strip_eq f c 0 hf (by decide),
    strip_eq f c 1 hf (by decide), strip_eq f c 2 hf (by decide)]

theorem total_eq (f start n : ℕ) (hf : f ≤ 500) :
    (columns f start n : ℤ) = ExpandedPlateauEnvelope6970.columns f start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((columns f start n + column f (start+n) : ℕ) : ℤ) =
      ExpandedPlateauEnvelope6970.columns f start n + ExpandedPlateauEnvelope6970.column f (start+n)
    rw [Nat.cast_add, ih, column_eq f (start+n) hf]

theorem equivalent_columns (f start n : ℕ) (hf : f ≤ 500) :
    ExpandedPlateauSum6970.columnChunk f start n = (columns f start n : ℤ) :=
  (ExpandedPlateauEnvelope6970.equivalent_columns f start n).trans (total_eq f start n hf).symm

end ExpandedPlateauNatural6970

end Merged_Z6970PlateauNaturalSound

-- merged module Z6970PlateauNaturalRows
section Merged_Z6970PlateauNaturalRows
set_option Elab.async false

set_option autoImplicit false
namespace ExpandedPlateauNatural6970

theorem row_of_total (f v : ℕ) (hf : f ≤ 500)
    (h : columns f 0 ((1681-3*f)/2) = v) : ExpandedPlateauSum6970.chunk f 1 = (v:ℤ) :=
  (ExpandedPlateauSum6970.one_from_columns f).trans ((equivalent_columns f 0 _ hf).trans
    (congrArg (fun k : ℕ => (k:ℤ)) h))

end ExpandedPlateauNatural6970

end Merged_Z6970PlateauNaturalRows

-- merged module Z6970PlateauFastPath
section Merged_Z6970PlateauFastPath

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace ExpandedPlateauNatural6970

private theorem ceiling_le {a d x : ℕ} (hd : 0 < d) (h : a ≤ d*x) :
    ceiling a d ≤ x := by
  unfold ceiling
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  rw [Nat.succ_mul, Nat.mul_comm x d]
  omega

private def fastClip (offset lo hi : ℕ) (l : Ray) : ℕ :=
  let y := l.base + l.slope * lo
  if offset ≤ y then polynomial (y-offset) l.slope (hi-lo) / 6
  else clipped offset lo hi l

private theorem fastClip_eq (offset lo hi : ℕ) (l : Ray) (hd : 0 < l.slope) :
    fastClip offset lo hi l = clipped offset lo hi l := by
  by_cases good : offset ≤ l.base + l.slope * lo
  · simp only [fastClip, ite_eq_left good]
    have hc : ceiling (offset-l.base) l.slope ≤ lo :=
      ceiling_le hd (by omega)
    unfold clipped
    simp only [max_eq_left hc]
    by_cases hz : hi ≤ lo
    · simp [hz, Nat.sub_eq_zero_of_le hz, polynomial]
    · simp [hz]
  · simp only [fastClip, ite_eq_right good]

private def fastBill (lo hi : ℕ) (l : Ray) : ℕ :=
  if hi ≤ lo then 0 else fastClip 10000 lo hi l - fastClip 11835 lo hi l

private theorem fastBill_eq (lo hi : ℕ) (l : Ray) (hd : 0 < l.slope) :
    fastBill lo hi l = bill lo hi l := by
  simp only [fastBill, bill, fastClip_eq _ _ _ _ hd]

private def fastStop (lo hi : ℕ) (l : Ray) : List Ray → ℕ
  | [] => max lo hi
  | k :: ks =>
      if l.base + l.slope*lo ≤ k.base + k.slope*lo then lo
      else min (ceiling (l.base-k.base) (k.slope-l.slope)) (fastStop lo hi l ks)

private theorem fastStop_eq (lo hi : ℕ) (l : Ray) (ls : List Ray)
    (ord : ∀ k ∈ ls, l.slope < k.slope) :
    fastStop lo hi l ls = max lo (stop hi l ls) := by
  induction ls with
  | nil => rfl
  | cons k ks ih =>
    have hk := ord k (by simp)
    have hd : 0 < k.slope-l.slope := by omega
    specialize ih (fun a ha => ord a (List.mem_cons_of_mem _ ha))
    simp only [fastStop, stop]
    by_cases done : l.base + l.slope*lo ≤ k.base + k.slope*lo
    · rw [ite_eq_left done]
      have hcross : (l.base-k.base) ≤ (k.slope-l.slope)*lo := by
        rw [Nat.sub_mul]
        omega
      exact (max_eq_left ((min_le_left _ _).trans (ceiling_le hd hcross))).symm
    · rw [ite_eq_right done, ih]
      have hcross : lo < ceiling (l.base-k.base) (k.slope-l.slope) := by
        unfold ceiling
        have hdiff : (k.slope-l.slope)*lo < l.base-k.base := by
          have hmul := Nat.mul_le_mul_right lo (Nat.le_of_lt hk)
          rw [Nat.sub_mul]
          omega
        have next : (lo+1)*(k.slope-l.slope) ≤ l.base-k.base + (k.slope-l.slope-1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm lo]
          omega
        exact (Nat.le_div_iff_mul_le hd).mpr next
      omega

def fastIntegrate (lo hi : ℕ) (l : Ray) : List Ray → ℕ
  | [] => fastBill lo hi l
  | k :: ks => if hi ≤ lo then 0 else
      let t := fastStop lo hi l (k::ks)
      fastBill lo t l + fastIntegrate t hi k ks

theorem fast_integrate_eq (lo hi : ℕ) (l : Ray) (ls : List Ray)
    (pos : ∀ k ∈ l::ls, 0 < k.slope)
    (ord : (l::ls).Pairwise (fun a b => a.slope < b.slope)) :
    fastIntegrate lo hi l ls = integrate lo hi l ls := by
  induction ls generalizing lo hi l with
  | nil => exact fastBill_eq _ _ _ (pos l (by simp))
  | cons k ks ih =>
    have hpos := pos l (by simp)
    obtain ⟨higher,sorted⟩ := List.pairwise_cons.mp ord
    simp only [fastIntegrate, integrate, fastStop_eq _ _ _ _ higher]
    split
    · rfl
    · rw [fastBill_eq _ _ l hpos, ih _ _ k (fun a ha => pos a (List.mem_cons_of_mem _ ha)) sorted]
      have same : bill lo (max lo (stop hi l (k::ks))) l = bill lo (stop hi l (k::ks)) l := by
        rcases le_total lo (stop hi l (k::ks)) with h|h
        · rw [max_eq_right h]
        · simp [max_eq_left h, bill, h]
      rw [same]

def fastStrip (f c r : ℕ) : ℕ :=
  let n := ExpandedPlateauSum6970.spanLength c f r
  if n = 0 then 0 else
    let pair := rays f c r
    fastIntegrate 0 n pair.1 pair.2

def fastColumn (f c : ℕ) : ℕ :=
  fastStrip f c 0 + fastStrip f c 1 + fastStrip f c 2

def fastColumns (f start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fastColumns f start n + fastColumn f (start+n)

theorem fast_strip_eq (f c r : ℕ) : fastStrip f c r = strip f c r := by
  by_cases h : ExpandedPlateauSum6970.spanLength c f r = 0
  · simp only [fastStrip, strip, ite_eq_left h]
  · simp only [fastStrip, strip, ite_eq_right h]
    exact fast_integrate_eq _ _ _ _ (by simp [rays]) (by simp [rays])

theorem fast_columns_eq (f start n : ℕ) : fastColumns f start n = columns f start n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fastColumns, columns, ih, fastColumn, column, fast_strip_eq]

theorem row_of_fast_total (f v : ℕ) (hf : f ≤ 500)
    (h : fastColumns f 0 ((1681-3*f)/2) = v) : ExpandedPlateauSum6970.chunk f 1 = (v:ℤ) :=
  row_of_total f v hf ((fast_columns_eq f 0 _).symm.trans h)


/-! Kernel evaluator: the same computation as `fastColumns`, written with explicit `Nat`
primitives (`Nat.add`, `Nat.mul`, `Nat.ble`, `cond`) and recursors, so that kernel
evaluation does not unfold typeclass instances. `kColumns_eq` proves it equal. -/

def kMin (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
def kMax (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
def kCeil (n d : ℕ) : ℕ := Nat.div (Nat.add n (Nat.sub d 1)) d
def kPoly (a d n : ℕ) : ℕ :=
  Nat.mul n (Nat.add (Nat.mul (Nat.mul 6 a) (Nat.add a 1))
    (Nat.mul (Nat.sub n 1) (Nat.add (Nat.mul (Nat.mul 3 d) (Nat.add (Nat.mul 2 a) 1))
      (Nat.mul (Nat.mul d d) (Nat.sub (Nat.mul 2 n) 1)))))

def kClipFromR (offset hi b m start : ℕ) : ℕ :=
  cond (Nat.ble hi start) 0
    (Nat.div (kPoly (Nat.sub (Nat.add b (Nat.mul m start)) offset) m (Nat.sub hi start)) 6)

def kClipYR (offset lo hi b m y : ℕ) : ℕ :=
  cond (Nat.ble offset y) (Nat.div (kPoly (Nat.sub y offset) m (Nat.sub hi lo)) 6)
    (kClipFromR offset hi b m (kMax lo (kCeil (Nat.sub offset b) m)))

def kBillRY (lo hi b m y : ℕ) : ℕ :=
  Nat.sub (kClipYR 10000 lo hi b m y) (kClipYR 11835 lo hi b m y)

def kBillR (lo hi b m : ℕ) : ℕ :=
  cond (Nat.ble hi lo) 0 (kBillRY lo hi b m (Nat.add b (Nat.mul m lo)))

def kStopHit (lo b0 b1 dm acc : ℕ) : ℕ :=
  cond (Nat.ble b0 (Nat.add b1 (Nat.mul dm lo))) lo
    (kMin (kCeil (Nat.sub b0 b1) dm) acc)

def kStopHit0 (b0 b1 dm acc : ℕ) : ℕ :=
  cond (Nat.ble b0 b1) 0 (kMin (kCeil (Nat.sub b0 b1) dm) acc)

def kStep (lo hi b m s : ℕ) (rest : ℕ → ℕ) : ℕ :=
  Nat.add (kBillR lo s b m) (cond (Nat.ble hi s) 0 (rest s))

def kInt5 (hi b5 lo : ℕ) : ℕ := kBillR lo hi b5 12

def kInt4 (hi b4 b5 lo : ℕ) : ℕ :=
  kStep lo hi b4 9 (kStopHit lo b4 b5 3 hi) (kInt5 hi b5)

def kInt3 (hi b3 b4 b5 lo : ℕ) : ℕ :=
  kStep lo hi b3 8
    (kStopHit lo b3 b4 1 (kStopHit lo b3 b5 4 hi))
    (kInt4 hi b4 b5)

def kInt2 (hi b2 b3 b4 b5 lo : ℕ) : ℕ :=
  kStep lo hi b2 7
    (kStopHit lo b2 b3 1 (kStopHit lo b2 b4 2 (kStopHit lo b2 b5 5 hi)))
    (kInt3 hi b3 b4 b5)

def kInt1 (hi b1 b2 b3 b4 b5 lo : ℕ) : ℕ :=
  kStep lo hi b1 6
    (kStopHit lo b1 b2 1 (kStopHit lo b1 b3 2 (kStopHit lo b1 b4 3 (kStopHit lo b1 b5 6 hi))))
    (kInt2 hi b2 b3 b4 b5)

def kInt0 (hi b0 b1 b2 b3 b4 b5 : ℕ) : ℕ :=
  kStep 0 hi b0 3
    (kStopHit0 b0 b1 3 (kStopHit0 b0 b2 4 (kStopHit0 b0 b3 5 (kStopHit0 b0 b4 6 (kStopHit0 b0 b5 9 hi)))))
    (kInt1 hi b1 b2 b3 b4 b5)

def kStripB (n r c w u base : ℕ) : ℕ :=
  kInt0 n
    (Nat.sub (Nat.sub base r) (kMin c u))
    (Nat.sub base (Nat.div (Nat.add w c) 2))
    (Nat.sub base (Nat.div (Nat.sub (Nat.add (Nat.mul 2 w) u) r) 3))
    (Nat.sub (Nat.add base r) w)
    (Nat.sub (Nat.sub (Nat.add base r) w) u)
    (Nat.sub (Nat.add base (Nat.mul 2 r)) (Nat.mul 2 w))

def kStripR (f c r w u n : ℕ) : ℕ :=
  cond (Nat.beq n 0) 0
    (kStripB n r c w u (Nat.sub (Nat.add (Nat.add (Nat.add 11321 (Nat.mul 2 r)) c) f) w))

def kColumnS (f c u s : ℕ) : ℕ :=
  let w := Nat.sub 1679 s
  Nat.add (Nat.add
    (kStripR f c 0 w u (Nat.div (Nat.sub 1682 s) 3))
    (kStripR f c 1 w u (Nat.div (Nat.sub 1681 s) 3)))
    (kStripR f c 2 w u (Nat.div (Nat.sub 1680 s) 3))

def kColumnU (f u c : ℕ) : ℕ :=
  kColumnS f c u (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))

def kColumnsU (f u start n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => Nat.add acc (kColumnU f u (Nat.add start i))) n

def kColumns (f start n : ℕ) : ℕ :=
  kColumnsU f (Nat.sub 500 f) start n

private theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl

private theorem cond_ble {α : Type} (a b : ℕ) (x y : α) :
    cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · simp [Nat.ble_eq_true_of_le h, h]
  · have hf : Nat.ble a b = false :=
      Bool.eq_false_iff.mpr (fun h' => h (Nat.le_of_ble_eq_true h'))
    simp [hf, h]

private theorem kMin_eq (a b : ℕ) : kMin a b = min a b := by
  simp only [kMin, cond_ble, Nat.min_def]
private theorem kMax_eq (a b : ℕ) : kMax a b = max a b := by
  simp only [kMax, cond_ble, Nat.max_def]

private theorem kPoly_eq (a d n : ℕ) :
    kPoly a d n = 6 * n * a * (a + 1) + 3 * d * (2 * a + 1) * n * (n - 1) +
      d * d * n * (n - 1) * (2 * n - 1) := by
  unfold kPoly
  simp only [nadd, nsub, nmul]
  cases n with
  | zero => simp
  | succ k =>
    have h1 : k + 1 - 1 = k := by omega
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h1, h2]; ring

private theorem kClipYR_eq (offset lo hi b m : ℕ) :
    kClipYR offset lo hi b m (Nat.add b (Nat.mul m lo)) = fastClip offset lo hi ⟨b, m⟩ := by
  unfold kClipYR kClipFromR fastClip clipped polynomial ceiling
  simp only [cond_ble, kMax_eq, kPoly_eq, kCeil, nadd, nsub, nmul, ndiv]

private theorem kBillR_eq (lo hi b m : ℕ) : kBillR lo hi b m = fastBill lo hi ⟨b, m⟩ := by
  unfold kBillR kBillRY fastBill
  simp only [cond_ble, kClipYR_eq, nsub]

private theorem kStopHit_eq (lo b0 m0 b1 m1 acc : ℕ) (hm : m0 < m1) :
    kStopHit lo b0 b1 (m1 - m0) acc =
      if b0 + m0 * lo ≤ b1 + m1 * lo then lo else min (ceiling (b0 - b1) (m1 - m0)) acc := by
  unfold kStopHit
  rw [cond_ble, kMin_eq]
  have hiff : Nat.ble b0 (Nat.add b1 (Nat.mul (m1 - m0) lo)) = true ↔
      b0 + m0 * lo ≤ b1 + m1 * lo := by
    rw [Nat.ble_eq]
    simp only [nadd, nmul]
    have hmul : m1 * lo = m0 * lo + (m1 - m0) * lo := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hm)]
    omega
  by_cases h : b0 + m0 * lo ≤ b1 + m1 * lo
  · have h' : b0 ≤ Nat.add b1 (Nat.mul (m1 - m0) lo) := by
      have := hiff.mpr h; exact Nat.le_of_ble_eq_true this
    rw [if_pos h', if_pos h]
  · have h' : ¬ b0 ≤ Nat.add b1 (Nat.mul (m1 - m0) lo) := by
      intro hl; exact h (hiff.mp (Nat.ble_eq_true_of_le hl))
    rw [if_neg h', if_neg h]; rfl

private theorem kStopHit0_eq (b0 m0 b1 m1 acc : ℕ) :
    kStopHit0 b0 b1 (m1 - m0) acc =
      if b0 + m0 * 0 ≤ b1 + m1 * 0 then 0 else min (ceiling (b0 - b1) (m1 - m0)) acc := by
  unfold kStopHit0
  simp only [cond_ble, kMin_eq, Nat.mul_zero, Nat.add_zero]
  rfl

private theorem fastIntegrate_eq_zero_of_le (lo hi : ℕ) (l : Ray) (ls : List Ray) (h : hi ≤ lo) :
    fastIntegrate lo hi l ls = 0 := by
  cases ls with
  | nil => simp [fastIntegrate, fastBill, h]
  | cons k ks => simp [fastIntegrate, h]

private theorem kStep_eq (lo hi b m s : ℕ) (k : Ray) (ks : List Ray) (rest : ℕ → ℕ)
    (hlo : lo < hi) (hs : s = fastStop lo hi ⟨b, m⟩ (k :: ks))
    (hrest : ∀ lo', lo' < hi → rest lo' = fastIntegrate lo' hi k ks) :
    kStep lo hi b m s rest = fastIntegrate lo hi ⟨b, m⟩ (k :: ks) := by
  unfold kStep fastIntegrate
  rw [if_neg (by omega : ¬ hi ≤ lo), ← hs, kBillR_eq, cond_ble]
  simp only [nadd]
  by_cases hhs : hi ≤ s
  · rw [if_pos hhs, fastIntegrate_eq_zero_of_le s hi k ks hhs]
  · rw [if_neg hhs, hrest s (by omega)]

private theorem kInt5_eq (hi b5 lo : ℕ) : kInt5 hi b5 lo = fastIntegrate lo hi ⟨b5, 12⟩ [] := by
  exact kBillR_eq lo hi b5 12

private theorem kInt4_eq (hi b4 b5 lo : ℕ) (hlo : lo < hi) :
    kInt4 hi b4 b5 lo = fastIntegrate lo hi ⟨b4, 9⟩ [⟨b5, 12⟩] := by
  unfold kInt4
  refine kStep_eq lo hi b4 9 _ ⟨b5, 12⟩ [] _ hlo ?_ (fun lo' _ => kInt5_eq hi b5 lo')
  simp only [fastStop, Nat.max_eq_right (Nat.le_of_lt hlo)]
  exact kStopHit_eq lo b4 9 b5 12 hi (by decide)

private theorem kInt3_eq (hi b3 b4 b5 lo : ℕ) (hlo : lo < hi) :
    kInt3 hi b3 b4 b5 lo = fastIntegrate lo hi ⟨b3, 8⟩ [⟨b4, 9⟩, ⟨b5, 12⟩] := by
  unfold kInt3
  refine kStep_eq lo hi b3 8 _ ⟨b4, 9⟩ [⟨b5, 12⟩] _ hlo ?_ (fun lo' h' => kInt4_eq hi b4 b5 lo' h')
  simp only [fastStop, Nat.max_eq_right (Nat.le_of_lt hlo)]
  rw [kStopHit_eq lo b3 8 b5 12 hi (by decide)]
  exact kStopHit_eq lo b3 8 b4 9 _ (by decide)

private theorem kInt2_eq (hi b2 b3 b4 b5 lo : ℕ) (hlo : lo < hi) :
    kInt2 hi b2 b3 b4 b5 lo = fastIntegrate lo hi ⟨b2, 7⟩ [⟨b3, 8⟩, ⟨b4, 9⟩, ⟨b5, 12⟩] := by
  unfold kInt2
  refine kStep_eq lo hi b2 7 _ ⟨b3, 8⟩ [⟨b4, 9⟩, ⟨b5, 12⟩] _ hlo ?_ (fun lo' h' => kInt3_eq hi b3 b4 b5 lo' h')
  simp only [fastStop, Nat.max_eq_right (Nat.le_of_lt hlo)]
  rw [kStopHit_eq lo b2 7 b5 12 hi (by decide), kStopHit_eq lo b2 7 b4 9 _ (by decide)]
  exact kStopHit_eq lo b2 7 b3 8 _ (by decide)

private theorem kInt1_eq (hi b1 b2 b3 b4 b5 lo : ℕ) (hlo : lo < hi) :
    kInt1 hi b1 b2 b3 b4 b5 lo = fastIntegrate lo hi ⟨b1, 6⟩ [⟨b2, 7⟩, ⟨b3, 8⟩, ⟨b4, 9⟩, ⟨b5, 12⟩] := by
  unfold kInt1
  refine kStep_eq lo hi b1 6 _ ⟨b2, 7⟩ [⟨b3, 8⟩, ⟨b4, 9⟩, ⟨b5, 12⟩] _ hlo ?_ (fun lo' h' => kInt2_eq hi b2 b3 b4 b5 lo' h')
  simp only [fastStop, Nat.max_eq_right (Nat.le_of_lt hlo)]
  rw [kStopHit_eq lo b1 6 b5 12 hi (by decide), kStopHit_eq lo b1 6 b4 9 _ (by decide),
    kStopHit_eq lo b1 6 b3 8 _ (by decide)]
  exact kStopHit_eq lo b1 6 b2 7 _ (by decide)

private theorem kInt0_eq (hi b0 b1 b2 b3 b4 b5 : ℕ) (hhi : 0 < hi) :
    kInt0 hi b0 b1 b2 b3 b4 b5 =
      fastIntegrate 0 hi ⟨b0, 3⟩ [⟨b1, 6⟩, ⟨b2, 7⟩, ⟨b3, 8⟩, ⟨b4, 9⟩, ⟨b5, 12⟩] := by
  unfold kInt0
  refine kStep_eq 0 hi b0 3 _ ⟨b1, 6⟩ [⟨b2, 7⟩, ⟨b3, 8⟩, ⟨b4, 9⟩, ⟨b5, 12⟩] _ hhi ?_
    (fun lo' h' => kInt1_eq hi b1 b2 b3 b4 b5 lo' h')
  simp only [fastStop, Nat.max_eq_right (Nat.zero_le hi)]
  rw [kStopHit0_eq b0 3 b5 12 hi, kStopHit0_eq b0 3 b4 9 _, kStopHit0_eq b0 3 b3 8 _,
    kStopHit0_eq b0 3 b2 7 _]
  exact kStopHit0_eq b0 3 b1 6 _

private theorem kStripR_eq (f c r : ℕ) (hr : r ≤ 2) :
    kStripR f c r (Nat.sub 1679 (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) (Nat.sub 500 f)
      (Nat.div (Nat.sub (1682 - r) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3) =
      fastStrip f c r := by
  have hspan : Nat.div (Nat.sub (1682 - r) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3 =
      ExpandedPlateauSum6970.spanLength c f r := by
    unfold ExpandedPlateauSum6970.spanLength
    simp only [nadd, nsub, nmul, ndiv]
    congr 1; omega
  have hw : Nat.sub 1679 (Nat.add (Nat.mul 2 c) (Nat.mul 3 f)) = 1679 - 2 * c - 3 * f := by
    simp only [nadd, nsub, nmul]; omega
  rw [hspan]
  unfold kStripR fastStrip
  by_cases h : ExpandedPlateauSum6970.spanLength c f r = 0
  · simp [h]
  · have hb : Nat.beq (ExpandedPlateauSum6970.spanLength c f r) 0 = false :=
      Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))
    rw [hb, Bool.cond_false, if_neg h]
    unfold kStripB rays
    rw [kInt0_eq _ _ _ _ _ _ _ (Nat.pos_of_ne_zero h)]
    simp only [kMin_eq, nadd, nsub, nmul, ndiv]
    rw [show 1679 - (2 * c + 3 * f) = 1679 - 2 * c - 3 * f by omega]

private theorem kColumnU_eq (f c : ℕ) : kColumnU f (Nat.sub 500 f) c = fastColumn f c := by
  unfold kColumnU kColumnS fastColumn
  dsimp only
  have h0 := kStripR_eq f c 0 (by decide)
  have h1 := kStripR_eq f c 1 (by decide)
  have h2 := kStripR_eq f c 2 (by decide)
  change kStripR f c 0 (Nat.sub 1679 (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) (Nat.sub 500 f)
      (Nat.div (Nat.sub (1682 - 0) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3) +
    kStripR f c 1 (Nat.sub 1679 (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) (Nat.sub 500 f)
      (Nat.div (Nat.sub (1682 - 1) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3) +
    kStripR f c 2 (Nat.sub 1679 (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) (Nat.sub 500 f)
      (Nat.div (Nat.sub (1682 - 2) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3) = _
  rw [h0, h1, h2]

private theorem kColumnsU_succ (f u start n : ℕ) :
    kColumnsU f u start (n+1) = Nat.add (kColumnsU f u start n) (kColumnU f u (Nat.add start n)) := rfl

theorem kColumns_eq (f start n : ℕ) : kColumns f start n = fastColumns f start n := by
  unfold kColumns
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kColumnsU_succ, ih]
    simp only [fastColumns, kColumnU_eq, nadd]

/-! ### Fast piecewise cubic-Faulhaber c-summation for `kColumns` -/

private theorem nadd' (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nsub' (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem nmul' (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem ndiv' (a b : ℕ) : Nat.div a b = a / b := rfl

private theorem cond_ble' {α : Type} (a b : ℕ) (x y : α) :
    cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · simp [Nat.ble_eq_true_of_le h, h]
  · have hf : Nat.ble a b = false :=
      Bool.eq_false_iff.mpr (fun h' => h (Nat.le_of_ble_eq_true h'))
    simp [hf, h]

private theorem cond_blt' {α : Type} (a b : ℕ) (x y : α) :
    cond (Nat.blt a b) x y = if a < b then x else y := by
  by_cases h : a < b
  · have ht : Nat.blt a b = true := Nat.blt_eq.mpr h
    simp [ht, h]
  · have hf : Nat.blt a b = false :=
      Bool.eq_false_iff.mpr (fun h' => h (Nat.blt_eq.mp h'))
    simp [hf, h]

private theorem cond_beq' {α : Type} (a b : ℕ) (x y : α) :
    cond (Nat.beq a b) x y = if a = b then x else y := by
  by_cases h : a = b
  · subst h; simp
  · have hf : Nat.beq a b = false :=
      Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))
    simp [hf, h]

private theorem kPoly_eq' (a d n : ℕ) :
    kPoly a d n = 6 * n * a * (a + 1) + 3 * d * (2 * a + 1) * n * (n - 1) +
      d * d * n * (n - 1) * (2 * n - 1) := by
  unfold kPoly
  simp only [nadd', nsub', nmul']
  cases n with
  | zero => simp
  | succ k =>
    have h1 : k + 1 - 1 = k := by omega
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h1, h2]; ring

private theorem six_dvd_kPoly (a d n : ℕ) : 6 ∣ kPoly a d n := by
  induction n with
  | zero => simp [kPoly_eq']
  | succ k ih =>
    have hstep : kPoly a d (k + 1) = kPoly a d k + 6 * ((a + d * k) * (a + d * k + 1)) := by
      rw [kPoly_eq', kPoly_eq']
      cases k with
      | zero => simp; ring
      | succ m =>
        have h1 : m + 1 + 1 - 1 = m + 1 := by omega
        have h2 : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
        have h3 : m + 1 - 1 = m := by omega
        have h4 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [h1, h2, h3, h4]; ring
    rw [hstep]
    exact Nat.dvd_add ih ⟨(a + d * k) * (a + d * k + 1), rfl⟩

private theorem kPoly_cast (a d n : ℕ) :
    6 * ((kPoly a d n / 6 : ℕ) : ℤ) =
      6 * (n : ℤ) * a * (a + 1) + 3 * d * (2 * a + 1) * n * (n - 1) +
        d * d * n * (n - 1) * (2 * n - 1) := by
  have hdvd : 6 * (kPoly a d n / 6) = kPoly a d n := Nat.mul_div_cancel' (six_dvd_kPoly a d n)
  have hcast : 6 * ((kPoly a d n / 6 : ℕ) : ℤ) = (kPoly a d n : ℤ) := by exact_mod_cast hdvd
  rw [hcast, kPoly_eq']
  cases n with
  | zero => simp
  | succ k =>
    have h1 : k + 1 - 1 = k := by omega
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h1, h2]
    push_cast
    ring

private theorem kPoly_div6_mono {a1 a2 d n1 n2 : ℕ} (ha : a1 ≤ a2) (hn : n1 ≤ n2) :
    kPoly a1 d n1 / 6 ≤ kPoly a2 d n2 / 6 := by
  apply Nat.div_le_div_right
  rw [kPoly_eq', kPoly_eq']
  have h1 : 6 * n1 * a1 * (a1 + 1) ≤ 6 * n2 * a2 * (a2 + 1) := by gcongr
  have h2 : 3 * d * (2 * a1 + 1) * n1 * (n1 - 1) ≤ 3 * d * (2 * a2 + 1) * n2 * (n2 - 1) := by
    have : n1 - 1 ≤ n2 - 1 := by omega
    gcongr
  have h3 : d * d * n1 * (n1 - 1) * (2 * n1 - 1) ≤ d * d * n2 * (n2 - 1) * (2 * n2 - 1) := by
    have h3a : n1 - 1 ≤ n2 - 1 := by omega
    have h3b : 2 * n1 - 1 ≤ 2 * n2 - 1 := by omega
    gcongr
  omega

/-- Pure-Nat exact Newton summation of a cubic sequence `y_0, y_1, ..., y_{L-1}`. -/
def cubicSum (y0 y1 y2 y3 L : ℕ) : ℕ :=
  cond (Nat.ble L 3)
    (cond (Nat.beq L 0) 0
      (cond (Nat.beq L 1) y0
        (cond (Nat.beq L 2) (Nat.add y0 y1)
          (Nat.add (Nat.add y0 y1) y2))))
    (let c2 := Nat.div (Nat.mul L (Nat.sub L 1)) 2
     let c3 := Nat.div (Nat.mul (Nat.mul L (Nat.sub L 1)) (Nat.sub L 2)) 6
     let c4 := Nat.div (Nat.mul (Nat.mul (Nat.mul L (Nat.sub L 1)) (Nat.sub L 2)) (Nat.sub L 3)) 24
     let pos := Nat.add (Nat.add (Nat.add (Nat.mul L y0) (Nat.mul c2 y1))
                  (Nat.mul c3 (Nat.add y0 y2)))
                  (Nat.mul c4 (Nat.add (Nat.mul 3 y1) y3))
     let neg := Nat.add (Nat.add (Nat.mul c2 y0) (Nat.mul (Nat.mul 2 c3) y1))
                  (Nat.mul c4 (Nat.add y0 (Nat.mul 3 y2)))
     Nat.sub pos neg)

private theorem dvd_two_mul_pred (L : ℕ) : 2 ∣ L * (L - 1) := by
  cases L with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨(k + 1) * t, by rw [ht]; ring⟩
    · exact ⟨(t + 1) * k, by rw [ht]; ring⟩

private theorem dvd_six_fall3 (L : ℕ) : 6 ∣ L * (L - 1) * (L - 2) := by
  have h : ∀ m : ℕ, 6 ∣ (m + 2) * (m + 1) * m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have eq : (k + 1 + 2) * (k + 1 + 1) * (k + 1) =
          (k + 2) * (k + 1) * k + 3 * ((k + 2) * (k + 1)) := by ring
      rw [eq]
      apply Nat.dvd_add ih
      have h2 := dvd_two_mul_pred (k + 2)
      have h2s : k + 2 - 1 = k + 1 := by omega
      rw [h2s] at h2
      rcases h2 with ⟨t, ht⟩
      exact ⟨t, by rw [ht]; ring⟩
  by_cases hL : L < 2
  · interval_cases L <;> simp
  · obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
    simpa [Nat.add_sub_cancel] using h m

private theorem dvd_24_fall4 (L : ℕ) : 24 ∣ L * (L - 1) * (L - 2) * (L - 3) := by
  have h : ∀ m : ℕ, 24 ∣ (m + 3) * (m + 2) * (m + 1) * m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have eq : (k + 1 + 3) * (k + 1 + 2) * (k + 1 + 1) * (k + 1) =
          (k + 3) * (k + 2) * (k + 1) * k + 4 * ((k + 3) * (k + 2) * (k + 1)) := by ring
      rw [eq]
      apply Nat.dvd_add ih
      have h6 := dvd_six_fall3 (k + 3)
      have e1 : k + 3 - 1 = k + 2 := by omega
      have e2 : k + 3 - 2 = k + 1 := by omega
      rw [e1, e2] at h6
      rcases h6 with ⟨t, ht⟩
      exact ⟨t, by rw [ht]; ring⟩
  by_cases hL : L < 3
  · interval_cases L <;> simp
  · obtain ⟨m, rfl⟩ : ∃ m, L = m + 3 := ⟨L - 3, by omega⟩
    have e1 : m + 3 - 1 = m + 2 := by omega
    have e2 : m + 3 - 2 = m + 1 := by omega
    have e3 : m + 3 - 3 = m := by omega
    rw [e1, e2, e3]
    exact h m

private theorem faulhaber_cubic_int (A B C D : ℤ) (L : ℕ) :
    24 * ∑ q ∈ Finset.range L, (A + B * (q : ℤ) + C * (q : ℤ) ^ 2 + D * (q : ℤ) ^ 3) =
      24 * A * L + 12 * B * L * (L - 1) + 4 * C * L * (L - 1) * (2 * L - 1) +
        6 * D * (L : ℤ) ^ 2 * ((L : ℤ) - 1) ^ 2 := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private def IsAff (fn : ℕ → ℕ) (L : ℕ) : Prop :=
  ∃ a0 da : ℤ, ∀ q, q < L → (fn q : ℤ) = a0 + da * (q : ℤ)

private def IsCub (g : ℕ → ℕ) (L : ℕ) : Prop :=
  ∃ A B C D : ℤ, ∀ q, q < L → 6 * (g q : ℤ) = A + B * (q : ℤ) + C * (q : ℤ) ^ 2 + D * (q : ℤ) ^ 3

private theorem cubicSum_eq (g : ℕ → ℕ) (L : ℕ) (hc : IsCub g L) :
    cubicSum (g 0) (g 1) (g 2) (g 3) L = ∑ q ∈ Finset.range L, g q := by
  rcases hc with ⟨A, B, C, D, h⟩
  by_cases hL : L ≤ 3
  · interval_cases L <;> simp [cubicSum, Finset.sum_range_succ, nadd']
  · have hL4 : 4 ≤ L := by omega
    unfold cubicSum
    rw [cond_ble', if_neg hL]
    dsimp only
    simp only [nadd', nsub', nmul', ndiv']
    set c2 := L * (L - 1) / 2
    set c3 := L * (L - 1) * (L - 2) / 6
    set c4 := L * (L - 1) * (L - 2) * (L - 3) / 24
    have hc2 : (2 : ℤ) * c2 = (L : ℤ) * ((L : ℤ) - 1) := by
      have h1 : 2 * c2 = L * (L - 1) := Nat.mul_div_cancel' (dvd_two_mul_pred L)
      have h2 : (2 * c2 : ℤ) = ((L * (L - 1) : ℕ) : ℤ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ L)] at h2
      push_cast at h2; exact h2
    have hc3 : (6 : ℤ) * c3 = (L : ℤ) * ((L : ℤ) - 1) * ((L : ℤ) - 2) := by
      have h1 : 6 * c3 = L * (L - 1) * (L - 2) := Nat.mul_div_cancel' (dvd_six_fall3 L)
      have h2 : (6 * c3 : ℤ) = ((L * (L - 1) * (L - 2) : ℕ) : ℤ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ L),
        Nat.cast_sub (by omega : 2 ≤ L)] at h2
      push_cast at h2; exact h2
    have hc4 : (24 : ℤ) * c4 = (L : ℤ) * ((L : ℤ) - 1) * ((L : ℤ) - 2) * ((L : ℤ) - 3) := by
      have h1 : 24 * c4 = L * (L - 1) * (L - 2) * (L - 3) := Nat.mul_div_cancel' (dvd_24_fall4 L)
      have h2 : (24 * c4 : ℤ) = ((L * (L - 1) * (L - 2) * (L - 3) : ℕ) : ℤ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ L),
        Nat.cast_sub (by omega : 2 ≤ L), Nat.cast_sub (by omega : 3 ≤ L)] at h2
      push_cast at h2; exact h2
    have h0 := h 0 (by omega); norm_num at h0
    have h1 := h 1 (by omega); norm_num at h1
    have h2 := h 2 (by omega); norm_num at h2
    have h3 := h 3 (by omega); norm_num at h3
    have hsum : 6 * (∑ q ∈ Finset.range L, (g q : ℤ)) =
        ∑ q ∈ Finset.range L, (A + B * (q : ℤ) + C * (q : ℤ) ^ 2 + D * (q : ℤ) ^ 3) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun q hq => h q (Finset.mem_range.mp hq))
    have hfaul := faulhaber_cubic_int A B C D L
    rw [← hsum] at hfaul
    set pos := L * g 0 + c2 * g 1 + c3 * (g 0 + g 2) + c4 * (3 * g 1 + g 3)
    set neg := c2 * g 0 + 2 * c3 * g 1 + c4 * (g 0 + 3 * g 2)
    have hdiff : ((pos : ℤ) - (neg : ℤ)) = ∑ q ∈ Finset.range L, (g q : ℤ) := by
      have h144 : 144 * ((pos : ℤ) - (neg : ℤ)) = 144 * ∑ q ∈ Finset.range L, (g q : ℤ) := by
        have hpos_z : (pos : ℤ) = L * g 0 + c2 * g 1 + c3 * (g 0 + g 2) + c4 * (3 * g 1 + g 3) := by
          unfold pos; push_cast; ring
        have hneg_z : (neg : ℤ) = c2 * g 0 + 2 * c3 * g 1 + c4 * (g 0 + 3 * g 2) := by
          unfold neg; push_cast; ring
        rw [hpos_z, hneg_z]
        have heq : 144 * ((L : ℤ) * g 0 + c2 * g 1 + c3 * (g 0 + g 2) + c4 * (3 * g 1 + g 3) -
            (c2 * g 0 + 2 * c3 * g 1 + c4 * (g 0 + 3 * g 2))) =
            24 * L * (6 * (g 0 : ℤ)) +
            12 * (2 * (c2 : ℤ)) * (6 * (g 1 : ℤ) - 6 * (g 0 : ℤ)) +
            4 * (6 * (c3 : ℤ)) * (6 * (g 2 : ℤ) - 2 * (6 * (g 1 : ℤ)) + 6 * (g 0 : ℤ)) +
            (24 * (c4 : ℤ)) * (6 * (g 3 : ℤ) - 3 * (6 * (g 2 : ℤ)) + 3 * (6 * (g 1 : ℤ)) - 6 * (g 0 : ℤ)) := by
          ring
        rw [heq, hc2, hc3, hc4, h0, h1, h2, h3]
        linarith
      linarith
    have hle : neg ≤ pos := by
      have hnn : (0 : ℤ) ≤ ∑ q ∈ Finset.range L, (g q : ℤ) :=
        Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      omega
    have hnat : ((pos - neg : ℕ) : ℤ) = ((∑ q ∈ Finset.range L, g q : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle, hdiff, Nat.cast_sum]
    exact Int.ofNat.inj hnat

private theorem IsCub.kPoly_div6 {a n : ℕ → ℕ} {m L : ℕ} (ha : IsAff a L) (hn : IsAff n L) :
    IsCub (fun q => kPoly (a q) m (n q) / 6) L := by
  rcases ha with ⟨a0, da, ha⟩
  rcases hn with ⟨n0, dn, hn⟩
  refine ⟨6 * n0 * a0 * (a0 + 1) + 3 * m * (2 * a0 + 1) * n0 * (n0 - 1) +
            m * m * n0 * (n0 - 1) * (2 * n0 - 1),
          6 * (dn * a0 * (a0 + 1) + n0 * da * (2 * a0 + 1)) +
            3 * m * (2 * da * n0 * (n0 - 1) + (2 * a0 + 1) * dn * (2 * n0 - 1)) +
            m * m * dn * (6 * n0 ^ 2 - 6 * n0 + 1),
          6 * (dn * da * (2 * a0 + 1) + n0 * da ^ 2) +
            3 * m * (2 * da * dn * (2 * n0 - 1) + (2 * a0 + 1) * dn ^ 2) +
            m * m * dn ^ 2 * (6 * n0 - 3),
          6 * dn * da ^ 2 + 6 * m * da * dn ^ 2 + 2 * m * m * dn ^ 3, ?_⟩
  intro q hq
  rw [kPoly_cast, ha q hq, hn q hq]
  ring

private theorem IsCub.add {g1 g2 : ℕ → ℕ} {L : ℕ} (h1 : IsCub g1 L) (h2 : IsCub g2 L) :
    IsCub (fun q => g1 q + g2 q) L := by
  rcases h1 with ⟨A1, B1, C1, D1, h1⟩
  rcases h2 with ⟨A2, B2, C2, D2, h2⟩
  refine ⟨A1 + A2, B1 + B2, C1 + C2, D1 + D2, fun q hq => ?_⟩
  push_cast
  have e1 := h1 q hq
  have e2 := h2 q hq
  linarith

private theorem IsCub.sub {g1 g2 : ℕ → ℕ} {L : ℕ} (h1 : IsCub g1 L) (h2 : IsCub g2 L)
    (hle : ∀ q, q < L → g2 q ≤ g1 q) :
    IsCub (fun q => g1 q - g2 q) L := by
  rcases h1 with ⟨A1, B1, C1, D1, h1⟩
  rcases h2 with ⟨A2, B2, C2, D2, h2⟩
  refine ⟨A1 - A2, B1 - B2, C1 - C2, D1 - D2, fun q hq => ?_⟩
  rw [Nat.cast_sub (hle q hq)]
  have e1 := h1 q hq
  have e2 := h2 q hq
  linarith

private theorem IsAff.const (c L : ℕ) : IsAff (fun _ => c) L :=
  ⟨c, 0, fun _ _ => by ring⟩

private theorem IsAff.add {f1 f2 : ℕ → ℕ} {L : ℕ} (h1 : IsAff f1 L) (h2 : IsAff f2 L) :
    IsAff (fun q => f1 q + f2 q) L := by
  rcases h1 with ⟨a1, d1, h1⟩; rcases h2 with ⟨a2, d2, h2⟩
  exact ⟨a1 + a2, d1 + d2, fun q hq => by push_cast; rw [h1 q hq, h2 q hq]; ring⟩

private theorem IsAff.sub {f1 f2 : ℕ → ℕ} {L : ℕ} (h1 : IsAff f1 L) (h2 : IsAff f2 L)
    (hle : ∀ q, q < L → f2 q ≤ f1 q) :
    IsAff (fun q => f1 q - f2 q) L := by
  rcases h1 with ⟨a1, d1, h1⟩; rcases h2 with ⟨a2, d2, h2⟩
  exact ⟨a1 - a2, d1 - d2, fun q hq => by rw [Nat.cast_sub (hle q hq), h1 q hq, h2 q hq]; ring⟩

private theorem IsAff.mul_const {f1 : ℕ → ℕ} {L : ℕ} (k : ℕ) (h1 : IsAff f1 L) :
    IsAff (fun q => k * f1 q) L := by
  rcases h1 with ⟨a1, d1, h1⟩
  exact ⟨k * a1, k * d1, fun q hq => by push_cast; rw [h1 q hq]; ring⟩

private theorem IsAff.div_pos_step (x0 k d L : ℕ) (hd : 0 < d) :
    IsAff (fun q => (x0 + k * d * q) / d) L := by
  refine ⟨(x0 / d : ℕ), (k : ℤ), fun q _ => ?_⟩
  have heq : (x0 + k * d * q) / d = x0 / d + k * q := by
    rw [show k * d * q = (k * q) * d by ring, Nat.add_mul_div_right _ _ hd]
  dsimp only; rw [heq]; push_cast; ring

private theorem IsAff.div_neg_step (x0 k d L : ℕ) (hd : 0 < d)
    (hle : ∀ q, q < L → k * d * q ≤ x0) :
    IsAff (fun q => (x0 - k * d * q) / d) L := by
  refine ⟨(x0 / d : ℕ), -(k : ℤ), fun q hq => ?_⟩
  have hle_q := hle q hq
  have hdiv : k * q ≤ x0 / d := by
    rw [Nat.le_div_iff_mul_le hd]
    calc k * q * d = k * d * q := by ring
      _ ≤ x0 := hle_q
  have heq : (x0 - k * d * q) / d = x0 / d - k * q := by
    have h1 : x0 = (x0 - k * d * q) + (k * q) * d := by
      have : k * d * q = (k * q) * d := by ring
      omega
    have h2 : x0 / d = (x0 - k * d * q) / d + k * q := by
      conv_lhs => rw [h1]
      exact Nat.add_mul_div_right _ _ hd
    omega
  dsimp only; rw [heq, Nat.cast_sub hdiv]; push_cast; ring

/-- Direct pure-Nat loop over `len` consecutive values starting at `lo`. -/
def sumRangeRec (g : ℕ → ℕ) (lo len : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => Nat.add acc (g (Nat.add lo i))) len

private theorem sumRangeRec_eq (g : ℕ → ℕ) (lo len : ℕ) :
    sumRangeRec g lo len = ∑ i ∈ Finset.range len, g (lo + i) := by
  induction len with
  | zero => rfl
  | succ k ih =>
    change Nat.add (sumRangeRec g lo k) (g (Nat.add lo k)) = _
    rw [Finset.sum_range_succ, ← ih]; rfl

/-- Sum `g (c0 + i)` over `i ∈ [0, len)` split by residue `mod P` using `cubicSum`. -/
def sumRangeStride (g : ℕ → ℕ) (c P : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.add (sumRangeStride g c P n) (g (Nat.add c (Nat.mul P n)))

private theorem sumRangeStride_eq (g : ℕ → ℕ) (c P n : ℕ) :
    sumRangeStride g c P n = ∑ q ∈ Finset.range n, g (c + P * q) := by
  induction n with
  | zero => rfl
  | succ t iht =>
    simp only [sumRangeStride, nadd', nmul', Finset.sum_range_succ, iht]

def sumStrideLoop (g : ℕ → ℕ) (c0 P len : ℕ) : ℕ → ℕ
  | 0 => 0
  | rem + 1 =>
    let cur := cond (Nat.blt rem len)
      (let cnt := Nat.add (Nat.div (Nat.sub (Nat.sub len 1) rem) P) 1
       let c := Nat.add c0 rem
       cond (Nat.ble cnt 3)
         (sumRangeStride g c P cnt)
         (cubicSum (g c) (g (Nat.add c P)) (g (Nat.add c (Nat.mul P 2)))
           (g (Nat.add c (Nat.mul P 3))) cnt))
      0
    Nat.add (sumStrideLoop g c0 P len rem) cur

def sumStride (g : ℕ → ℕ) (c0 P len : ℕ) : ℕ :=
  sumStrideLoop g c0 P len P

private theorem sumStride_partition (g : ℕ → ℕ) (c0 P len : ℕ) (hP : 0 < P) :
    (∑ rem ∈ Finset.range P,
      if rem < len then ∑ q ∈ Finset.range ((len - 1 - rem) / P + 1), g (c0 + rem + P * q) else 0) =
    ∑ i ∈ Finset.range len, g (c0 + i) := by
  induction len with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    set r0 := n % P
    have hr0 : r0 ∈ Finset.range P := Finset.mem_range.mpr (Nat.mod_lt n hP)
    rw [← Finset.add_sum_erase _ _ hr0, ← Finset.add_sum_erase _ _ hr0]
    have hrest : ∀ rem ∈ (Finset.range P).erase r0,
        (if rem < n + 1 then ∑ q ∈ Finset.range ((n + 1 - 1 - rem) / P + 1), g (c0 + rem + P * q) else 0) =
        (if rem < n then ∑ q ∈ Finset.range ((n - 1 - rem) / P + 1), g (c0 + rem + P * q) else 0) := by
      intro rem hmem
      have hne : rem ≠ n % P := (Finset.mem_erase.mp hmem).1
      have hltP : rem < P := Finset.mem_range.mp (Finset.mem_erase.mp hmem).2
      by_cases hn : rem < n
      · rw [if_pos (by omega), if_pos hn]
        have heq : (n - rem) / P = (n - 1 - rem) / P := by
          have hnd : ¬ P ∣ (n - rem) := by
            intro ⟨k, hk⟩
            have : n % P = rem := by
              have : n = rem + P * k := by omega
              rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltP]
            exact hne this.symm
          have hpos : 0 < n - rem := by omega
          have hmod : (n - rem) % P ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
          have hdiv := Nat.div_add_mod (n - rem) P
          have hmodlt : (n - rem) % P < P := Nat.mod_lt _ hP
          have h1 : n - 1 - rem = P * ((n - rem) / P) + ((n - rem) % P - 1) := by omega
          rw [h1, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega : (n - rem) % P - 1 < P), Nat.add_zero]
        simp only [Nat.add_sub_cancel, heq]
      · have hnot : ¬ rem < n + 1 := by
          intro h1
          have hrem : rem = n := by omega
          subst hrem
          exact hne (Nat.mod_eq_of_lt hltP).symm
        rw [if_neg hnot, if_neg hn]
    rw [Finset.sum_congr rfl hrest]
    have hr0_lt : r0 < n + 1 := by
      have := Nat.mod_le n P; omega
    rw [if_pos hr0_lt]
    have hdiv0 : (n + 1 - 1 - r0) / P = n / P := by
      simp only [Nat.add_sub_cancel]
      have h1 : n - n % P = P * (n / P) := by
        have := Nat.div_add_mod n P; omega
      rw [h1, Nat.mul_div_cancel_left _ hP]
    by_cases h0 : r0 < n
    · rw [if_pos h0, hdiv0]
      have hprev : (n - 1 - r0) / P + 1 = n / P := by
        have h1 : n - r0 = P * (n / P) := by
          have := Nat.div_add_mod n P; omega
        have hqpos : 0 < n / P := by
          by_contra hq
          have hq0 : n / P = 0 := Nat.eq_zero_of_not_pos hq
          rw [hq0, Nat.mul_zero] at h1
          omega
        have h2 : n - 1 - r0 = P * (n / P - 1) + (P - 1) := by
          have : P * (n / P) = P * (n / P - 1) + P := by
            conv_lhs => rw [show n / P = (n / P - 1) + 1 by omega]
            ring
          omega
        rw [h2, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega : P - 1 < P), Nat.add_zero]
        omega
      rw [hprev, Finset.sum_range_succ]
      have harg : c0 + r0 + P * (n / P) = c0 + n := by
        have := Nat.div_add_mod n P; omega
      rw [harg]; omega
    · rw [if_neg h0, hdiv0]
      have hq0 : n / P = 0 := by
        have := Nat.div_add_mod n P
        by_contra hq
        have : P * (n / P) ≥ P := Nat.le_mul_of_pos_right P (Nat.pos_of_ne_zero hq)
        omega
      have hr0_eq : r0 = n := by
        have := Nat.div_add_mod n P; rw [hq0] at this; omega
      rw [hq0, Finset.sum_range_one, hr0_eq]
      simp; omega

private theorem sumStride_eq (g : ℕ → ℕ) (c0 P len : ℕ) (hP : 0 < P)
    (hcubic : ∀ rem, rem < P → rem < len →
      IsCub (fun q => g (c0 + rem + P * q)) ((len - 1 - rem) / P + 1)) :
    sumStride g c0 P len = ∑ i ∈ Finset.range len, g (c0 + i) := by
  rw [← sumStride_partition g c0 P len hP]
  unfold sumStride
  suffices h : ∀ k, k ≤ P →
      sumStrideLoop g c0 P len k =
        ∑ rem ∈ Finset.range k,
          if rem < len then ∑ q ∈ Finset.range ((len - 1 - rem) / P + 1), g (c0 + rem + P * q) else 0 by
    exact h P le_rfl
  intro k hk
  induction k with
  | zero => simp [sumStrideLoop]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    conv_lhs => unfold sumStrideLoop
    dsimp only
    rw [nadd', cond_blt']
    congr 1
    by_cases hm : m < len
    · simp only [if_pos hm, nadd', nsub', nmul', ndiv', cond_ble']
      set cnt := (len - 1 - m) / P + 1
      by_cases hcnt : cnt ≤ 3
      · rw [if_pos hcnt]
        exact sumRangeStride_eq g (c0 + m) P cnt
      · rw [if_neg hcnt]
        have hstep := cubicSum_eq (fun q => g (c0 + m + P * q)) cnt (hcubic m (by omega) hm)
        simpa only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] using hstep
    · simp only [if_neg hm]

end ExpandedPlateauNatural6970

namespace ExpandedPlateauNatural6970

/-! ### Division-free linear bounds + `kStopHit` and `kBillR` simplification helpers -/

private theorem div_bounds (x d : ℕ) (hd : 0 < d) : d * (x / d) ≤ x ∧ x < d * (x / d) + d :=
  ⟨Nat.mul_div_le x d, by have := Nat.div_add_mod x d; have := Nat.mod_lt x hd; omega⟩

private theorem ceil_bounds (x d : ℕ) (hd : 0 < d) : x ≤ d * kCeil x d ∧ d * kCeil x d < x + d := by
  unfold kCeil; simp only [nadd', nsub', ndiv']
  have h := div_bounds (x + (d - 1)) d hd; omega

private theorem kStopHit_win {lo b0 b1 dm acc : ℕ} (hdm : 0 < dm)
    (h1 : b1 + dm * lo < b0) (h2 : b0 ≤ b1 + dm * acc) :
    kStopHit lo b0 b1 dm acc = kCeil (b0 - b1) dm := by
  have hc := ceil_bounds (b0 - b1) dm hdm
  have hle : kCeil (b0 - b1) dm ≤ acc := by
    have hlt : dm * kCeil (b0 - b1) dm < dm * (acc + 1) := by
      have hm : dm * (acc + 1) = dm * acc + dm := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_left hlt; omega
  unfold kStopHit kMin
  rw [cond_ble', if_neg (by simp only [nadd', nmul']; omega)]
  rw [cond_ble', if_pos (by simp only [nsub']; exact hle)]
  rfl

private theorem kStopHit_lose {lo b0 b1 dm acc : ℕ} (hdm : 0 < dm)
    (h1 : b1 + dm * lo < b0) (h2 : b1 + dm * acc < b0 + dm) :
    kStopHit lo b0 b1 dm acc = acc := by
  have hc := ceil_bounds (b0 - b1) dm hdm
  have hle : acc ≤ kCeil (b0 - b1) dm := by
    by_contra hlt
    have hge : kCeil (b0 - b1) dm + 1 ≤ acc := by omega
    have hm1 : dm * (kCeil (b0 - b1) dm + 1) ≤ dm * acc := Nat.mul_le_mul_left dm hge
    have hm2 : dm * (kCeil (b0 - b1) dm + 1) = dm * kCeil (b0 - b1) dm + dm := by ring
    omega
  unfold kStopHit kMin
  rw [cond_ble', if_neg (by simp only [nadd', nmul']; omega)]
  rw [cond_ble']
  by_cases he : kCeil (Nat.sub b0 b1) dm ≤ acc
  · rw [if_pos he]; simp only [nsub'] at he ⊢; omega
  · rw [if_neg he]

private theorem kStopHit_skip {lo b0 b1 dm acc : ℕ}
    (h1 : b0 ≤ b1 + dm * lo) :
    kStopHit lo b0 b1 dm acc = lo := by
  unfold kStopHit
  rw [cond_ble', if_pos (by simp only [nadd', nmul']; omega)]

private theorem kStopHit0_win {b0 b1 dm acc : ℕ} (hdm : 0 < dm)
    (h1 : b1 < b0) (h2 : b0 ≤ b1 + dm * acc) :
    kStopHit0 b0 b1 dm acc = kCeil (b0 - b1) dm := by
  have hc := ceil_bounds (b0 - b1) dm hdm
  have hle : kCeil (b0 - b1) dm ≤ acc := by
    have hlt : dm * kCeil (b0 - b1) dm < dm * (acc + 1) := by
      have hm : dm * (acc + 1) = dm * acc + dm := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_left hlt; omega
  unfold kStopHit0 kMin
  rw [cond_ble', if_neg (by omega), cond_ble', if_pos (by simp only [nsub']; exact hle)]
  rfl

private theorem kStopHit0_lose {b0 b1 dm acc : ℕ} (hdm : 0 < dm)
    (h1 : b1 < b0) (h2 : b1 + dm * acc < b0 + dm) :
    kStopHit0 b0 b1 dm acc = acc := by
  have hc := ceil_bounds (b0 - b1) dm hdm
  have hle : acc ≤ kCeil (b0 - b1) dm := by
    by_contra hlt
    have hge : kCeil (b0 - b1) dm + 1 ≤ acc := by omega
    have hm1 : dm * (kCeil (b0 - b1) dm + 1) ≤ dm * acc := Nat.mul_le_mul_left dm hge
    have hm2 : dm * (kCeil (b0 - b1) dm + 1) = dm * kCeil (b0 - b1) dm + dm := by ring
    omega
  unfold kStopHit0 kMin
  rw [cond_ble', if_neg (by omega), cond_ble']
  by_cases he : kCeil (Nat.sub b0 b1) dm ≤ acc
  · rw [if_pos he]; simp only [nsub'] at he ⊢; omega
  · rw [if_neg he]

private theorem kStopHit0_skip {b0 b1 dm acc : ℕ}
    (h1 : b0 ≤ b1) :
    kStopHit0 b0 b1 dm acc = 0 := by
  unfold kStopHit0
  rw [cond_ble', if_pos h1]

private theorem le_kStopHit0 {t b0 b1 dm acc : ℕ} (hdm : 0 < dm)
    (ht : t ≤ acc) (h1 : b1 < b0) (h2 : b1 + dm * t < b0 + dm) :
    t ≤ kStopHit0 b0 b1 dm acc := by
  have hc := ceil_bounds (b0 - b1) dm hdm
  have hle : t ≤ kCeil (b0 - b1) dm := by
    by_contra hlt
    have hge : kCeil (b0 - b1) dm + 1 ≤ t := by omega
    have hm1 : dm * (kCeil (b0 - b1) dm + 1) ≤ dm * t := Nat.mul_le_mul_left dm hge
    have hm2 : dm * (kCeil (b0 - b1) dm + 1) = dm * kCeil (b0 - b1) dm + dm := by ring
    omega
  unfold kStopHit0 kMin
  rw [cond_ble', if_neg (by omega), cond_ble']
  split_ifs <;> simp only [nsub'] at * <;> omega

private theorem kStopHit0_zero_acc (b0 b1 dm : ℕ) : kStopHit0 b0 b1 dm 0 = 0 := by
  unfold kStopHit0 kMin
  rw [cond_ble']
  split_ifs
  · rfl
  · rw [cond_ble']; split_ifs <;> omega

private theorem le_kStopHit {t lo b0 b1 dm acc : ℕ} (hdm : 0 < dm)
    (ht : t ≤ acc) (hlo : lo ≤ t) (h1 : b1 + dm * lo < b0) (h2 : b1 + dm * t < b0 + dm) :
    t ≤ kStopHit lo b0 b1 dm acc := by
  have hc := ceil_bounds (b0 - b1) dm hdm
  have hle : t ≤ kCeil (b0 - b1) dm := by
    by_contra hlt
    have hge : kCeil (b0 - b1) dm + 1 ≤ t := by omega
    have hm1 : dm * (kCeil (b0 - b1) dm + 1) ≤ dm * t := Nat.mul_le_mul_left dm hge
    have hm2 : dm * (kCeil (b0 - b1) dm + 1) = dm * kCeil (b0 - b1) dm + dm := by ring
    omega
  unfold kStopHit kMin
  rw [cond_ble', if_neg (by simp only [nadd', nmul']; omega), cond_ble']
  split_ifs <;> simp only [nsub'] at * <;> omega

private theorem kStopHit_le_acc {lo b0 b1 dm acc : ℕ} (hlo : lo ≤ acc) :
    kStopHit lo b0 b1 dm acc ≤ acc := by
  unfold kStopHit kMin
  rw [cond_ble']
  split_ifs
  · exact hlo
  · rw [cond_ble']; split_ifs <;> omega

private theorem kStopHit_eq_lo_of_acc (lo b0 b1 dm : ℕ) (hdm : 0 < dm) :
    kStopHit lo b0 b1 dm lo = lo := by
  unfold kStopHit kMin
  rw [cond_ble']
  split_ifs with h
  · rfl
  · rw [cond_ble']; split_ifs with h2
    · exfalso
      have hc := ceil_bounds (b0 - b1) dm hdm
      have h2' : kCeil (b0 - b1) dm ≤ lo := by simpa only [nsub'] using h2
      have hm : dm * kCeil (b0 - b1) dm ≤ dm * lo := Nat.mul_le_mul_left dm h2'
      have h' : ¬ b0 ≤ b1 + dm * lo := by simpa only [nadd', nmul'] using h
      omega
    · rfl

private theorem kStopHit0_eq_win_of_le {b0 b1 dm acc : ℕ}
    (h1 : b1 < b0) (h2 : kCeil (b0 - b1) dm ≤ acc) :
    kStopHit0 b0 b1 dm acc = kCeil (b0 - b1) dm := by
  unfold kStopHit0 kMin
  rw [cond_ble', if_neg (by omega), cond_ble', if_pos (by simp only [nsub']; exact h2)]
  rfl

private theorem kStopHit_eq_win_of_le {lo b0 b1 dm acc : ℕ}
    (h1 : b1 + dm * lo < b0) (h2 : kCeil (b0 - b1) dm ≤ acc) :
    kStopHit lo b0 b1 dm acc = kCeil (b0 - b1) dm := by
  unfold kStopHit kMin
  rw [cond_ble', if_neg (by simp only [nadd', nmul']; omega), cond_ble', if_pos (by simp only [nsub']; exact h2)]
  rfl

private theorem kBillR_empty (lo b m : ℕ) : kBillR lo lo b m = 0 := by
  unfold kBillR; rw [cond_ble', if_pos le_rfl]

private theorem kBillR_in_band {lo hi b m : ℕ} (hm : 0 < m)
    (h1 : lo < hi) (h2 : 10000 ≤ b + m * lo) (h3 : b + m * (hi - 1) < 11835) :
    kBillR lo hi b m = kPoly (b + m * lo - 10000) m (hi - lo) / 6 := by
  unfold kBillR kBillRY kClipYR kClipFromR kMax kCeil
  simp only [nadd', nsub', nmul', ndiv', cond_ble']
  rw [if_neg (by omega), if_pos h2]
  have hlt1 : ¬ (11835 ≤ b + m * lo) := by
    have : m * lo ≤ m * (hi - 1) := Nat.mul_le_mul_left m (by omega)
    omega
  rw [if_neg hlt1]
  have hceil : hi ≤ (11835 - b + (m - 1)) / m := by
    rw [Nat.le_div_iff_mul_le hm]
    have : hi * m = m * (hi - 1) + m := by
      conv_lhs => rw [show hi = (hi - 1) + 1 by omega]
      ring
    omega
  have hmax : hi ≤ if lo ≤ (11835 - b + (m - 1)) / m then (11835 - b + (m - 1)) / m else lo := by
    split_ifs <;> omega
  rw [if_pos hmax, Nat.sub_zero]

private theorem kBillR_clip_lo {lo hi b m : ℕ} (hm : 0 < m)
    (h1 : lo < hi) (h2 : b + m * lo < 10000)
    (h3 : lo ≤ kCeil (10000 - b) m) (h4 : kCeil (10000 - b) m < hi)
    (h5 : b + m * (hi - 1) < 11835) :
    kBillR lo hi b m =
      kPoly (b + m * kCeil (10000 - b) m - 10000) m (hi - kCeil (10000 - b) m) / 6 := by
  unfold kBillR kBillRY kClipYR kClipFromR kMax
  simp only [nadd', nsub', nmul', ndiv', cond_ble']
  rw [if_neg (by omega), if_neg (by omega), if_pos h3, if_neg (by omega)]
  have hlt1 : ¬ (11835 ≤ b + m * lo) := by omega
  rw [if_neg hlt1]
  have hceil : hi ≤ kCeil (11835 - b) m := by
    unfold kCeil; simp only [nadd', nsub', ndiv']
    rw [Nat.le_div_iff_mul_le hm]
    have : hi * m = m * (hi - 1) + m := by
      conv_lhs => rw [show hi = (hi - 1) + 1 by omega]
      ring
    omega
  have hmax : hi ≤ if lo ≤ kCeil (11835 - b) m then kCeil (11835 - b) m else lo := by
    split_ifs <;> omega
  rw [if_pos hmax, Nat.sub_zero]

private theorem kBillR_clip_hi {lo hi b m : ℕ}
    (h1 : lo < hi) (h2 : 10000 ≤ b + m * lo) (h3 : b + m * lo < 11835)
    (h4 : lo ≤ kCeil (11835 - b) m) (h5 : kCeil (11835 - b) m < hi) :
    kBillR lo hi b m =
      kPoly (b + m * lo - 10000) m (hi - lo) / 6 -
      kPoly (b + m * kCeil (11835 - b) m - 11835) m (hi - kCeil (11835 - b) m) / 6 := by
  unfold kBillR kBillRY kClipYR kClipFromR kMax
  simp only [nadd', nsub', nmul', ndiv', cond_ble']
  rw [if_neg (by omega), if_pos h2, if_neg (by omega), if_pos h4, if_neg (by omega)]

private theorem kBillR_above {lo hi b m : ℕ}
    (h1 : lo < hi) (h2 : 11835 ≤ b + m * lo) :
    kBillR lo hi b m =
      kPoly (b + m * lo - 10000) m (hi - lo) / 6 -
      kPoly (b + m * lo - 11835) m (hi - lo) / 6 := by
  unfold kBillR kBillRY kClipYR
  simp only [nadd', nsub', nmul', ndiv', cond_ble']
  rw [if_neg (by omega), if_pos (by omega), if_pos h2]

/-! ### Explicit strip evaluator `kStripAt` and 6 regime closed forms -/

def kStripAt (f r c : ℕ) : ℕ :=
  let s := Nat.add (Nat.mul 2 c) (Nat.mul 3 f)
  kStripR f c r (Nat.sub 1679 s) (Nat.sub 500 f) (Nat.div (Nat.sub (Nat.sub 1682 r) s) 3)

private theorem kColumnsU_eq_sum_strips (f N : ℕ) :
    kColumnsU f (Nat.sub 500 f) 0 N =
      (∑ c ∈ Finset.range N, kStripAt f 0 c) +
      (∑ c ∈ Finset.range N, kStripAt f 1 c) +
      (∑ c ∈ Finset.range N, kStripAt f 2 c) := by
  induction N with
  | zero => simp [kColumnsU]
  | succ k ih =>
    change Nat.add (kColumnsU f (Nat.sub 500 f) 0 k) (kColumnU f (Nat.sub 500 f) (Nat.add 0 k)) = _
    rw [nadd', ih, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    unfold kColumnU kColumnS kStripAt
    simp only [nadd', nsub', nmul', ndiv', Nat.zero_add]
    have e0 : 1682 - 0 = 1682 := rfl
    have e1 : 1682 - 1 = 1681 := rfl
    have e2 : 1682 - 2 = 1680 := rfl
    rw [e0, e1, e2]; omega

/-! ### Pure-Nat ray helper functions for the 6 regimes -/

def rB0Lo (f r c : ℕ) : ℕ := Nat.add (Nat.add (Nat.add 9642 r) (Nat.mul 4 f)) (Nat.mul 2 c)
def rB0Hi (f r c : ℕ) : ℕ := Nat.add (Nat.add (Nat.add 9142 r) (Nat.mul 5 f)) (Nat.mul 3 c)
def rB1 (f r c : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (Nat.add 9642 (Nat.mul 2 r)) (Nat.mul 4 f)) (Nat.mul 3 c))
    (Nat.div (Nat.sub (Nat.sub 1679 (Nat.mul 3 f)) c) 2)
def rB2 (f r c : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (Nat.add 9642 (Nat.mul 2 r)) (Nat.mul 4 f)) (Nat.mul 3 c))
    (Nat.div (Nat.sub (Nat.sub (Nat.sub 3858 (Nat.mul 7 f)) r) (Nat.mul 4 c)) 3)
def rB3 (f r c : ℕ) : ℕ := Nat.add (Nat.add (Nat.add 7963 (Nat.mul 3 r)) (Nat.mul 7 f)) (Nat.mul 5 c)
def rB5 (f r c : ℕ) : ℕ := Nat.add (Nat.add (Nat.add 6284 (Nat.mul 4 r)) (Nat.mul 10 f)) (Nat.mul 7 c)
def rN (f r c : ℕ) : ℕ := Nat.div (Nat.sub (Nat.sub (Nat.sub 1682 r) (Nat.mul 3 f)) (Nat.mul 2 c)) 3

def gR1_0 (f r c : ℕ) : ℕ :=
  let b0 := rB0Lo f r c; let b1 := rB1 f r c
  let s01 := kCeil (Nat.sub b0 b1) 3
  let st0 := kCeil (Nat.sub 10000 b0) 3
  Nat.div (kPoly (Nat.sub (Nat.add b0 (Nat.mul 3 st0)) 10000) 3 (Nat.sub s01 st0)) 6

def gR1_13 (f r c : ℕ) : ℕ :=
  let b0 := rB0Lo f r c; let b1 := rB1 f r c; let b3 := rB3 f r c; let b5 := rB5 f r c
  let s01 := kCeil (Nat.sub b0 b1) 3
  let s13 := kCeil (Nat.sub b1 b3) 2
  let s35 := kCeil (Nat.sub b3 b5) 4
  Nat.add
    (Nat.div (kPoly (Nat.sub (Nat.add b1 (Nat.mul 6 s01)) 10000) 6 (Nat.sub s13 s01)) 6)
    (Nat.div (kPoly (Nat.sub (Nat.add b3 (Nat.mul 8 s13)) 10000) 8 (Nat.sub s35 s13)) 6)

def gR2_013 (f r c : ℕ) : ℕ :=
  let b0 := rB0Lo f r c; let b1 := rB1 f r c; let b3 := rB3 f r c; let b5 := rB5 f r c
  let s01 := kCeil (Nat.sub b0 b1) 3
  let s13 := kCeil (Nat.sub b1 b3) 2
  let s35 := kCeil (Nat.sub b3 b5) 4
  Nat.add (Nat.add
    (Nat.div (kPoly (Nat.sub b0 10000) 3 s01) 6)
    (Nat.div (kPoly (Nat.sub (Nat.add b1 (Nat.mul 6 s01)) 10000) 6 (Nat.sub s13 s01)) 6))
    (Nat.div (kPoly (Nat.sub (Nat.add b3 (Nat.mul 8 s13)) 10000) 8 (Nat.sub s35 s13)) 6)

def gR5a (f r c : ℕ) : ℕ :=
  let n := rN f r c; let b3 := rB3 f r c; let b5 := rB5 f r c
  let s35 := kCeil (Nat.sub b3 b5) 4
  Nat.div (kPoly (Nat.sub (Nat.add b5 (Nat.mul 12 s35)) 10000) 12 (Nat.sub n s35)) 6

def gR5b (f r c : ℕ) : ℕ :=
  let n := rN f r c; let b5 := rB5 f r c
  let st5 := kCeil (Nat.sub 11835 b5) 12
  Nat.div (kPoly (Nat.sub (Nat.add b5 (Nat.mul 12 st5)) 11835) 12 (Nat.sub n st5)) 6

def gR3_6 (f r c : ℕ) : ℕ :=
  let n := rN f r c; let b0 := rB0Lo f r c; let b1 := rB1 f r c
  let b2 := rB2 f r c; let b3 := rB3 f r c; let b5 := rB5 f r c
  let s01 := kCeil (Nat.sub b0 b1) 3
  let s12 := Nat.sub b1 b2
  let s23 := Nat.sub b2 b3
  let s35 := kCeil (Nat.sub b3 b5) 4
  Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.div (kPoly (Nat.sub b0 10000) 3 s01) 6)
    (Nat.div (kPoly (Nat.sub (Nat.add b1 (Nat.mul 6 s01)) 10000) 6 (Nat.sub s12 s01)) 6))
    (Nat.div (kPoly (Nat.sub (Nat.add b2 (Nat.mul 7 s12)) 10000) 7 (Nat.sub s23 s12)) 6))
    (Nat.div (kPoly (Nat.sub (Nat.add b3 (Nat.mul 8 s23)) 10000) 8 (Nat.sub s35 s23)) 6))
    (Nat.div (kPoly (Nat.sub (Nat.add b5 (Nat.mul 12 s35)) 10000) 12 (Nat.sub n s35)) 6)

def gR4_6 (f r c : ℕ) : ℕ :=
  let n := rN f r c; let b0 := rB0Hi f r c
  let b2 := rB2 f r c; let b3 := rB3 f r c; let b5 := rB5 f r c
  let s02 := kCeil (Nat.sub b0 b2) 4
  let s23 := Nat.sub b2 b3
  let s35 := kCeil (Nat.sub b3 b5) 4
  Nat.add (Nat.add (Nat.add
    (Nat.div (kPoly (Nat.sub b0 10000) 3 s02) 6)
    (Nat.div (kPoly (Nat.sub (Nat.add b2 (Nat.mul 7 s02)) 10000) 7 (Nat.sub s23 s02)) 6))
    (Nat.div (kPoly (Nat.sub (Nat.add b3 (Nat.mul 8 s23)) 10000) 8 (Nat.sub s35 s23)) 6))
    (Nat.sub
      (Nat.div (kPoly (Nat.sub (Nat.add b5 (Nat.mul 12 s35)) 10000) 12 (Nat.sub n s35)) 6)
      (Nat.div (kPoly (Nat.sub (Nat.add b5 (Nat.mul 12 s35)) 11835) 12 (Nat.sub n s35)) 6))

def gR3b (f r c : ℕ) : ℕ :=
  let b3 := rB3 f r c; let b5 := rB5 f r c
  let s35 := kCeil (Nat.sub b3 b5) 4
  let st3 := kCeil (Nat.sub 11835 b3) 8
  Nat.div (kPoly (Nat.sub (Nat.add b3 (Nat.mul 8 st3)) 11835) 8 (Nat.sub s35 st3)) 6

def gR5_6 (f r c : ℕ) : ℕ :=
  let n := rN f r c; let b3 := rB3 f r c; let b5 := rB5 f r c
  let s35 := kCeil (Nat.sub b3 b5) 4
  Nat.add
    (Nat.div (kPoly (Nat.sub b3 10000) 8 s35) 6)
    (Nat.sub
      (Nat.div (kPoly (Nat.sub (Nat.add b5 (Nat.mul 12 s35)) 10000) 12 (Nat.sub n s35)) 6)
      (Nat.div (kPoly (Nat.sub (Nat.add b5 (Nat.mul 12 s35)) 11835) 12 (Nat.sub n s35)) 6))

def gR6_6 (f r c : ℕ) : ℕ :=
  let n := rN f r c; let b3 := rB3 f r c; let b5 := rB5 f r c
  let s35 := kCeil (Nat.sub b3 b5) 4
  Nat.add
    (Nat.sub
      (Nat.div (kPoly (Nat.sub b3 10000) 8 s35) 6)
      (Nat.div (kPoly (Nat.sub b3 11835) 8 s35) 6))
    (Nat.sub
      (Nat.div (kPoly (Nat.sub (Nat.add b5 (Nat.mul 12 s35)) 10000) 12 (Nat.sub n s35)) 6)
      (Nat.div (kPoly (Nat.sub (Nat.add b5 (Nat.mul 12 s35)) 11835) 12 (Nat.sub n s35)) 6))

def sumR1 (f r lo len : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (sumStride (gR1_0 f r) lo 6 len) (sumStride (gR1_13 f r) lo 4 len))
    (sumStride (gR5a f r) lo 6 len)) (sumStride (gR5b f r) lo 12 len)

def sumR2 (f r lo len : ℕ) : ℕ :=
  Nat.sub (Nat.add (sumStride (gR2_013 f r) lo 4 len) (sumStride (gR5a f r) lo 6 len))
    (sumStride (gR5b f r) lo 12 len)

def sumR3 (f r lo len : ℕ) : ℕ :=
  Nat.sub (sumStride (gR3_6 f r) lo 6 len) (sumStride (gR5b f r) lo 12 len)

def sumR4 (f r lo len : ℕ) : ℕ :=
  Nat.sub (sumStride (gR4_6 f r) lo 6 len) (sumStride (gR3b f r) lo 8 len)

def sumR5 (f r lo len : ℕ) : ℕ :=
  Nat.sub (sumStride (gR5_6 f r) lo 6 len) (sumStride (gR3b f r) lo 8 len)

def sumR6 (f r lo len : ℕ) : ℕ :=
  sumStride (gR6_6 f r) lo 6 len

def kStripFast (f r : ℕ) : ℕ :=
  let N := Nat.div (Nat.sub 1681 (Nat.mul 3 f)) 2
  let cNo4 := Nat.div (Nat.sub f 311) 2
  let cB0 := Nat.div (Nat.sub (Nat.sub 359 r) (Nat.mul 4 f)) 2
  let cB3 := Nat.div (Nat.sub (Nat.sub 3872 (Nat.mul 3 r)) (Nat.mul 7 f)) 5
  let a1 := kMin N (kMax 4 cNo4)
  let b1 := kMax a1 (kMin N (kMin cB0 (Nat.sub 318 f)))
  let a2 := kMax b1 (kMin N (kMax 4 (kMax cNo4 cB0)))
  let b2 := kMax a2 (kMin N (Nat.sub 318 f))
  let a3 := kMax b2 (kMin N (kMax 4 (kMax cNo4 (Nat.sub 330 f))))
  let b3 := kMax a3 (kMin N (Nat.sub 493 f))
  let a4 := kMax b3 (kMin N (kMax cNo4 (Nat.sub 524 f)))
  let b4 := kMax a4 (cond (Nat.ble f 445) (kMin N (kMin (Nat.sub 583 f) cB3)) a4)
  let a5 := kMax b4 (kMin N (kMax cNo4 (Nat.sub 590 f)))
  let b5 := kMax a5 (kMin (Nat.sub N 6) cB3)
  let a6 := kMax b5 (kMin N (kMax cNo4 (kMax (Nat.sub 590 f) (Nat.add cB3 1))))
  let b6 := kMax a6 (Nat.sub N 6)
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (sumRangeRec (kStripAt f r) 0 a1)
      (sumR1 f r a1 (Nat.sub b1 a1)))
      (sumRangeRec (kStripAt f r) b1 (Nat.sub a2 b1)))
      (sumR2 f r a2 (Nat.sub b2 a2)))
      (sumRangeRec (kStripAt f r) b2 (Nat.sub a3 b2)))
      (sumR3 f r a3 (Nat.sub b3 a3)))
      (sumRangeRec (kStripAt f r) b3 (Nat.sub a4 b3)))
      (sumR4 f r a4 (Nat.sub b4 a4)))
      (sumRangeRec (kStripAt f r) b4 (Nat.sub a5 b4)))
      (sumR5 f r a5 (Nat.sub b5 a5)))
      (sumRangeRec (kStripAt f r) b5 (Nat.sub a6 b5)))
      (sumR6 f r a6 (Nat.sub b6 a6)))
      (sumRangeRec (kStripAt f r) b6 (Nat.sub N b6))

def kRowFast (f : ℕ) : ℕ :=
  Nat.add (Nat.add (kStripFast f 0) (kStripFast f 1)) (kStripFast f 2)

end ExpandedPlateauNatural6970

namespace ExpandedPlateauNatural6970

/-! ### `IsAff` helpers for ray quantities along `c = c0 + P * q` -/

private theorem isAff_rB0Lo (f r c0 P L : ℕ) :
    IsAff (fun q => rB0Lo f r (c0 + P * q)) L := by
  refine ⟨(9642 + r + 4 * f + 2 * c0 : ℕ), (2 * P : ℕ), fun q _ => ?_⟩
  unfold rB0Lo; simp only [nadd', nmul']; push_cast; ring

private theorem isAff_rB0Hi (f r c0 P L : ℕ) :
    IsAff (fun q => rB0Hi f r (c0 + P * q)) L := by
  refine ⟨(9142 + r + 5 * f + 3 * c0 : ℕ), (3 * P : ℕ), fun q _ => ?_⟩
  unfold rB0Hi; simp only [nadd', nmul']; push_cast; ring

private theorem isAff_rB3 (f r c0 P L : ℕ) :
    IsAff (fun q => rB3 f r (c0 + P * q)) L := by
  refine ⟨(7963 + 3 * r + 7 * f + 5 * c0 : ℕ), (5 * P : ℕ), fun q _ => ?_⟩
  unfold rB3; simp only [nadd', nmul']; push_cast; ring

private theorem isAff_rB5 (f r c0 P L : ℕ) :
    IsAff (fun q => rB5 f r (c0 + P * q)) L := by
  refine ⟨(6284 + 4 * r + 10 * f + 7 * c0 : ℕ), (7 * P : ℕ), fun q _ => ?_⟩
  unfold rB5; simp only [nadd', nmul']; push_cast; ring

private theorem isAff_rN (f r c0 k L : ℕ)
    (hle : ∀ q, q < L → 3 * f + 2 * (c0 + (3 * k) * q) ≤ 1682 - r) :
    IsAff (fun q => rN f r (c0 + (3 * k) * q)) L := by
  have h := IsAff.div_neg_step (1682 - r - 3 * f - 2 * c0) (2 * k) 3 L (by decide)
    (fun q hq => by
      have h1 := hle q hq
      have h2 : 2 * k * 3 * q = 2 * (3 * k * q) := by ring
      omega)
  rcases h with ⟨a0, da, h⟩
  refine ⟨a0, da, fun q hq => ?_⟩
  have h2 : 2 * k * 3 * q = 2 * (3 * k * q) := by ring
  have heq : rN f r (c0 + 3 * k * q) = (1682 - r - 3 * f - 2 * c0 - 2 * k * 3 * q) / 3 := by
    unfold rN; simp only [nadd', nsub', nmul', ndiv']; congr 1; omega
  dsimp only; rw [heq]; exact h q hq

private theorem isAff_rB1 (f r c0 k L : ℕ)
    (hle : ∀ q, q < L → 3 * f + (c0 + (2 * k) * q) ≤ 1679) :
    IsAff (fun q => rB1 f r (c0 + (2 * k) * q)) L := by
  have hd := IsAff.div_neg_step (1679 - 3 * f - c0) k 2 L (by decide)
    (fun q hq => by
      have h1 := hle q hq
      have h2 : k * 2 * q = 2 * k * q := by ring
      omega)
  rcases hd with ⟨d0, dd, hd⟩
  refine ⟨(9642 + 2 * r + 4 * f + 3 * c0 : ℕ) - d0, (6 * k : ℤ) - dd, fun q hq => ?_⟩
  have h2 : k * 2 * q = 2 * k * q := by ring
  have hsub : (1679 - 3 * f - c0 - k * 2 * q) / 2 ≤ 9642 + 2 * r + 4 * f + 3 * (c0 + 2 * k * q) := by omega
  have heq : rB1 f r (c0 + 2 * k * q) =
      (9642 + 2 * r + 4 * f + 3 * (c0 + 2 * k * q)) - (1679 - 3 * f - c0 - k * 2 * q) / 2 := by
    unfold rB1; simp only [nadd', nsub', nmul', ndiv']
    congr 2; omega
  dsimp only; rw [heq, Nat.cast_sub hsub, hd q hq]
  push_cast; ring

private theorem isAff_rB2 (f r c0 k L : ℕ)
    (hle : ∀ q, q < L → 7 * f + r + 4 * (c0 + (3 * k) * q) ≤ 3858) :
    IsAff (fun q => rB2 f r (c0 + (3 * k) * q)) L := by
  have hd := IsAff.div_neg_step (3858 - 7 * f - r - 4 * c0) (4 * k) 3 L (by decide)
    (fun q hq => by
      have h1 := hle q hq
      have h2 : 4 * k * 3 * q = 4 * (3 * k * q) := by ring
      omega)
  rcases hd with ⟨d0, dd, hd⟩
  refine ⟨(9642 + 2 * r + 4 * f + 3 * c0 : ℕ) - d0, (9 * k : ℤ) - dd, fun q hq => ?_⟩
  have h2 : 4 * k * 3 * q = 4 * (3 * k * q) := by ring
  have hsub : (3858 - 7 * f - r - 4 * c0 - 4 * k * 3 * q) / 3 ≤
      9642 + 2 * r + 4 * f + 3 * (c0 + 3 * k * q) := by omega
  have heq : rB2 f r (c0 + 3 * k * q) =
      (9642 + 2 * r + 4 * f + 3 * (c0 + 3 * k * q)) - (3858 - 7 * f - r - 4 * c0 - 4 * k * 3 * q) / 3 := by
    unfold rB2; simp only [nadd', nsub', nmul', ndiv']
    congr 2; omega
  dsimp only; rw [heq, Nat.cast_sub hsub, hd q hq]
  push_cast; ring

/-- Generic affine-div helper: if `fn q` is affine with slope `-k*d`, then `kCeil (fn q) d` is affine. -/
private theorem isAff_kCeil_neg {fn : ℕ → ℕ} {d k L : ℕ} (hd : 0 < d)
    (hstep : ∀ q, q < L → fn q + k * d * q = fn 0) :
    IsAff (fun q => kCeil (fn q) d) L := by
  have h := IsAff.div_neg_step (fn 0 + (d - 1)) k d L hd
    (fun q hq => by have := hstep q hq; omega)
  rcases h with ⟨a0, da, h⟩
  refine ⟨a0, da, fun q hq => ?_⟩
  have hs := hstep q hq
  have heq : kCeil (fn q) d = (fn 0 + (d - 1) - k * d * q) / d := by
    unfold kCeil; simp only [nadd', nsub', ndiv']; congr 1; omega
  dsimp only; rw [heq]; exact h q hq

private theorem isAff_s35 (f r c0 k L : ℕ)
    (hle : ∀ q, q < L → rB5 f r (c0 + (2 * k) * q) ≤ rB3 f r (c0 + (2 * k) * q)) :
    IsAff (fun q => kCeil (rB3 f r (c0 + (2 * k) * q) - rB5 f r (c0 + (2 * k) * q)) 4) L := by
  apply isAff_kCeil_neg (d := 4) (k := k) (by decide)
  intro q hq
  have h0 := hle 0 (by omega)
  have hq' := hle q hq
  unfold rB3 rB5 at h0 hq' ⊢
  simp only [nadd', nmul'] at h0 hq' ⊢
  have hk : k * 4 * q = 2 * (2 * k * q) := by ring
  omega

private theorem isAff_s01 (f r c0 k L : ℕ)
    (h1 : ∀ q, q < L → 3 * f + (c0 + (2 * k) * q) ≤ 1679)
    (h2 : ∀ q, q < L → rB1 f r (c0 + (2 * k) * q) ≤ rB0Lo f r (c0 + (2 * k) * q)) :
    IsAff (fun q => kCeil (rB0Lo f r (c0 + (2 * k) * q) - rB1 f r (c0 + (2 * k) * q)) 3) L := by
  apply isAff_kCeil_neg (d := 3) (k := k) (by decide)
  intro q hq
  have h10 := h1 0 (by omega); have h1q := h1 q hq
  have h20 := h2 0 (by omega); have h2q := h2 q hq
  unfold rB0Lo rB1 at h20 h2q ⊢
  simp only [nadd', nsub', nmul', ndiv'] at h20 h2q ⊢
  set t := k * q
  have ht2 : 2 * k * q = 2 * t := by ring
  have ht3 : k * 3 * q = 3 * t := by ring
  have hdiv : (1679 - 3 * f - (c0 + 2 * k * q)) / 2 + t = (1679 - 3 * f - c0) / 2 := by
    have ha : 1679 - 3 * f - c0 = (1679 - 3 * f - (c0 + 2 * k * q)) + t * 2 := by omega
    conv_rhs => rw [ha]
    exact (Nat.add_mul_div_right _ _ (by decide)).symm
  omega

private theorem isAff_s13 (f r c0 k L : ℕ)
    (h1 : ∀ q, q < L → 3 * f + (c0 + (4 * k) * q) ≤ 1679)
    (h2 : ∀ q, q < L → rB3 f r (c0 + (4 * k) * q) ≤ rB1 f r (c0 + (4 * k) * q)) :
    IsAff (fun q => kCeil (rB1 f r (c0 + (4 * k) * q) - rB3 f r (c0 + (4 * k) * q)) 2) L := by
  apply isAff_kCeil_neg (d := 2) (k := 3 * k) (by decide)
  intro q hq
  have h10 := h1 0 (by omega); have h1q := h1 q hq
  have h20 := h2 0 (by omega); have h2q := h2 q hq
  unfold rB1 rB3 at h20 h2q ⊢
  simp only [nadd', nsub', nmul', ndiv'] at h20 h2q ⊢
  set t := k * q
  have ht4 : 4 * k * q = 4 * t := by ring
  have ht6 : 3 * k * 2 * q = 6 * t := by ring
  have hdiv : (1679 - 3 * f - (c0 + 4 * k * q)) / 2 + 2 * t = (1679 - 3 * f - c0) / 2 := by
    have ha : 1679 - 3 * f - c0 = (1679 - 3 * f - (c0 + 4 * k * q)) + (2 * t) * 2 := by omega
    conv_rhs => rw [ha]
    exact (Nat.add_mul_div_right _ _ (by decide)).symm
  omega

private theorem isAff_s02 (f r c0 k L : ℕ)
    (h1 : ∀ q, q < L → 7 * f + r + 4 * (c0 + (3 * k) * q) ≤ 3858)
    (h2 : ∀ q, q < L → rB2 f r (c0 + (3 * k) * q) ≤ rB0Hi f r (c0 + (3 * k) * q)) :
    IsAff (fun q => kCeil (rB0Hi f r (c0 + (3 * k) * q) - rB2 f r (c0 + (3 * k) * q)) 4) L := by
  apply isAff_kCeil_neg (d := 4) (k := k) (by decide)
  intro q hq
  have h10 := h1 0 (by omega); have h1q := h1 q hq
  have h20 := h2 0 (by omega); have h2q := h2 q hq
  unfold rB0Hi rB2 at h20 h2q ⊢
  simp only [nadd', nsub', nmul', ndiv'] at h20 h2q ⊢
  set t := k * q
  have ht3 : 3 * k * q = 3 * t := by ring
  have ht4 : k * 4 * q = 4 * t := by ring
  have hdiv : (3858 - 7 * f - r - 4 * (c0 + 3 * k * q)) / 3 + 4 * t =
      (3858 - 7 * f - r - 4 * c0) / 3 := by
    have ha : 3858 - 7 * f - r - 4 * c0 =
        (3858 - 7 * f - r - 4 * (c0 + 3 * k * q)) + (4 * t) * 3 := by omega
    conv_rhs => rw [ha]
    exact (Nat.add_mul_div_right _ _ (by decide)).symm
  omega

private theorem isAff_st0 (f r c0 k L : ℕ)
    (h1 : ∀ q, q < L → rB0Lo f r (c0 + (3 * k) * q) ≤ 10000) :
    IsAff (fun q => kCeil (10000 - rB0Lo f r (c0 + (3 * k) * q)) 3) L := by
  apply isAff_kCeil_neg (d := 3) (k := 2 * k) (by decide)
  intro q hq
  have h0 := h1 0 (by omega); have hq' := h1 q hq
  unfold rB0Lo at h0 hq' ⊢; simp only [nadd', nmul'] at h0 hq' ⊢
  have hk : 2 * k * 3 * q = 2 * (3 * k * q) := by ring
  omega

private theorem isAff_st3 (f r c0 L : ℕ)
    (h1 : ∀ q, q < L → rB3 f r (c0 + 8 * q) ≤ 11835) :
    IsAff (fun q => kCeil (11835 - rB3 f r (c0 + 8 * q)) 8) L := by
  apply isAff_kCeil_neg (d := 8) (k := 5) (by decide)
  intro q hq
  have h0 := h1 0 (by omega); have hq' := h1 q hq
  unfold rB3 at h0 hq' ⊢; simp only [nadd', nmul'] at h0 hq' ⊢; omega

private theorem isAff_st5 (f r c0 L : ℕ)
    (h1 : ∀ q, q < L → rB5 f r (c0 + 12 * q) ≤ 11835) :
    IsAff (fun q => kCeil (11835 - rB5 f r (c0 + 12 * q)) 12) L := by
  apply isAff_kCeil_neg (d := 12) (k := 7) (by decide)
  intro q hq
  have h0 := h1 0 (by omega); have hq' := h1 q hq
  unfold rB5 at h0 hq' ⊢; simp only [nadd', nmul'] at h0 hq' ⊢; omega

/-! ### Helper linking `kStripAt` ray formulas to `rB0Lo..rB5, rN` -/

private theorem kStripAt_unfold_lo (f r c : ℕ) (hf : f ≤ 500) (hr : r ≤ 2)
    (hcu : c ≤ 500 - f) (hN : 2 * c + 3 * f ≤ 1679) (hn : 0 < rN f r c) :
    kStripAt f r c =
      kInt0 (rN f r c) (rB0Lo f r c) (rB1 f r c) (rB2 f r c)
        (rB3 f r c) (rB3 f r c - (500 - f)) (rB5 f r c) := by
  unfold kStripAt kStripR kStripB rN rB0Lo rB1 rB2 rB3 rB5 kMin
  simp only [nadd', nsub', nmul', ndiv', cond_beq', cond_ble']
  have hn' : (1682 - r - (2 * c + 3 * f)) / 3 ≠ 0 := by
    unfold rN at hn; simp only [nadd', nsub', nmul', ndiv'] at hn; omega
  rw [if_neg hn', if_pos hcu]
  congr 1 <;> first | omega | (congr 1; omega) | (congr 2; omega)

private theorem kStripAt_unfold_hi (f r c : ℕ) (hf : f ≤ 500) (hr : r ≤ 2)
    (hcu : 500 - f ≤ c) (hN : 2 * c + 3 * f ≤ 1679) (hn : 0 < rN f r c) :
    kStripAt f r c =
      kInt0 (rN f r c) (rB0Hi f r c) (rB1 f r c) (rB2 f r c)
        (rB3 f r c) (rB3 f r c - (500 - f)) (rB5 f r c) := by
  unfold kStripAt kStripR kStripB rN rB0Hi rB1 rB2 rB3 rB5 kMin
  simp only [nadd', nsub', nmul', ndiv', cond_beq', cond_ble']
  have hn' : (1682 - r - (2 * c + 3 * f)) / 3 ≠ 0 := by
    unfold rN at hn; simp only [nadd', nsub', nmul', ndiv'] at hn; omega
  rw [if_neg hn']
  have hmin : (if c ≤ 500 - f then c else 500 - f) = 500 - f := by split_ifs <;> omega
  rw [hmin]
  congr 1 <;> first | omega | (congr 1; omega) | (congr 2; omega)

/-! ### Division-free ray linear bounds -/

private theorem ray_lin_core (f r c : ℕ) (hf : f ≤ 500) (hr : r ≤ 2)
    (h23 : 2 * c + 3 * f ≤ 1679) (h3858 : 7 * f + r + 4 * c ≤ 3858) :
    3 * rN f r c + r + 3 * f + 2 * c ≤ 1682 ∧
    1680 ≤ 3 * rN f r c + r + 3 * f + 2 * c ∧
    17605 + 4 * r + 11 * f + 7 * c ≤ 2 * rB1 f r c ∧
    2 * rB1 f r c ≤ 17606 + 4 * r + 11 * f + 7 * c ∧
    25068 + 7 * r + 19 * f + 13 * c ≤ 3 * rB2 f r c ∧
    3 * rB2 f r c ≤ 25070 + 7 * r + 19 * f + 13 * c ∧
    rB3 f r c = 7963 + 3 * r + 7 * f + 5 * c ∧
    rB5 f r c = 6284 + 4 * r + 10 * f + 7 * c := by
  have hN := div_bounds (1682 - r - 3 * f - 2 * c) 3 (by decide)
  have h1 := div_bounds (1679 - 3 * f - c) 2 (by decide)
  have h2 := div_bounds (3858 - 7 * f - r - 4 * c) 3 (by decide)
  have eN : rN f r c = (1682 - r - 3 * f - 2 * c) / 3 := rfl
  have e1 : rB1 f r c = (9642 + 2 * r + 4 * f + 3 * c) - (1679 - 3 * f - c) / 2 := rfl
  have e2 : rB2 f r c = (9642 + 2 * r + 4 * f + 3 * c) - (3858 - 7 * f - r - 4 * c) / 3 := rfl
  have e3 : rB3 f r c = 7963 + 3 * r + 7 * f + 5 * c := rfl
  have e5 : rB5 f r c = 6284 + 4 * r + 10 * f + 7 * c := rfl
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, e3, e5⟩

private theorem rB0Lo_eq (f r c : ℕ) : rB0Lo f r c = 9642 + r + 4 * f + 2 * c := rfl
private theorem rB0Hi_eq (f r c : ℕ) : rB0Hi f r c = 9142 + r + 5 * f + 3 * c := rfl

/-! ### Pointwise regime equalities for R1..R6 (division-free linear `omega`) -/

private theorem reassoc_R1 {p0 p1 p3 p5a p5b : ℕ} (h : p5b ≤ p5a) :
    p0 + (p1 + (p3 + (p5a - p5b))) = p0 + (p1 + p3) + p5a - p5b := by omega

private theorem reassoc_R2 {p0 p1 p3 p5a p5b : ℕ} (h : p5b ≤ p5a) :
    p0 + (p1 + (p3 + (p5a - p5b))) = p0 + p1 + p3 + p5a - p5b := by omega

private theorem reassoc_R3 {p0 p1 p2 p3 p5a p5b : ℕ} (h : p5b ≤ p5a) :
    p0 + (p1 + (p2 + (p3 + (p5a - p5b)))) = p0 + p1 + p2 + p3 + p5a - p5b ∧
    p5b ≤ p0 + p1 + p2 + p3 + p5a := by omega

private theorem reassoc_R4 {p0 p2 p3a p3b p5 : ℕ} (h : p3b ≤ p3a) :
    p0 + (p2 + ((p3a - p3b) + p5)) = p0 + p2 + p3a + p5 - p3b ∧
    p3b ≤ p0 + p2 + p3a + p5 := by omega

private theorem reassoc_R5 {p3a p3b p5 : ℕ} (h : p3b ≤ p3a) :
    (p3a - p3b) + p5 = p3a + p5 - p3b ∧ p3b ≤ p3a + p5 := by omega

private theorem kStopHit0_lo_s01 {f r c n b0 b1 b2 b3 b4 b5 s01 : ℕ}
    (hf : f ≤ 500) (hr : r ≤ 2) (hc1 : 4 ≤ c) (hc4 : f ≤ 2 * c + 312) (hhi : c + f < 493)
    (hN1 : 3 * n + r + 3 * f + 2 * c ≤ 1682) (hN2 : 1680 ≤ 3 * n + r + 3 * f + 2 * c)
    (hb0e : b0 = 9642 + r + 4 * f + 2 * c)
    (hb1a : 17605 + 4 * r + 11 * f + 7 * c ≤ 2 * b1) (hb1b : 2 * b1 ≤ 17606 + 4 * r + 11 * f + 7 * c)
    (hb2a : 25068 + 7 * r + 19 * f + 13 * c ≤ 3 * b2) (hb2b : 3 * b2 ≤ 25070 + 7 * r + 19 * f + 13 * c)
    (hb3e : b3 = 7963 + 3 * r + 7 * f + 5 * c) (hb4 : b4 + 500 = b3 + f)
    (hb5e : b5 = 6284 + 4 * r + 10 * f + 7 * c)
    (hs01_def : kCeil (b0 - b1) 3 = s01)
    (hs01a : b0 - b1 ≤ 3 * s01) (hs01b : 3 * s01 < b0 - b1 + 3) :
    kStopHit0 b0 b1 3 (kStopHit0 b0 b2 4 (kStopHit0 b0 b3 5 (kStopHit0 b0 b4 6 (kStopHit0 b0 b5 9 n)))) = s01 := by
  rw [kStopHit0_eq_win_of_le (by omega) (by
    rw [hs01_def]
    exact le_kStopHit0 (by decide)
      (le_kStopHit0 (by decide)
        (le_kStopHit0 (by decide)
          (le_kStopHit0 (by decide) (by omega) (by omega) (by omega))
          (by omega) (by omega))
        (by omega) (by omega))
      (by omega) (by omega)), hs01_def]

private theorem kStopHit_R12_rest {f r c n b0 b1 b2 b3 b4 b5 s01 s13 s35 : ℕ}
    (hf : f ≤ 500) (hr : r ≤ 2) (hc1 : 4 ≤ c) (hc4 : f ≤ 2 * c + 312) (hhi : c + f < 318)
    (hN1 : 3 * n + r + 3 * f + 2 * c ≤ 1682) (hN2 : 1680 ≤ 3 * n + r + 3 * f + 2 * c)
    (hb0e : b0 = 9642 + r + 4 * f + 2 * c)
    (hb1a : 17605 + 4 * r + 11 * f + 7 * c ≤ 2 * b1) (hb1b : 2 * b1 ≤ 17606 + 4 * r + 11 * f + 7 * c)
    (hb2a : 25068 + 7 * r + 19 * f + 13 * c ≤ 3 * b2) (hb2b : 3 * b2 ≤ 25070 + 7 * r + 19 * f + 13 * c)
    (hb3e : b3 = 7963 + 3 * r + 7 * f + 5 * c) (hb4 : b4 + 500 = b3 + f)
    (hb5e : b5 = 6284 + 4 * r + 10 * f + 7 * c)
    (hs13_def : kCeil (b1 - b3) 2 = s13) (hs35_def : kCeil (b3 - b5) 4 = s35)
    (hs01a : b0 - b1 ≤ 3 * s01) (hs01b : 3 * s01 < b0 - b1 + 3)
    (hs13a : b1 - b3 ≤ 2 * s13) (hs13b : 2 * s13 < b1 - b3 + 2)
    (hs35a : b3 - b5 ≤ 4 * s35) (hs35b : 4 * s35 < b3 - b5 + 4) :
    kStopHit s01 b1 b2 1 (kStopHit s01 b1 b3 2 (kStopHit s01 b1 b4 3 (kStopHit s01 b1 b5 6 n))) = s13 ∧
    kStopHit s13 b2 b3 1 (kStopHit s13 b2 b4 2 (kStopHit s13 b2 b5 5 n)) = s13 ∧
    kStopHit s13 b3 b4 1 (kStopHit s13 b3 b5 4 n) = s35 ∧
    kStopHit s35 b4 b5 3 n = s35 := by
  refine ⟨?_, kStopHit_skip (dm := 1) (by omega), ?_, kStopHit_skip (dm := 3) (by omega)⟩
  · rw [kStopHit_eq_win_of_le (lo := s01) (b0 := b1) (b1 := b3) (dm := 2) (by omega) (by
      rw [hs13_def]
      exact le_kStopHit (by decide)
        (le_kStopHit (by decide) (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega) (by omega)), hs13_def]
    exact kStopHit_lose (dm := 1) (by decide) (by omega) (by omega)
  · rw [kStopHit_win (dm := 4) (by decide) (by omega) (by omega), hs35_def]
    exact kStopHit_lose (dm := 1) (by decide) (by omega) (by omega)

private theorem kStripAt_eq_R1 (f r c : ℕ) (hf : f ≤ 500) (hr : r ≤ 2)
    (hc1 : 4 ≤ c) (hc4 : f ≤ 2 * c + 312) (hb0 : 2 * c + 4 * f + r < 358)
    (hhi : c + f < 318) (hN : 2 * c + 3 * f ≤ 1679) :
    kStripAt f r c = gR1_0 f r c + gR1_13 f r c + gR5a f r c - gR5b f r c ∧
    gR5b f r c ≤ gR5a f r c := by
  have hcu : c ≤ 500 - f := by omega
  have h3858 : 7 * f + r + 4 * c ≤ 3858 := by omega
  rcases ray_lin_core f r c hf hr hN h3858 with ⟨hN1, hN2, hb1a, hb1b, hb2a, hb2b, hb3e, hb5e⟩
  have hb0e := rB0Lo_eq f r c
  have hn : 0 < rN f r c := by omega
  rw [kStripAt_unfold_lo f r c hf hr hcu hN hn]
  clear hcu h3858 hn
  unfold gR1_0 gR1_13 gR5a gR5b
  dsimp only
  simp only [nadd', nsub', nmul', ndiv']
  set n := rN f r c; set b0 := rB0Lo f r c; set b1 := rB1 f r c
  set b2 := rB2 f r c; set b3 := rB3 f r c; set b4 := b3 - (500 - f); set b5 := rB5 f r c
  have hb4 : b4 + 500 = b3 + f := by omega
  clear_value n b0 b1 b2 b3 b4 b5
  set s01 := kCeil (b0 - b1) 3; set s13 := kCeil (b1 - b3) 2
  set s35 := kCeil (b3 - b5) 4; set st0 := kCeil (10000 - b0) 3; set st5 := kCeil (11835 - b5) 12
  have hs01_def : kCeil (b0 - b1) 3 = s01 := rfl
  have hs13_def : kCeil (b1 - b3) 2 = s13 := rfl
  have hs35_def : kCeil (b3 - b5) 4 = s35 := rfl
  have hst0_def : kCeil (10000 - b0) 3 = st0 := rfl
  have hst5_def : kCeil (11835 - b5) 12 = st5 := rfl
  rcases ceil_bounds (b0 - b1) 3 (by decide) with ⟨hs01a, hs01b⟩; rw [hs01_def] at hs01a hs01b
  rcases ceil_bounds (b1 - b3) 2 (by decide) with ⟨hs13a, hs13b⟩; rw [hs13_def] at hs13a hs13b
  rcases ceil_bounds (b3 - b5) 4 (by decide) with ⟨hs35a, hs35b⟩; rw [hs35_def] at hs35a hs35b
  rcases ceil_bounds (10000 - b0) 3 (by decide) with ⟨hst0a, hst0b⟩; rw [hst0_def] at hst0a hst0b
  rcases ceil_bounds (11835 - b5) 12 (by decide) with ⟨hst5a, hst5b⟩; rw [hst5_def] at hst5a hst5b
  clear_value s01 s13 s35 st0 st5
  have hhit0 : kStopHit0 b0 b1 3 (kStopHit0 b0 b2 4 (kStopHit0 b0 b3 5 (kStopHit0 b0 b4 6 (kStopHit0 b0 b5 9 n)))) = s01 :=
    kStopHit0_lo_s01 hf hr hc1 hc4 (by omega) hN1 hN2 hb0e hb1a hb1b hb2a hb2b hb3e hb4 hb5e hs01_def hs01a hs01b
  rcases kStopHit_R12_rest hf hr hc1 hc4 hhi hN1 hN2 hb0e hb1a hb1b hb2a hb2b hb3e hb4 hb5e hs13_def hs35_def hs01a hs01b hs13a hs13b hs35a hs35b with
    ⟨hhit1, hhit2, hhit3, hhit4⟩
  unfold kInt0 kStep; rw [hhit0, cond_ble', if_neg (by omega : ¬ n ≤ s01)]
  unfold kInt1 kStep; rw [hhit1, cond_ble', if_neg (by omega : ¬ n ≤ s13)]
  unfold kInt2 kStep; rw [hhit2, kBillR_empty, cond_ble', if_neg (by omega : ¬ n ≤ s13)]
  unfold kInt3 kStep; rw [hhit3, cond_ble', if_neg (by omega : ¬ n ≤ s35)]
  unfold kInt4 kStep; rw [hhit4, kBillR_empty, cond_ble', if_neg (by omega : ¬ n ≤ s35)]
  clear hhit0 hhit1 hhit2 hhit3 hhit4 hs01_def hs13_def hs35_def hb2a hb2b hb4 b2 b4
  unfold kInt5
  rw [kBillR_clip_lo (lo := 0) (hi := s01) (b := b0) (m := 3) (by decide) (by omega) (by omega) (by rw [hst0_def]; omega) (by rw [hst0_def]; omega) (by omega), hst0_def]
  rw [kBillR_in_band (lo := s01) (hi := s13) (b := b1) (m := 6) (by decide) (by omega) (by omega) (by omega)]
  rw [kBillR_in_band (lo := s13) (hi := s35) (b := b3) (m := 8) (by decide) (by omega) (by omega) (by omega)]
  rw [kBillR_clip_hi (lo := s35) (hi := n) (b := b5) (m := 12) (by omega) (by omega) (by omega) (by rw [hst5_def]; omega) (by rw [hst5_def]; omega), hst5_def]
  have hle5 : kPoly (b5 + 12 * st5 - 11835) 12 (n - st5) / 6 ≤
      kPoly (b5 + 12 * s35 - 10000) 12 (n - s35) / 6 := kPoly_div6_mono (by omega) (by omega)
  simp only [nadd', Nat.zero_add]
  exact ⟨reassoc_R1 hle5, hle5⟩

private theorem kStripAt_eq_R2 (f r c : ℕ) (hf : f ≤ 500) (hr : r ≤ 2)
    (hc1 : 4 ≤ c) (hc4 : f ≤ 2 * c + 312) (hb0 : 358 ≤ 2 * c + 4 * f + r)
    (hhi : c + f < 318) (hN : 2 * c + 3 * f ≤ 1679) :
    kStripAt f r c = gR2_013 f r c + gR5a f r c - gR5b f r c ∧
    gR5b f r c ≤ gR5a f r c := by
  have hcu : c ≤ 500 - f := by omega
  have h3858 : 7 * f + r + 4 * c ≤ 3858 := by omega
  rcases ray_lin_core f r c hf hr hN h3858 with ⟨hN1, hN2, hb1a, hb1b, hb2a, hb2b, hb3e, hb5e⟩
  have hb0e := rB0Lo_eq f r c
  have hn : 0 < rN f r c := by omega
  rw [kStripAt_unfold_lo f r c hf hr hcu hN hn]
  clear hcu h3858 hn
  unfold gR2_013 gR5a gR5b
  dsimp only
  simp only [nadd', nsub', nmul', ndiv']
  set n := rN f r c; set b0 := rB0Lo f r c; set b1 := rB1 f r c
  set b2 := rB2 f r c; set b3 := rB3 f r c; set b4 := b3 - (500 - f); set b5 := rB5 f r c
  have hb4 : b4 + 500 = b3 + f := by omega
  clear_value n b0 b1 b2 b3 b4 b5
  set s01 := kCeil (b0 - b1) 3; set s13 := kCeil (b1 - b3) 2
  set s35 := kCeil (b3 - b5) 4; set st5 := kCeil (11835 - b5) 12
  have hs01_def : kCeil (b0 - b1) 3 = s01 := rfl
  have hs13_def : kCeil (b1 - b3) 2 = s13 := rfl
  have hs35_def : kCeil (b3 - b5) 4 = s35 := rfl
  have hst5_def : kCeil (11835 - b5) 12 = st5 := rfl
  rcases ceil_bounds (b0 - b1) 3 (by decide) with ⟨hs01a, hs01b⟩; rw [hs01_def] at hs01a hs01b
  rcases ceil_bounds (b1 - b3) 2 (by decide) with ⟨hs13a, hs13b⟩; rw [hs13_def] at hs13a hs13b
  rcases ceil_bounds (b3 - b5) 4 (by decide) with ⟨hs35a, hs35b⟩; rw [hs35_def] at hs35a hs35b
  rcases ceil_bounds (11835 - b5) 12 (by decide) with ⟨hst5a, hst5b⟩; rw [hst5_def] at hst5a hst5b
  clear_value s01 s13 s35 st5
  have hhit0 : kStopHit0 b0 b1 3 (kStopHit0 b0 b2 4 (kStopHit0 b0 b3 5 (kStopHit0 b0 b4 6 (kStopHit0 b0 b5 9 n)))) = s01 :=
    kStopHit0_lo_s01 hf hr hc1 hc4 (by omega) hN1 hN2 hb0e hb1a hb1b hb2a hb2b hb3e hb4 hb5e hs01_def hs01a hs01b
  rcases kStopHit_R12_rest hf hr hc1 hc4 hhi hN1 hN2 hb0e hb1a hb1b hb2a hb2b hb3e hb4 hb5e hs13_def hs35_def hs01a hs01b hs13a hs13b hs35a hs35b with
    ⟨hhit1, hhit2, hhit3, hhit4⟩
  unfold kInt0 kStep; rw [hhit0, cond_ble', if_neg (by omega : ¬ n ≤ s01)]
  unfold kInt1 kStep; rw [hhit1, cond_ble', if_neg (by omega : ¬ n ≤ s13)]
  unfold kInt2 kStep; rw [hhit2, kBillR_empty, cond_ble', if_neg (by omega : ¬ n ≤ s13)]
  unfold kInt3 kStep; rw [hhit3, cond_ble', if_neg (by omega : ¬ n ≤ s35)]
  unfold kInt4 kStep; rw [hhit4, kBillR_empty, cond_ble', if_neg (by omega : ¬ n ≤ s35)]
  clear hhit0 hhit1 hhit2 hhit3 hhit4 hs01_def hs13_def hs35_def hb2a hb2b hb4 b2 b4
  unfold kInt5
  rw [kBillR_in_band (lo := 0) (hi := s01) (b := b0) (m := 3) (by decide) (by omega) (by omega) (by omega)]
  rw [kBillR_in_band (lo := s01) (hi := s13) (b := b1) (m := 6) (by decide) (by omega) (by omega) (by omega)]
  rw [kBillR_in_band (lo := s13) (hi := s35) (b := b3) (m := 8) (by decide) (by omega) (by omega) (by omega)]
  rw [kBillR_clip_hi (lo := s35) (hi := n) (b := b5) (m := 12) (by omega) (by omega) (by omega) (by rw [hst5_def]; omega) (by rw [hst5_def]; omega), hst5_def]
  have hle5 : kPoly (b5 + 12 * st5 - 11835) 12 (n - st5) / 6 ≤
      kPoly (b5 + 12 * s35 - 10000) 12 (n - s35) / 6 := kPoly_div6_mono (by omega) (by omega)
  simp only [nadd', Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.sub_zero]
  exact ⟨reassoc_R2 hle5, hle5⟩

private theorem kStripAt_eq_R3 (f r c : ℕ) (hf : f ≤ 500) (hr : r ≤ 2)
    (hc1 : 4 ≤ c) (hc4 : f ≤ 2 * c + 312) (hlo : 330 ≤ c + f)
    (hhi : c + f < 493) (hN : 2 * c + 3 * f ≤ 1679) :
    kStripAt f r c = gR3_6 f r c - gR5b f r c ∧ gR5b f r c ≤ gR3_6 f r c := by
  have hcu : c ≤ 500 - f := by omega
  have h3858 : 7 * f + r + 4 * c ≤ 3858 := by omega
  rcases ray_lin_core f r c hf hr hN h3858 with ⟨hN1, hN2, hb1a, hb1b, hb2a, hb2b, hb3e, hb5e⟩
  have hb0e := rB0Lo_eq f r c
  have hn : 0 < rN f r c := by omega
  rw [kStripAt_unfold_lo f r c hf hr hcu hN hn]
  clear hcu h3858 hn
  unfold gR3_6 gR5b
  dsimp only
  simp only [nadd', nsub', nmul', ndiv']
  set n := rN f r c; set b0 := rB0Lo f r c; set b1 := rB1 f r c
  set b2 := rB2 f r c; set b3 := rB3 f r c; set b4 := b3 - (500 - f); set b5 := rB5 f r c
  have hb4 : b4 + 500 = b3 + f := by omega
  clear_value n b0 b1 b2 b3 b4 b5
  set s01 := kCeil (b0 - b1) 3; set s12 := b1 - b2; set s23 := b2 - b3
  set s35 := kCeil (b3 - b5) 4; set st5 := kCeil (11835 - b5) 12
  have hs01_def : kCeil (b0 - b1) 3 = s01 := rfl
  have hs12e : kCeil (b1 - b2) 1 = s12 := by unfold kCeil; simp only [nadd', nsub', ndiv']; omega
  have hs23e : kCeil (b2 - b3) 1 = s23 := by unfold kCeil; simp only [nadd', nsub', ndiv']; omega
  have hs12_eq : s12 + b2 = b1 := by omega
  have hs23_eq : s23 + b3 = b2 := by omega
  have hs35_def : kCeil (b3 - b5) 4 = s35 := rfl
  have hst5_def : kCeil (11835 - b5) 12 = st5 := rfl
  rcases ceil_bounds (b0 - b1) 3 (by decide) with ⟨hs01a, hs01b⟩; rw [hs01_def] at hs01a hs01b
  rcases ceil_bounds (b3 - b5) 4 (by decide) with ⟨hs35a, hs35b⟩; rw [hs35_def] at hs35a hs35b
  rcases ceil_bounds (11835 - b5) 12 (by decide) with ⟨hst5a, hst5b⟩; rw [hst5_def] at hst5a hst5b
  clear_value s01 s12 s23 s35 st5
  have hhit0 : kStopHit0 b0 b1 3 (kStopHit0 b0 b2 4 (kStopHit0 b0 b3 5 (kStopHit0 b0 b4 6 (kStopHit0 b0 b5 9 n)))) = s01 :=
    kStopHit0_lo_s01 hf hr hc1 hc4 hhi hN1 hN2 hb0e hb1a hb1b hb2a hb2b hb3e hb4 hb5e hs01_def hs01a hs01b
  have hhit1 : kStopHit s01 b1 b2 1 (kStopHit s01 b1 b3 2 (kStopHit s01 b1 b4 3 (kStopHit s01 b1 b5 6 n))) = s12 := by
    rw [kStopHit_eq_win_of_le (lo := s01) (b0 := b1) (b1 := b2) (dm := 1) (by omega) (by
      rw [hs12e]
      exact le_kStopHit (by decide)
        (le_kStopHit (by decide)
          (le_kStopHit (by decide) (by omega) (by omega) (by omega) (by omega))
          (by omega) (by omega) (by omega))
        (by omega) (by omega) (by omega)), hs12e]
  have hhit2 : kStopHit s12 b2 b3 1 (kStopHit s12 b2 b4 2 (kStopHit s12 b2 b5 5 n)) = s23 := by
    rw [kStopHit_eq_win_of_le (lo := s12) (b0 := b2) (b1 := b3) (dm := 1) (by omega) (by
      rw [hs23e]
      exact le_kStopHit (by decide)
        (le_kStopHit (by decide) (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega) (by omega)), hs23e]
  have hhit3 : kStopHit s23 b3 b4 1 (kStopHit s23 b3 b5 4 n) = s35 := by
    rw [kStopHit_win (dm := 4) (by decide) (by omega) (by omega), hs35_def]
    exact kStopHit_lose (dm := 1) (by decide) (by omega) (by omega)
  have hhit4 : kStopHit s35 b4 b5 3 n = s35 := kStopHit_skip (dm := 3) (by omega)
  unfold kInt0 kStep; rw [hhit0, cond_ble', if_neg (by omega : ¬ n ≤ s01)]
  unfold kInt1 kStep; rw [hhit1, cond_ble', if_neg (by omega : ¬ n ≤ s12)]
  unfold kInt2 kStep; rw [hhit2, cond_ble', if_neg (by omega : ¬ n ≤ s23)]
  unfold kInt3 kStep; rw [hhit3, cond_ble', if_neg (by omega : ¬ n ≤ s35)]
  unfold kInt4 kStep; rw [hhit4, kBillR_empty, cond_ble', if_neg (by omega : ¬ n ≤ s35)]
  clear hhit0 hhit1 hhit2 hhit3 hhit4 hs01_def hs12e hs23e hs35_def
  unfold kInt5
  rw [kBillR_in_band (lo := 0) (hi := s01) (b := b0) (m := 3) (by decide) (by omega) (by omega) (by omega)]
  rw [kBillR_in_band (lo := s01) (hi := s12) (b := b1) (m := 6) (by decide) (by omega) (by omega) (by omega)]
  rw [kBillR_in_band (lo := s12) (hi := s23) (b := b2) (m := 7) (by decide) (by omega) (by omega) (by omega)]
  rw [kBillR_in_band (lo := s23) (hi := s35) (b := b3) (m := 8) (by decide) (by omega) (by omega) (by omega)]
  rw [kBillR_clip_hi (lo := s35) (hi := n) (b := b5) (m := 12) (by omega) (by omega) (by omega) (by rw [hst5_def]; omega) (by rw [hst5_def]; omega), hst5_def]
  have hle5 : kPoly (b5 + 12 * st5 - 11835) 12 (n - st5) / 6 ≤
      kPoly (b5 + 12 * s35 - 10000) 12 (n - s35) / 6 := kPoly_div6_mono (by omega) (by omega)
  simp only [nadd', Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.sub_zero]
  exact reassoc_R3 hle5

private theorem kStripAt_eq_R4 (f r c : ℕ) (hf : f ≤ 445) (hr : r ≤ 2)
    (hc4 : f ≤ 2 * c + 312) (hlo : 524 ≤ c + f) (hhi : c + f < 583)
    (hb3 : 5 * c + 7 * f + 3 * r + 5 ≤ 3872) (hN : 2 * c + 3 * f ≤ 1679) :
    kStripAt f r c = gR4_6 f r c - gR3b f r c ∧ gR3b f r c ≤ gR4_6 f r c := by
  have hcu : 500 - f ≤ c := by omega
  have h3858 : 7 * f + r + 4 * c ≤ 3858 := by omega
  rcases ray_lin_core f r c (by omega) hr hN h3858 with ⟨hN1, hN2, hb1a, hb1b, hb2a, hb2b, hb3e, hb5e⟩
  have hb0e := rB0Hi_eq f r c
  have hn : 0 < rN f r c := by omega
  rw [kStripAt_unfold_hi f r c (by omega) hr hcu hN hn]
  clear hcu h3858 hn
  unfold gR4_6 gR3b
  dsimp only
  simp only [nadd', nsub', nmul', ndiv']
  set n := rN f r c; set b0 := rB0Hi f r c; set b1 := rB1 f r c
  set b2 := rB2 f r c; set b3 := rB3 f r c; set b4 := b3 - (500 - f); set b5 := rB5 f r c
  have hb4 : b4 + 500 = b3 + f := by omega
  clear_value n b0 b1 b2 b3 b4 b5
  set s02 := kCeil (b0 - b2) 4; set s23 := b2 - b3
  set s35 := kCeil (b3 - b5) 4; set st3 := kCeil (11835 - b3) 8
  have hs02_def : kCeil (b0 - b2) 4 = s02 := rfl
  have hs23e : kCeil (b2 - b3) 1 = s23 := by unfold kCeil; simp only [nadd', nsub', ndiv']; omega
  have hs23_eq : s23 + b3 = b2 := by omega
  have hs35_def : kCeil (b3 - b5) 4 = s35 := rfl
  have hst3_def : kCeil (11835 - b3) 8 = st3 := rfl
  rcases ceil_bounds (b0 - b2) 4 (by decide) with ⟨hs02a, hs02b⟩; rw [hs02_def] at hs02a hs02b
  rcases ceil_bounds (b3 - b5) 4 (by decide) with ⟨hs35a, hs35b⟩; rw [hs35_def] at hs35a hs35b
  rcases ceil_bounds (11835 - b3) 8 (by decide) with ⟨hst3a, hst3b⟩; rw [hst3_def] at hst3a hst3b
  clear_value s02 s23 s35 st3
  have hhit0 : kStopHit0 b0 b1 3 (kStopHit0 b0 b2 4 (kStopHit0 b0 b3 5 (kStopHit0 b0 b4 6 (kStopHit0 b0 b5 9 n)))) = s02 := by
    rw [kStopHit0_eq_win_of_le (b0 := b0) (b1 := b2) (dm := 4) (by omega) (by
      rw [hs02_def]
      exact le_kStopHit0 (by decide)
        (le_kStopHit0 (by decide)
          (le_kStopHit0 (by decide) (by omega) (by omega) (by omega))
          (by omega) (by omega))
        (by omega) (by omega)), hs02_def]
    exact kStopHit0_lose (dm := 3) (by decide) (by omega) (by omega)
  have hhit1 : kStopHit s02 b1 b2 1 (kStopHit s02 b1 b3 2 (kStopHit s02 b1 b4 3 (kStopHit s02 b1 b5 6 n))) = s02 :=
    kStopHit_skip (dm := 1) (by omega)
  have hhit2 : kStopHit s02 b2 b3 1 (kStopHit s02 b2 b4 2 (kStopHit s02 b2 b5 5 n)) = s23 := by
    rw [kStopHit_eq_win_of_le (lo := s02) (b0 := b2) (b1 := b3) (dm := 1) (by omega) (by
      rw [hs23e]
      exact le_kStopHit (by decide)
        (le_kStopHit (by decide) (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega) (by omega)), hs23e]
  have hhit3 : kStopHit s23 b3 b4 1 (kStopHit s23 b3 b5 4 n) = s35 := by
    rw [kStopHit_win (dm := 4) (by decide) (by omega) (by omega), hs35_def]
    exact kStopHit_lose (dm := 1) (by decide) (by omega) (by omega)
  have hhit4 : kStopHit s35 b4 b5 3 n = s35 := kStopHit_skip (dm := 3) (by omega)
  unfold kInt0 kStep; rw [hhit0, cond_ble', if_neg (by omega : ¬ n ≤ s02)]
  unfold kInt1 kStep; rw [hhit1, kBillR_empty, cond_ble', if_neg (by omega : ¬ n ≤ s02)]
  unfold kInt2 kStep; rw [hhit2, cond_ble', if_neg (by omega : ¬ n ≤ s23)]
  unfold kInt3 kStep; rw [hhit3, cond_ble', if_neg (by omega : ¬ n ≤ s35)]
  unfold kInt4 kStep; rw [hhit4, kBillR_empty, cond_ble', if_neg (by omega : ¬ n ≤ s35)]
  unfold kInt5
  rw [kBillR_in_band (lo := 0) (hi := s02) (b := b0) (m := 3) (by decide) (by omega) (by omega) (by omega)]
  rw [kBillR_in_band (lo := s02) (hi := s23) (b := b2) (m := 7) (by decide) (by omega) (by omega) (by omega)]
  rw [kBillR_clip_hi (lo := s23) (hi := s35) (b := b3) (m := 8) (by omega) (by omega) (by omega) (by rw [hst3_def]; omega) (by rw [hst3_def]; omega), hst3_def]
  rw [kBillR_above (lo := s35) (hi := n) (b := b5) (m := 12) (by omega) (by omega)]
  have hle3 : kPoly (b3 + 8 * st3 - 11835) 8 (s35 - st3) / 6 ≤
      kPoly (b3 + 8 * s23 - 10000) 8 (s35 - s23) / 6 := kPoly_div6_mono (by omega) (by omega)
  simp only [nadd', Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.sub_zero]
  exact reassoc_R4 hle3

private theorem kStripAt_eq_R5 (f r c : ℕ) (hf : f ≤ 500) (hr : r ≤ 2)
    (hc4 : f ≤ 2 * c + 312) (hlo : 590 ≤ c + f)
    (hb3 : 5 * c + 7 * f + 3 * r + 5 ≤ 3872) (hN : 2 * c + 3 * f ≤ 1667) :
    kStripAt f r c = gR5_6 f r c - gR3b f r c ∧ gR3b f r c ≤ gR5_6 f r c := by
  have hcu : 500 - f ≤ c := by omega
  have h3858 : 7 * f + r + 4 * c ≤ 3858 := by omega
  have hrc := ray_lin_core f r c hf hr (by omega) h3858
  have hb0e := rB0Hi_eq f r c
  have hn : 0 < rN f r c := by omega
  rw [kStripAt_unfold_hi f r c hf hr hcu (by omega) hn]
  unfold gR5_6 gR3b
  dsimp only
  simp only [nadd', nsub', nmul', ndiv']
  set n := rN f r c; set b0 := rB0Hi f r c; set b1 := rB1 f r c
  set b2 := rB2 f r c; set b3 := rB3 f r c; set b4 := b3 - (500 - f); set b5 := rB5 f r c
  have hb4 : b4 + 500 = b3 + f := by omega
  clear_value n b0 b1 b2 b3 b4 b5
  set s35 := kCeil (b3 - b5) 4; set st3 := kCeil (11835 - b3) 8
  have hs35 := ceil_bounds (b3 - b5) 4 (by decide)
  have hst3 := ceil_bounds (11835 - b3) 8 (by decide)
  have hhit0 : kStopHit0 b0 b1 3 (kStopHit0 b0 b2 4 (kStopHit0 b0 b3 5 (kStopHit0 b0 b4 6 (kStopHit0 b0 b5 9 n)))) = 0 := by
    rw [kStopHit0_skip (b0 := b0) (b1 := b3) (dm := 5) (by omega),
        kStopHit0_zero_acc, kStopHit0_zero_acc]
  have hhit1 : kStopHit 0 b1 b2 1 (kStopHit 0 b1 b3 2 (kStopHit 0 b1 b4 3 (kStopHit 0 b1 b5 6 n))) = 0 := by
    rw [kStopHit_skip (lo := 0) (b0 := b1) (b1 := b3) (dm := 2) (by omega),
        kStopHit_eq_lo_of_acc _ _ _ _ (by decide)]
  have hhit2 : kStopHit 0 b2 b3 1 (kStopHit 0 b2 b4 2 (kStopHit 0 b2 b5 5 n)) = 0 :=
    kStopHit_skip (lo := 0) (b0 := b2) (b1 := b3) (dm := 1) (by omega)
  have hhit3 : kStopHit 0 b3 b4 1 (kStopHit 0 b3 b5 4 n) = s35 := by
    rw [kStopHit_win (dm := 4) (by decide) (by omega) (by omega)]
    exact kStopHit_lose (dm := 1) (by decide) (by omega) (by omega)
  have hhit4 : kStopHit s35 b4 b5 3 n = s35 := kStopHit_skip (dm := 3) (by omega)
  unfold kInt0 kStep; rw [hhit0, kBillR_empty, cond_ble', if_neg (by omega : ¬ n ≤ 0)]
  unfold kInt1 kStep; rw [hhit1, kBillR_empty, cond_ble', if_neg (by omega : ¬ n ≤ 0)]
  unfold kInt2 kStep; rw [hhit2, kBillR_empty, cond_ble', if_neg (by omega : ¬ n ≤ 0)]
  unfold kInt3 kStep; rw [hhit3, cond_ble', if_neg (by omega : ¬ n ≤ s35)]
  unfold kInt4 kStep; rw [hhit4, kBillR_empty, cond_ble', if_neg (by omega : ¬ n ≤ s35)]
  unfold kInt5
  rw [kBillR_clip_hi (lo := 0) (hi := s35) (b := b3) (m := 8) (by omega) (by omega) (by omega) (by omega) (by omega)]
  rw [kBillR_above (lo := s35) (hi := n) (b := b5) (m := 12) (by omega) (by omega)]
  have hle3 : kPoly (b3 + 8 * st3 - 11835) 8 (s35 - st3) / 6 ≤
      kPoly (b3 - 10000) 8 s35 / 6 := kPoly_div6_mono (by omega) (by omega)
  simp only [nadd', Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.sub_zero]
  exact reassoc_R5 hle3

private theorem kStripAt_eq_R6 (f r c : ℕ) (hf : f ≤ 500) (hr : r ≤ 2)
    (hc4 : f ≤ 2 * c + 312) (hlo : 590 ≤ c + f)
    (hb3 : 3873 ≤ 5 * c + 7 * f + 3 * r) (hN : 2 * c + 3 * f ≤ 1667) :
    kStripAt f r c = gR6_6 f r c := by
  have hcu : 500 - f ≤ c := by omega
  have h3858 : 7 * f + r + 4 * c ≤ 3858 := by omega
  have hrc := ray_lin_core f r c hf hr (by omega) h3858
  have hb0e := rB0Hi_eq f r c
  have hn : 0 < rN f r c := by omega
  rw [kStripAt_unfold_hi f r c hf hr hcu (by omega) hn]
  unfold gR6_6
  dsimp only
  simp only [nadd', nsub', nmul', ndiv']
  set n := rN f r c; set b0 := rB0Hi f r c; set b1 := rB1 f r c
  set b2 := rB2 f r c; set b3 := rB3 f r c; set b4 := b3 - (500 - f); set b5 := rB5 f r c
  have hb4 : b4 + 500 = b3 + f := by omega
  clear_value n b0 b1 b2 b3 b4 b5
  set s35 := kCeil (b3 - b5) 4
  have hs35 := ceil_bounds (b3 - b5) 4 (by decide)
  have hhit0 : kStopHit0 b0 b1 3 (kStopHit0 b0 b2 4 (kStopHit0 b0 b3 5 (kStopHit0 b0 b4 6 (kStopHit0 b0 b5 9 n)))) = 0 := by
    rw [kStopHit0_skip (b0 := b0) (b1 := b3) (dm := 5) (by omega),
        kStopHit0_zero_acc, kStopHit0_zero_acc]
  have hhit1 : kStopHit 0 b1 b2 1 (kStopHit 0 b1 b3 2 (kStopHit 0 b1 b4 3 (kStopHit 0 b1 b5 6 n))) = 0 := by
    rw [kStopHit_skip (lo := 0) (b0 := b1) (b1 := b3) (dm := 2) (by omega),
        kStopHit_eq_lo_of_acc _ _ _ _ (by decide)]
  have hhit2 : kStopHit 0 b2 b3 1 (kStopHit 0 b2 b4 2 (kStopHit 0 b2 b5 5 n)) = 0 :=
    kStopHit_skip (lo := 0) (b0 := b2) (b1 := b3) (dm := 1) (by omega)
  have hhit3 : kStopHit 0 b3 b4 1 (kStopHit 0 b3 b5 4 n) = s35 := by
    rw [kStopHit_win (dm := 4) (by decide) (by omega) (by omega)]
    exact kStopHit_lose (dm := 1) (by decide) (by omega) (by omega)
  have hhit4 : kStopHit s35 b4 b5 3 n = s35 := kStopHit_skip (dm := 3) (by omega)
  unfold kInt0 kStep; rw [hhit0, kBillR_empty, cond_ble', if_neg (by omega : ¬ n ≤ 0)]
  unfold kInt1 kStep; rw [hhit1, kBillR_empty, cond_ble', if_neg (by omega : ¬ n ≤ 0)]
  unfold kInt2 kStep; rw [hhit2, kBillR_empty, cond_ble', if_neg (by omega : ¬ n ≤ 0)]
  unfold kInt3 kStep; rw [hhit3, cond_ble', if_neg (by omega : ¬ n ≤ s35)]
  unfold kInt4 kStep; rw [hhit4, kBillR_empty, cond_ble', if_neg (by omega : ¬ n ≤ s35)]
  unfold kInt5
  rw [kBillR_above (lo := 0) (hi := s35) (b := b3) (m := 8) (by omega) (by omega)]
  rw [kBillR_above (lo := s35) (hi := n) (b := b5) (m := 12) (by omega) (by omega)]
  simp only [nadd', Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.sub_zero]

/-! ### Sum-of-difference helper and `sumR1_eq` .. `sumR6_eq` -/

private theorem finset_sum_sub_nat {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ s, g x ≤ f x) :
    (∑ x ∈ s, (f x - g x)) = (∑ x ∈ s, f x) - (∑ x ∈ s, g x) := by
  have hz : ((∑ x ∈ s, (f x - g x) : ℕ) : ℤ) =
      ((∑ x ∈ s, f x : ℕ) : ℤ) - ((∑ x ∈ s, g x : ℕ) : ℤ) := by
    rw [Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x hx => Nat.cast_sub (h x hx))
  have hle : ∑ x ∈ s, g x ≤ ∑ x ∈ s, f x := Finset.sum_le_sum h
  have hcast : ((∑ x ∈ s, (f x - g x) : ℕ) : ℤ) = ((∑ x ∈ s, f x - ∑ x ∈ s, g x : ℕ) : ℤ) := by rw [Nat.cast_sub hle, hz]
  exact Int.ofNat.inj hcast

private theorem stride_in_range {rem P len q : ℕ} (hrem : rem < len)
    (hq : q < (len - 1 - rem) / P + 1) : rem + P * q < len := by
  have h1 : q ≤ (len - 1 - rem) / P := by omega
  have h2 : P * q ≤ P * ((len - 1 - rem) / P) := Nat.mul_le_mul_left P h1
  have h3 : P * ((len - 1 - rem) / P) ≤ len - 1 - rem := Nat.mul_div_le (len - 1 - rem) P
  omega

private theorem sumR1_eq (f r lo len : ℕ) (hf : f ≤ 500) (hr : r ≤ 2)
    (hc1 : 4 ≤ lo) (hc4 : (f - 311) / 2 ≤ lo)
    (hb0 : lo + len ≤ (359 - r - 4 * f) / 2)
    (hhi : lo + len ≤ 318 - f) (hN : lo + len ≤ (1681 - 3 * f) / 2) :
    sumR1 f r lo len = ∑ i ∈ Finset.range len, kStripAt f r (lo + i) := by
  have hc4' : f ≤ 2 * lo + 312 := by omega
  have hb0' : ∀ c, lo ≤ c → c < lo + len → 2 * c + 4 * f + r < 358 := fun c _ hc => by omega
  have hhi' : ∀ c, c < lo + len → c + f < 318 := fun c hc => by omega
  have hN' : ∀ c, c < lo + len → 2 * c + 3 * f ≤ 1679 := fun c hc => by omega
  unfold sumR1
  simp only [nadd', nsub']
  have h0 : sumStride (gR1_0 f r) lo 6 len = ∑ i ∈ Finset.range len, gR1_0 f r (lo + i) := by
    apply sumStride_eq _ _ _ _ (by decide)
    intro rem _ hrem
    set L := (len - 1 - rem) / 6 + 1; set c0 := lo + rem
    have hin : ∀ q, q < L → lo ≤ c0 + 6 * q ∧ c0 + 6 * q < lo + len := fun q hq => by
      have := stride_in_range hrem hq; omega
    have hlin : ∀ q, q < L →
        let c := c0 + 6 * q
        rB1 f r c ≤ rB0Lo f r c ∧ rB0Lo f r c ≤ 10000 ∧
        10000 ≤ rB0Lo f r c + 3 * kCeil (10000 - rB0Lo f r c) 3 ∧
        kCeil (10000 - rB0Lo f r c) 3 ≤ kCeil (rB0Lo f r c - rB1 f r c) 3 := fun q hq => by
      obtain ⟨hloq, hhiq⟩ := hin q hq
      have h1 := hb0' _ hloq hhiq; have h2 := hhi' _ hhiq; have h3 := hN' _ hhiq
      have hrc := ray_lin_core f r (c0 + 6 * q) hf hr h3 (by omega)
      have hb0e := rB0Lo_eq f r (c0 + 6 * q)
      have hs01 := ceil_bounds (rB0Lo f r (c0 + 6 * q) - rB1 f r (c0 + 6 * q)) 3 (by decide)
      have hst0 := ceil_bounds (10000 - rB0Lo f r (c0 + 6 * q)) 3 (by decide)
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hb0_a := isAff_rB0Lo f r c0 6 L
    have hs01_a : IsAff (fun q => kCeil (rB0Lo f r (c0 + (2 * 3) * q) - rB1 f r (c0 + (2 * 3) * q)) 3) L :=
      isAff_s01 f r c0 3 L (fun q hq => by have := hN' _ (hin q hq).2; omega)
        (fun q hq => (hlin q hq).1)
    have hst0_a : IsAff (fun q => kCeil (10000 - rB0Lo f r (c0 + (3 * 2) * q)) 3) L :=
      isAff_st0 f r c0 2 L (fun q hq => (hlin q hq).2.1)
    exact IsCub.kPoly_div6
      (IsAff.sub (IsAff.add hb0_a (IsAff.mul_const 3 hst0_a)) (IsAff.const 10000 L)
        (fun q hq => (hlin q hq).2.2.1))
      (IsAff.sub hs01_a hst0_a (fun q hq => (hlin q hq).2.2.2))
  have h13 : sumStride (gR1_13 f r) lo 4 len = ∑ i ∈ Finset.range len, gR1_13 f r (lo + i) := by
    apply sumStride_eq _ _ _ _ (by decide)
    intro rem _ hrem
    set L := (len - 1 - rem) / 4 + 1; set c0 := lo + rem
    have hin : ∀ q, q < L → lo ≤ c0 + 4 * q ∧ c0 + 4 * q < lo + len := fun q hq => by
      have := stride_in_range hrem hq; omega
    have hlin : ∀ q, q < L →
        let c := c0 + 4 * q
        rB1 f r c ≤ rB0Lo f r c ∧ rB3 f r c ≤ rB1 f r c ∧ rB5 f r c ≤ rB3 f r c ∧
        10000 ≤ rB1 f r c + 6 * kCeil (rB0Lo f r c - rB1 f r c) 3 ∧
        kCeil (rB0Lo f r c - rB1 f r c) 3 ≤ kCeil (rB1 f r c - rB3 f r c) 2 ∧
        10000 ≤ rB3 f r c + 8 * kCeil (rB1 f r c - rB3 f r c) 2 ∧
        kCeil (rB1 f r c - rB3 f r c) 2 ≤ kCeil (rB3 f r c - rB5 f r c) 4 := fun q hq => by
      obtain ⟨hloq, hhiq⟩ := hin q hq
      have h1 := hb0' _ hloq hhiq; have h2 := hhi' _ hhiq; have h3 := hN' _ hhiq
      have hrc := ray_lin_core f r (c0 + 4 * q) hf hr h3 (by omega)
      have hb0e := rB0Lo_eq f r (c0 + 4 * q)
      have hs01 := ceil_bounds (rB0Lo f r (c0 + 4 * q) - rB1 f r (c0 + 4 * q)) 3 (by decide)
      have hs13 := ceil_bounds (rB1 f r (c0 + 4 * q) - rB3 f r (c0 + 4 * q)) 2 (by decide)
      have hs35 := ceil_bounds (rB3 f r (c0 + 4 * q) - rB5 f r (c0 + 4 * q)) 4 (by decide)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hb1_a : IsAff (fun q => rB1 f r (c0 + (2 * 2) * q)) L :=
      isAff_rB1 f r c0 2 L (fun q hq => by have := hN' _ (hin q hq).2; omega)
    have hb3_a := isAff_rB3 f r c0 4 L
    have hs01_a : IsAff (fun q => kCeil (rB0Lo f r (c0 + (2 * 2) * q) - rB1 f r (c0 + (2 * 2) * q)) 3) L :=
      isAff_s01 f r c0 2 L (fun q hq => by have := hN' _ (hin q hq).2; omega) (fun q hq => (hlin q hq).1)
    have hs13_a : IsAff (fun q => kCeil (rB1 f r (c0 + (4 * 1) * q) - rB3 f r (c0 + (4 * 1) * q)) 2) L :=
      isAff_s13 f r c0 1 L (fun q hq => by have := hN' _ (hin q hq).2; omega) (fun q hq => (hlin q hq).2.1)
    have hs35_a : IsAff (fun q => kCeil (rB3 f r (c0 + (2 * 2) * q) - rB5 f r (c0 + (2 * 2) * q)) 4) L :=
      isAff_s35 f r c0 2 L (fun q hq => (hlin q hq).2.2.1)
    exact IsCub.add
      (IsCub.kPoly_div6
        (IsAff.sub (IsAff.add hb1_a (IsAff.mul_const 6 hs01_a)) (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.2.2.1))
        (IsAff.sub hs13_a hs01_a (fun q hq => (hlin q hq).2.2.2.2.1)))
      (IsCub.kPoly_div6
        (IsAff.sub (IsAff.add hb3_a (IsAff.mul_const 8 hs13_a)) (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.2.2.2.2.1))
        (IsAff.sub hs35_a hs13_a (fun q hq => (hlin q hq).2.2.2.2.2.2)))
  have h5a : sumStride (gR5a f r) lo 6 len = ∑ i ∈ Finset.range len, gR5a f r (lo + i) := by
    apply sumStride_eq _ _ _ _ (by decide)
    intro rem _ hrem
    set L := (len - 1 - rem) / 6 + 1; set c0 := lo + rem
    have hin : ∀ q, q < L → lo ≤ c0 + 6 * q ∧ c0 + 6 * q < lo + len := fun q hq => by
      have := stride_in_range hrem hq; omega
    have hlin : ∀ q, q < L →
        let c := c0 + 6 * q
        rB5 f r c ≤ rB3 f r c ∧
        10000 ≤ rB5 f r c + 12 * kCeil (rB3 f r c - rB5 f r c) 4 ∧
        kCeil (rB3 f r c - rB5 f r c) 4 ≤ rN f r c := fun q hq => by
      obtain ⟨hloq, hhiq⟩ := hin q hq
      have h2 := hhi' _ hhiq; have h3 := hN' _ hhiq
      have hrc := ray_lin_core f r (c0 + 6 * q) hf hr h3 (by omega)
      have hs35 := ceil_bounds (rB3 f r (c0 + 6 * q) - rB5 f r (c0 + 6 * q)) 4 (by decide)
      exact ⟨by omega, by omega, by omega⟩
    have hn_a : IsAff (fun q => rN f r (c0 + (3 * 2) * q)) L :=
      isAff_rN f r c0 2 L (fun q hq => by have := hN' _ (hin q hq).2; omega)
    have hb5_a := isAff_rB5 f r c0 6 L
    have hs35_a : IsAff (fun q => kCeil (rB3 f r (c0 + 6 * q) - rB5 f r (c0 + 6 * q)) 4) L :=
      isAff_s35 f r c0 3 L (fun q hq => (hlin q hq).1)
    exact IsCub.kPoly_div6
      (IsAff.sub (IsAff.add hb5_a (IsAff.mul_const 12 hs35_a)) (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.1))
      (IsAff.sub hn_a hs35_a (fun q hq => (hlin q hq).2.2))
  have h5b : sumStride (gR5b f r) lo 12 len = ∑ i ∈ Finset.range len, gR5b f r (lo + i) := by
    apply sumStride_eq _ _ _ _ (by decide)
    intro rem _ hrem
    set L := (len - 1 - rem) / 12 + 1; set c0 := lo + rem
    have hin : ∀ q, q < L → lo ≤ c0 + 12 * q ∧ c0 + 12 * q < lo + len := fun q hq => by
      have := stride_in_range hrem hq; omega
    have hlin : ∀ q, q < L →
        let c := c0 + 12 * q
        rB5 f r c ≤ 11835 ∧
        11835 ≤ rB5 f r c + 12 * kCeil (11835 - rB5 f r c) 12 ∧
        kCeil (11835 - rB5 f r c) 12 ≤ rN f r c := fun q hq => by
      obtain ⟨hloq, hhiq⟩ := hin q hq
      have h2 := hhi' _ hhiq; have h3 := hN' _ hhiq
      have hrc := ray_lin_core f r (c0 + 12 * q) hf hr h3 (by omega)
      have hst5 := ceil_bounds (11835 - rB5 f r (c0 + 12 * q)) 12 (by decide)
      exact ⟨by omega, by omega, by omega⟩
    have hn_a : IsAff (fun q => rN f r (c0 + (3 * 4) * q)) L :=
      isAff_rN f r c0 4 L (fun q hq => by have := hN' _ (hin q hq).2; omega)
    have hb5_a := isAff_rB5 f r c0 12 L
    have hst5_a : IsAff (fun q => kCeil (11835 - rB5 f r (c0 + 12 * q)) 12) L :=
      isAff_st5 f r c0 L (fun q hq => (hlin q hq).1)
    exact IsCub.kPoly_div6
      (IsAff.sub (IsAff.add hb5_a (IsAff.mul_const 12 hst5_a)) (IsAff.const 11835 L) (fun q hq => (hlin q hq).2.1))
      (IsAff.sub hn_a hst5_a (fun q hq => (hlin q hq).2.2))
  rw [h0, h13, h5a, h5b, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [← finset_sum_sub_nat]
  · exact Finset.sum_congr rfl (fun i hi => by
      have hi' := Finset.mem_range.mp hi
      exact (kStripAt_eq_R1 f r (lo + i) hf hr (by omega) (by omega)
        (hb0' _ (by omega) (by omega)) (hhi' _ (by omega)) (hN' _ (by omega))).1.symm)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have hle := (kStripAt_eq_R1 f r (lo + i) hf hr (by omega) (by omega)
      (hb0' _ (by omega) (by omega)) (hhi' _ (by omega)) (hN' _ (by omega))).2
    omega

private theorem sumR2_eq (f r lo len : ℕ) (hf : f ≤ 500) (hr : r ≤ 2)
    (hc1 : 4 ≤ lo) (hc4 : (f - 311) / 2 ≤ lo)
    (hb0 : (359 - r - 4 * f) / 2 ≤ lo)
    (hhi : lo + len ≤ 318 - f) (hN : lo + len ≤ (1681 - 3 * f) / 2) :
    sumR2 f r lo len = ∑ i ∈ Finset.range len, kStripAt f r (lo + i) := by
  have hc4' : f ≤ 2 * lo + 312 := by omega
  have hb0' : 358 ≤ 2 * lo + 4 * f + r := by omega
  have hhi' : ∀ c, c < lo + len → c + f < 318 := fun c hc => by omega
  have hN' : ∀ c, c < lo + len → 2 * c + 3 * f ≤ 1679 := fun c hc => by omega
  unfold sumR2
  simp only [nadd', nsub']
  have h013 : sumStride (gR2_013 f r) lo 4 len = ∑ i ∈ Finset.range len, gR2_013 f r (lo + i) := by
    apply sumStride_eq _ _ _ _ (by decide)
    intro rem _ hrem
    set L := (len - 1 - rem) / 4 + 1; set c0 := lo + rem
    have hin : ∀ q, q < L → lo ≤ c0 + 4 * q ∧ c0 + 4 * q < lo + len := fun q hq => by
      have := stride_in_range hrem hq; omega
    have hlin : ∀ q, q < L →
        let c := c0 + 4 * q
        rB1 f r c ≤ rB0Lo f r c ∧ rB3 f r c ≤ rB1 f r c ∧ rB5 f r c ≤ rB3 f r c ∧
        10000 ≤ rB0Lo f r c ∧
        10000 ≤ rB1 f r c + 6 * kCeil (rB0Lo f r c - rB1 f r c) 3 ∧
        kCeil (rB0Lo f r c - rB1 f r c) 3 ≤ kCeil (rB1 f r c - rB3 f r c) 2 ∧
        10000 ≤ rB3 f r c + 8 * kCeil (rB1 f r c - rB3 f r c) 2 ∧
        kCeil (rB1 f r c - rB3 f r c) 2 ≤ kCeil (rB3 f r c - rB5 f r c) 4 := fun q hq => by
      obtain ⟨hloq, hhiq⟩ := hin q hq
      have h2 := hhi' _ hhiq; have h3 := hN' _ hhiq
      have hrc := ray_lin_core f r (c0 + 4 * q) hf hr h3 (by omega)
      have hb0e := rB0Lo_eq f r (c0 + 4 * q)
      have hs01 := ceil_bounds (rB0Lo f r (c0 + 4 * q) - rB1 f r (c0 + 4 * q)) 3 (by decide)
      have hs13 := ceil_bounds (rB1 f r (c0 + 4 * q) - rB3 f r (c0 + 4 * q)) 2 (by decide)
      have hs35 := ceil_bounds (rB3 f r (c0 + 4 * q) - rB5 f r (c0 + 4 * q)) 4 (by decide)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hb0_a := isAff_rB0Lo f r c0 4 L
    have hb1_a : IsAff (fun q => rB1 f r (c0 + (2 * 2) * q)) L :=
      isAff_rB1 f r c0 2 L (fun q hq => by have := hN' _ (hin q hq).2; omega)
    have hb3_a := isAff_rB3 f r c0 4 L
    have hs01_a : IsAff (fun q => kCeil (rB0Lo f r (c0 + (2 * 2) * q) - rB1 f r (c0 + (2 * 2) * q)) 3) L :=
      isAff_s01 f r c0 2 L (fun q hq => by have := hN' _ (hin q hq).2; omega) (fun q hq => (hlin q hq).1)
    have hs13_a : IsAff (fun q => kCeil (rB1 f r (c0 + (4 * 1) * q) - rB3 f r (c0 + (4 * 1) * q)) 2) L :=
      isAff_s13 f r c0 1 L (fun q hq => by have := hN' _ (hin q hq).2; omega) (fun q hq => (hlin q hq).2.1)
    have hs35_a : IsAff (fun q => kCeil (rB3 f r (c0 + (2 * 2) * q) - rB5 f r (c0 + (2 * 2) * q)) 4) L :=
      isAff_s35 f r c0 2 L (fun q hq => (hlin q hq).2.2.1)
    exact IsCub.add (IsCub.add
      (IsCub.kPoly_div6
        (IsAff.sub hb0_a (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.2.2.1))
        hs01_a)
      (IsCub.kPoly_div6
        (IsAff.sub (IsAff.add hb1_a (IsAff.mul_const 6 hs01_a)) (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.2.2.2.1))
        (IsAff.sub hs13_a hs01_a (fun q hq => (hlin q hq).2.2.2.2.2.1))))
      (IsCub.kPoly_div6
        (IsAff.sub (IsAff.add hb3_a (IsAff.mul_const 8 hs13_a)) (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.2.2.2.2.2.1))
        (IsAff.sub hs35_a hs13_a (fun q hq => (hlin q hq).2.2.2.2.2.2.2)))
  have h5a : sumStride (gR5a f r) lo 6 len = ∑ i ∈ Finset.range len, gR5a f r (lo + i) := by
    apply sumStride_eq _ _ _ _ (by decide)
    intro rem _ hrem
    set L := (len - 1 - rem) / 6 + 1; set c0 := lo + rem
    have hin : ∀ q, q < L → lo ≤ c0 + 6 * q ∧ c0 + 6 * q < lo + len := fun q hq => by
      have := stride_in_range hrem hq; omega
    have hlin : ∀ q, q < L →
        let c := c0 + 6 * q
        rB5 f r c ≤ rB3 f r c ∧
        10000 ≤ rB5 f r c + 12 * kCeil (rB3 f r c - rB5 f r c) 4 ∧
        kCeil (rB3 f r c - rB5 f r c) 4 ≤ rN f r c := fun q hq => by
      obtain ⟨hloq, hhiq⟩ := hin q hq
      have h2 := hhi' _ hhiq; have h3 := hN' _ hhiq
      have hrc := ray_lin_core f r (c0 + 6 * q) hf hr h3 (by omega)
      have hs35 := ceil_bounds (rB3 f r (c0 + 6 * q) - rB5 f r (c0 + 6 * q)) 4 (by decide)
      exact ⟨by omega, by omega, by omega⟩
    have hn_a : IsAff (fun q => rN f r (c0 + (3 * 2) * q)) L :=
      isAff_rN f r c0 2 L (fun q hq => by have := hN' _ (hin q hq).2; omega)
    have hb5_a := isAff_rB5 f r c0 6 L
    have hs35_a : IsAff (fun q => kCeil (rB3 f r (c0 + 6 * q) - rB5 f r (c0 + 6 * q)) 4) L :=
      isAff_s35 f r c0 3 L (fun q hq => (hlin q hq).1)
    exact IsCub.kPoly_div6
      (IsAff.sub (IsAff.add hb5_a (IsAff.mul_const 12 hs35_a)) (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.1))
      (IsAff.sub hn_a hs35_a (fun q hq => (hlin q hq).2.2))
  have h5b : sumStride (gR5b f r) lo 12 len = ∑ i ∈ Finset.range len, gR5b f r (lo + i) := by
    apply sumStride_eq _ _ _ _ (by decide)
    intro rem _ hrem
    set L := (len - 1 - rem) / 12 + 1; set c0 := lo + rem
    have hin : ∀ q, q < L → lo ≤ c0 + 12 * q ∧ c0 + 12 * q < lo + len := fun q hq => by
      have := stride_in_range hrem hq; omega
    have hlin : ∀ q, q < L →
        let c := c0 + 12 * q
        rB5 f r c ≤ 11835 ∧
        11835 ≤ rB5 f r c + 12 * kCeil (11835 - rB5 f r c) 12 ∧
        kCeil (11835 - rB5 f r c) 12 ≤ rN f r c := fun q hq => by
      obtain ⟨hloq, hhiq⟩ := hin q hq
      have h2 := hhi' _ hhiq; have h3 := hN' _ hhiq
      have hrc := ray_lin_core f r (c0 + 12 * q) hf hr h3 (by omega)
      have hst5 := ceil_bounds (11835 - rB5 f r (c0 + 12 * q)) 12 (by decide)
      exact ⟨by omega, by omega, by omega⟩
    have hn_a : IsAff (fun q => rN f r (c0 + (3 * 4) * q)) L :=
      isAff_rN f r c0 4 L (fun q hq => by have := hN' _ (hin q hq).2; omega)
    have hb5_a := isAff_rB5 f r c0 12 L
    have hst5_a : IsAff (fun q => kCeil (11835 - rB5 f r (c0 + 12 * q)) 12) L :=
      isAff_st5 f r c0 L (fun q hq => (hlin q hq).1)
    exact IsCub.kPoly_div6
      (IsAff.sub (IsAff.add hb5_a (IsAff.mul_const 12 hst5_a)) (IsAff.const 11835 L) (fun q hq => (hlin q hq).2.1))
      (IsAff.sub hn_a hst5_a (fun q hq => (hlin q hq).2.2))
  rw [h013, h5a, h5b, ← Finset.sum_add_distrib]
  rw [← finset_sum_sub_nat]
  · exact Finset.sum_congr rfl (fun i hi => by
      have hi' := Finset.mem_range.mp hi
      exact (kStripAt_eq_R2 f r (lo + i) hf hr (by omega) (by omega)
        (by omega) (hhi' _ (by omega)) (hN' _ (by omega))).1.symm)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have hle := (kStripAt_eq_R2 f r (lo + i) hf hr (by omega) (by omega)
      (by omega) (hhi' _ (by omega)) (hN' _ (by omega))).2
    omega

private theorem sumR3_eq (f r lo len : ℕ) (hf : f ≤ 500) (hr : r ≤ 2)
    (hc1 : 4 ≤ lo) (hc4 : (f - 311) / 2 ≤ lo) (hlo : 330 - f ≤ lo)
    (hhi : lo + len ≤ 493 - f) (hN : lo + len ≤ (1681 - 3 * f) / 2) :
    sumR3 f r lo len = ∑ i ∈ Finset.range len, kStripAt f r (lo + i) := by
  have hc4' : f ≤ 2 * lo + 312 := by omega
  have hlo' : 330 ≤ lo + f := by omega
  have hhi' : ∀ c, c < lo + len → c + f < 493 := fun c hc => by omega
  have hN' : ∀ c, c < lo + len → 2 * c + 3 * f ≤ 1679 := fun c hc => by omega
  unfold sumR3
  simp only [nsub']
  have h6 : sumStride (gR3_6 f r) lo 6 len = ∑ i ∈ Finset.range len, gR3_6 f r (lo + i) := by
    apply sumStride_eq _ _ _ _ (by decide)
    intro rem _ hrem
    set L := (len - 1 - rem) / 6 + 1; set c0 := lo + rem
    have hin : ∀ q, q < L → lo ≤ c0 + 6 * q ∧ c0 + 6 * q < lo + len := fun q hq => by
      have := stride_in_range hrem hq; omega
    have hlin : ∀ q, q < L →
        let c := c0 + 6 * q
        rB1 f r c ≤ rB0Lo f r c ∧ rB2 f r c ≤ rB1 f r c ∧ rB3 f r c ≤ rB2 f r c ∧ rB5 f r c ≤ rB3 f r c ∧
        10000 ≤ rB0Lo f r c ∧
        10000 ≤ rB1 f r c + 6 * kCeil (rB0Lo f r c - rB1 f r c) 3 ∧
        kCeil (rB0Lo f r c - rB1 f r c) 3 ≤ rB1 f r c - rB2 f r c ∧
        10000 ≤ rB2 f r c + 7 * (rB1 f r c - rB2 f r c) ∧
        rB1 f r c - rB2 f r c ≤ rB2 f r c - rB3 f r c ∧
        10000 ≤ rB3 f r c + 8 * (rB2 f r c - rB3 f r c) ∧
        rB2 f r c - rB3 f r c ≤ kCeil (rB3 f r c - rB5 f r c) 4 ∧
        10000 ≤ rB5 f r c + 12 * kCeil (rB3 f r c - rB5 f r c) 4 ∧
        kCeil (rB3 f r c - rB5 f r c) 4 ≤ rN f r c := fun q hq => by
      obtain ⟨hloq, hhiq⟩ := hin q hq
      have h2 := hhi' _ hhiq; have h3 := hN' _ hhiq
      have hrc := ray_lin_core f r (c0 + 6 * q) hf hr h3 (by omega)
      have hb0e := rB0Lo_eq f r (c0 + 6 * q)
      have hs01 := ceil_bounds (rB0Lo f r (c0 + 6 * q) - rB1 f r (c0 + 6 * q)) 3 (by decide)
      have hs35 := ceil_bounds (rB3 f r (c0 + 6 * q) - rB5 f r (c0 + 6 * q)) 4 (by decide)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hn_a : IsAff (fun q => rN f r (c0 + (3 * 2) * q)) L :=
      isAff_rN f r c0 2 L (fun q hq => by have := hN' _ (hin q hq).2; omega)
    have hb0_a := isAff_rB0Lo f r c0 6 L
    have hb1_a : IsAff (fun q => rB1 f r (c0 + (2 * 3) * q)) L :=
      isAff_rB1 f r c0 3 L (fun q hq => by have := hN' _ (hin q hq).2; omega)
    have hb2_a : IsAff (fun q => rB2 f r (c0 + (3 * 2) * q)) L :=
      isAff_rB2 f r c0 2 L (fun q hq => by have := hhi' _ (hin q hq).2; omega)
    have hb3_a := isAff_rB3 f r c0 6 L
    have hb5_a := isAff_rB5 f r c0 6 L
    have hs01_a : IsAff (fun q => kCeil (rB0Lo f r (c0 + (2 * 3) * q) - rB1 f r (c0 + (2 * 3) * q)) 3) L :=
      isAff_s01 f r c0 3 L (fun q hq => by have := hN' _ (hin q hq).2; omega) (fun q hq => (hlin q hq).1)
    have hs12_a : IsAff (fun q => rB1 f r (c0 + 6 * q) - rB2 f r (c0 + 6 * q)) L :=
      IsAff.sub hb1_a hb2_a (fun q hq => (hlin q hq).2.1)
    have hs23_a : IsAff (fun q => rB2 f r (c0 + 6 * q) - rB3 f r (c0 + 6 * q)) L :=
      IsAff.sub hb2_a hb3_a (fun q hq => (hlin q hq).2.2.1)
    have hs35_a : IsAff (fun q => kCeil (rB3 f r (c0 + 6 * q) - rB5 f r (c0 + 6 * q)) 4) L :=
      isAff_s35 f r c0 3 L (fun q hq => (hlin q hq).2.2.2.1)
    exact IsCub.add (IsCub.add (IsCub.add (IsCub.add
      (IsCub.kPoly_div6
        (IsAff.sub hb0_a (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.2.2.2.1))
        hs01_a)
      (IsCub.kPoly_div6
        (IsAff.sub (IsAff.add hb1_a (IsAff.mul_const 6 hs01_a)) (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.2.2.2.2.1))
        (IsAff.sub hs12_a hs01_a (fun q hq => (hlin q hq).2.2.2.2.2.2.1))))
      (IsCub.kPoly_div6
        (IsAff.sub (IsAff.add hb2_a (IsAff.mul_const 7 hs12_a)) (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.2.2.2.2.2.2.1))
        (IsAff.sub hs23_a hs12_a (fun q hq => (hlin q hq).2.2.2.2.2.2.2.2.1))))
      (IsCub.kPoly_div6
        (IsAff.sub (IsAff.add hb3_a (IsAff.mul_const 8 hs23_a)) (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.2.2.2.2.2.2.2.2.1))
        (IsAff.sub hs35_a hs23_a (fun q hq => (hlin q hq).2.2.2.2.2.2.2.2.2.2.1))))
      (IsCub.kPoly_div6
        (IsAff.sub (IsAff.add hb5_a (IsAff.mul_const 12 hs35_a)) (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.2.2.2.2.2.2.2.2.2.2.1))
        (IsAff.sub hn_a hs35_a (fun q hq => (hlin q hq).2.2.2.2.2.2.2.2.2.2.2.2)))
  have h5b : sumStride (gR5b f r) lo 12 len = ∑ i ∈ Finset.range len, gR5b f r (lo + i) := by
    apply sumStride_eq _ _ _ _ (by decide)
    intro rem _ hrem
    set L := (len - 1 - rem) / 12 + 1; set c0 := lo + rem
    have hin : ∀ q, q < L → lo ≤ c0 + 12 * q ∧ c0 + 12 * q < lo + len := fun q hq => by
      have := stride_in_range hrem hq; omega
    have hlin : ∀ q, q < L →
        let c := c0 + 12 * q
        rB5 f r c ≤ 11835 ∧
        11835 ≤ rB5 f r c + 12 * kCeil (11835 - rB5 f r c) 12 ∧
        kCeil (11835 - rB5 f r c) 12 ≤ rN f r c := fun q hq => by
      obtain ⟨hloq, hhiq⟩ := hin q hq
      have h2 := hhi' _ hhiq; have h3 := hN' _ hhiq
      have hrc := ray_lin_core f r (c0 + 12 * q) hf hr h3 (by omega)
      have hst5 := ceil_bounds (11835 - rB5 f r (c0 + 12 * q)) 12 (by decide)
      exact ⟨by omega, by omega, by omega⟩
    have hn_a : IsAff (fun q => rN f r (c0 + (3 * 4) * q)) L :=
      isAff_rN f r c0 4 L (fun q hq => by have := hN' _ (hin q hq).2; omega)
    have hb5_a := isAff_rB5 f r c0 12 L
    have hst5_a : IsAff (fun q => kCeil (11835 - rB5 f r (c0 + 12 * q)) 12) L :=
      isAff_st5 f r c0 L (fun q hq => (hlin q hq).1)
    exact IsCub.kPoly_div6
      (IsAff.sub (IsAff.add hb5_a (IsAff.mul_const 12 hst5_a)) (IsAff.const 11835 L) (fun q hq => (hlin q hq).2.1))
      (IsAff.sub hn_a hst5_a (fun q hq => (hlin q hq).2.2))
  rw [h6, h5b, ← finset_sum_sub_nat]
  · exact Finset.sum_congr rfl (fun i hi => by
      have hi' := Finset.mem_range.mp hi
      exact (kStripAt_eq_R3 f r (lo + i) hf hr (by omega) (by omega)
        (by omega) (hhi' _ (by omega)) (hN' _ (by omega))).1.symm)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact (kStripAt_eq_R3 f r (lo + i) hf hr (by omega) (by omega)
      (by omega) (hhi' _ (by omega)) (hN' _ (by omega))).2

private theorem sumR4_eq (f r lo len : ℕ) (hf : f ≤ 445) (hr : r ≤ 2)
    (hc4 : (f - 311) / 2 ≤ lo) (hlo : 524 - f ≤ lo)
    (hhi : lo + len ≤ 583 - f) (hb3 : lo + len ≤ (3872 - 3 * r - 7 * f) / 5)
    (hN : lo + len ≤ (1681 - 3 * f) / 2) :
    sumR4 f r lo len = ∑ i ∈ Finset.range len, kStripAt f r (lo + i) := by
  have hc4' : f ≤ 2 * lo + 312 := by omega
  have hlo' : 524 ≤ lo + f := by omega
  have hhi' : ∀ c, c < lo + len → c + f < 583 := fun c hc => by omega
  have hb3' : ∀ c, c < lo + len → 5 * c + 7 * f + 3 * r + 5 ≤ 3872 := fun c hc => by omega
  have hN' : ∀ c, c < lo + len → 2 * c + 3 * f ≤ 1679 := fun c hc => by omega
  unfold sumR4
  simp only [nsub']
  have h6 : sumStride (gR4_6 f r) lo 6 len = ∑ i ∈ Finset.range len, gR4_6 f r (lo + i) := by
    apply sumStride_eq _ _ _ _ (by decide)
    intro rem _ hrem
    set L := (len - 1 - rem) / 6 + 1; set c0 := lo + rem
    have hin : ∀ q, q < L → lo ≤ c0 + 6 * q ∧ c0 + 6 * q < lo + len := fun q hq => by
      have := stride_in_range hrem hq; omega
    have hlin : ∀ q, q < L →
        let c := c0 + 6 * q
        rB2 f r c ≤ rB0Hi f r c ∧ rB3 f r c ≤ rB2 f r c ∧ rB5 f r c ≤ rB3 f r c ∧
        10000 ≤ rB0Hi f r c ∧
        10000 ≤ rB2 f r c + 7 * kCeil (rB0Hi f r c - rB2 f r c) 4 ∧
        kCeil (rB0Hi f r c - rB2 f r c) 4 ≤ rB2 f r c - rB3 f r c ∧
        10000 ≤ rB3 f r c + 8 * (rB2 f r c - rB3 f r c) ∧
        rB2 f r c - rB3 f r c ≤ kCeil (rB3 f r c - rB5 f r c) 4 ∧
        11835 ≤ rB5 f r c + 12 * kCeil (rB3 f r c - rB5 f r c) 4 ∧
        kCeil (rB3 f r c - rB5 f r c) 4 ≤ rN f r c := fun q hq => by
      obtain ⟨hloq, hhiq⟩ := hin q hq
      have h2 := hhi' _ hhiq; have h3 := hb3' _ hhiq; have h4 := hN' _ hhiq
      have hrc := ray_lin_core f r (c0 + 6 * q) (by omega) hr h4 (by omega)
      have hb0e := rB0Hi_eq f r (c0 + 6 * q)
      have hs02 := ceil_bounds (rB0Hi f r (c0 + 6 * q) - rB2 f r (c0 + 6 * q)) 4 (by decide)
      have hs35 := ceil_bounds (rB3 f r (c0 + 6 * q) - rB5 f r (c0 + 6 * q)) 4 (by decide)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega⟩
    have hn_a : IsAff (fun q => rN f r (c0 + (3 * 2) * q)) L :=
      isAff_rN f r c0 2 L (fun q hq => by have := hN' _ (hin q hq).2; omega)
    have hb0_a := isAff_rB0Hi f r c0 6 L
    have hb2_a : IsAff (fun q => rB2 f r (c0 + (3 * 2) * q)) L :=
      isAff_rB2 f r c0 2 L (fun q hq => by have := hhi' _ (hin q hq).2; omega)
    have hb3_a := isAff_rB3 f r c0 6 L
    have hb5_a := isAff_rB5 f r c0 6 L
    have hs02_a : IsAff (fun q => kCeil (rB0Hi f r (c0 + (3 * 2) * q) - rB2 f r (c0 + (3 * 2) * q)) 4) L :=
      isAff_s02 f r c0 2 L (fun q hq => by have := hhi' _ (hin q hq).2; omega) (fun q hq => (hlin q hq).1)
    have hs23_a : IsAff (fun q => rB2 f r (c0 + 6 * q) - rB3 f r (c0 + 6 * q)) L :=
      IsAff.sub hb2_a hb3_a (fun q hq => (hlin q hq).2.1)
    have hs35_a : IsAff (fun q => kCeil (rB3 f r (c0 + 6 * q) - rB5 f r (c0 + 6 * q)) 4) L :=
      isAff_s35 f r c0 3 L (fun q hq => (hlin q hq).2.2.1)
    exact IsCub.add (IsCub.add (IsCub.add
      (IsCub.kPoly_div6
        (IsAff.sub hb0_a (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.2.2.1))
        hs02_a)
      (IsCub.kPoly_div6
        (IsAff.sub (IsAff.add hb2_a (IsAff.mul_const 7 hs02_a)) (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.2.2.2.1))
        (IsAff.sub hs23_a hs02_a (fun q hq => (hlin q hq).2.2.2.2.2.1))))
      (IsCub.kPoly_div6
        (IsAff.sub (IsAff.add hb3_a (IsAff.mul_const 8 hs23_a)) (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.2.2.2.2.2.1))
        (IsAff.sub hs35_a hs23_a (fun q hq => (hlin q hq).2.2.2.2.2.2.2.1))))
      (IsCub.sub
        (IsCub.kPoly_div6
          (IsAff.sub (IsAff.add hb5_a (IsAff.mul_const 12 hs35_a)) (IsAff.const 10000 L) (fun q hq => le_trans (by decide : 10000 ≤ 11835) (hlin q hq).2.2.2.2.2.2.2.2.1))
          (IsAff.sub hn_a hs35_a (fun q hq => (hlin q hq).2.2.2.2.2.2.2.2.2)))
        (IsCub.kPoly_div6
          (IsAff.sub (IsAff.add hb5_a (IsAff.mul_const 12 hs35_a)) (IsAff.const 11835 L) (fun q hq => (hlin q hq).2.2.2.2.2.2.2.2.1))
          (IsAff.sub hn_a hs35_a (fun q hq => (hlin q hq).2.2.2.2.2.2.2.2.2)))
        (fun q hq => kPoly_div6_mono (Nat.sub_le_sub_left (by decide) _) le_rfl))
  have h3b : sumStride (gR3b f r) lo 8 len = ∑ i ∈ Finset.range len, gR3b f r (lo + i) := by
    apply sumStride_eq _ _ _ _ (by decide)
    intro rem _ hrem
    set L := (len - 1 - rem) / 8 + 1; set c0 := lo + rem
    have hin : ∀ q, q < L → lo ≤ c0 + 8 * q ∧ c0 + 8 * q < lo + len := fun q hq => by
      have := stride_in_range hrem hq; omega
    have hlin : ∀ q, q < L →
        let c := c0 + 8 * q
        rB5 f r c ≤ rB3 f r c ∧ rB3 f r c ≤ 11835 ∧
        11835 ≤ rB3 f r c + 8 * kCeil (11835 - rB3 f r c) 8 ∧
        kCeil (11835 - rB3 f r c) 8 ≤ kCeil (rB3 f r c - rB5 f r c) 4 := fun q hq => by
      obtain ⟨hloq, hhiq⟩ := hin q hq
      have h2 := hhi' _ hhiq; have h3 := hb3' _ hhiq; have h4 := hN' _ hhiq
      have hrc := ray_lin_core f r (c0 + 8 * q) (by omega) hr h4 (by omega)
      have hs35 := ceil_bounds (rB3 f r (c0 + 8 * q) - rB5 f r (c0 + 8 * q)) 4 (by decide)
      have hst3 := ceil_bounds (11835 - rB3 f r (c0 + 8 * q)) 8 (by decide)
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hb3_a := isAff_rB3 f r c0 8 L
    have hs35_a : IsAff (fun q => kCeil (rB3 f r (c0 + (2 * 4) * q) - rB5 f r (c0 + (2 * 4) * q)) 4) L :=
      isAff_s35 f r c0 4 L (fun q hq => (hlin q hq).1)
    have hst3_a : IsAff (fun q => kCeil (11835 - rB3 f r (c0 + 8 * q)) 8) L :=
      isAff_st3 f r c0 L (fun q hq => (hlin q hq).2.1)
    exact IsCub.kPoly_div6
      (IsAff.sub (IsAff.add hb3_a (IsAff.mul_const 8 hst3_a)) (IsAff.const 11835 L) (fun q hq => (hlin q hq).2.2.1))
      (IsAff.sub hs35_a hst3_a (fun q hq => (hlin q hq).2.2.2))
  rw [h6, h3b, ← finset_sum_sub_nat]
  · exact Finset.sum_congr rfl (fun i hi => by
      have hi' := Finset.mem_range.mp hi
      exact (kStripAt_eq_R4 f r (lo + i) hf hr (by omega) (by omega)
        (hhi' _ (by omega)) (hb3' _ (by omega)) (hN' _ (by omega))).1.symm)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact (kStripAt_eq_R4 f r (lo + i) hf hr (by omega) (by omega)
      (hhi' _ (by omega)) (hb3' _ (by omega)) (hN' _ (by omega))).2

private theorem sumR5_eq (f r lo len : ℕ) (hf : f ≤ 500) (hr : r ≤ 2)
    (hc4 : (f - 311) / 2 ≤ lo) (hlo : 590 - f ≤ lo)
    (hb3 : lo + len ≤ (3872 - 3 * r - 7 * f) / 5) (hN : lo + len ≤ (1681 - 3 * f) / 2 - 6) :
    sumR5 f r lo len = ∑ i ∈ Finset.range len, kStripAt f r (lo + i) := by
  have hc4' : f ≤ 2 * lo + 312 := by omega
  have hlo' : 590 ≤ lo + f := by omega
  have hb3' : ∀ c, c < lo + len → 5 * c + 7 * f + 3 * r + 5 ≤ 3872 := fun c hc => by omega
  have hN' : ∀ c, c < lo + len → 2 * c + 3 * f ≤ 1667 := fun c hc => by omega
  unfold sumR5
  simp only [nsub']
  have h6 : sumStride (gR5_6 f r) lo 6 len = ∑ i ∈ Finset.range len, gR5_6 f r (lo + i) := by
    apply sumStride_eq _ _ _ _ (by decide)
    intro rem _ hrem
    set L := (len - 1 - rem) / 6 + 1; set c0 := lo + rem
    have hin : ∀ q, q < L → lo ≤ c0 + 6 * q ∧ c0 + 6 * q < lo + len := fun q hq => by
      have := stride_in_range hrem hq; omega
    have hlin : ∀ q, q < L →
        let c := c0 + 6 * q
        rB5 f r c ≤ rB3 f r c ∧ 10000 ≤ rB3 f r c ∧
        11835 ≤ rB5 f r c + 12 * kCeil (rB3 f r c - rB5 f r c) 4 ∧
        kCeil (rB3 f r c - rB5 f r c) 4 ≤ rN f r c := fun q hq => by
      obtain ⟨hloq, hhiq⟩ := hin q hq
      have h3 := hb3' _ hhiq; have h4 := hN' _ hhiq
      have hrc := ray_lin_core f r (c0 + 6 * q) hf hr (by omega) (by omega)
      have hs35 := ceil_bounds (rB3 f r (c0 + 6 * q) - rB5 f r (c0 + 6 * q)) 4 (by decide)
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hn_a : IsAff (fun q => rN f r (c0 + (3 * 2) * q)) L :=
      isAff_rN f r c0 2 L (fun q hq => by have := hN' _ (hin q hq).2; omega)
    have hb3_a := isAff_rB3 f r c0 6 L
    have hb5_a := isAff_rB5 f r c0 6 L
    have hs35_a : IsAff (fun q => kCeil (rB3 f r (c0 + 6 * q) - rB5 f r (c0 + 6 * q)) 4) L :=
      isAff_s35 f r c0 3 L (fun q hq => (hlin q hq).1)
    exact IsCub.add
      (IsCub.kPoly_div6
        (IsAff.sub hb3_a (IsAff.const 10000 L) (fun q hq => (hlin q hq).2.1))
        hs35_a)
      (IsCub.sub
        (IsCub.kPoly_div6
          (IsAff.sub (IsAff.add hb5_a (IsAff.mul_const 12 hs35_a)) (IsAff.const 10000 L) (fun q hq => le_trans (by decide : 10000 ≤ 11835) (hlin q hq).2.2.1))
          (IsAff.sub hn_a hs35_a (fun q hq => (hlin q hq).2.2.2)))
        (IsCub.kPoly_div6
          (IsAff.sub (IsAff.add hb5_a (IsAff.mul_const 12 hs35_a)) (IsAff.const 11835 L) (fun q hq => (hlin q hq).2.2.1))
          (IsAff.sub hn_a hs35_a (fun q hq => (hlin q hq).2.2.2)))
        (fun q hq => kPoly_div6_mono (Nat.sub_le_sub_left (by decide) _) le_rfl))
  have h3b : sumStride (gR3b f r) lo 8 len = ∑ i ∈ Finset.range len, gR3b f r (lo + i) := by
    apply sumStride_eq _ _ _ _ (by decide)
    intro rem _ hrem
    set L := (len - 1 - rem) / 8 + 1; set c0 := lo + rem
    have hin : ∀ q, q < L → lo ≤ c0 + 8 * q ∧ c0 + 8 * q < lo + len := fun q hq => by
      have := stride_in_range hrem hq; omega
    have hlin : ∀ q, q < L →
        let c := c0 + 8 * q
        rB5 f r c ≤ rB3 f r c ∧ rB3 f r c ≤ 11835 ∧
        11835 ≤ rB3 f r c + 8 * kCeil (11835 - rB3 f r c) 8 ∧
        kCeil (11835 - rB3 f r c) 8 ≤ kCeil (rB3 f r c - rB5 f r c) 4 := fun q hq => by
      obtain ⟨hloq, hhiq⟩ := hin q hq
      have h3 := hb3' _ hhiq; have h4 := hN' _ hhiq
      have hrc := ray_lin_core f r (c0 + 8 * q) hf hr (by omega) (by omega)
      have hs35 := ceil_bounds (rB3 f r (c0 + 8 * q) - rB5 f r (c0 + 8 * q)) 4 (by decide)
      have hst3 := ceil_bounds (11835 - rB3 f r (c0 + 8 * q)) 8 (by decide)
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hb3_a := isAff_rB3 f r c0 8 L
    have hs35_a : IsAff (fun q => kCeil (rB3 f r (c0 + (2 * 4) * q) - rB5 f r (c0 + (2 * 4) * q)) 4) L :=
      isAff_s35 f r c0 4 L (fun q hq => (hlin q hq).1)
    have hst3_a : IsAff (fun q => kCeil (11835 - rB3 f r (c0 + 8 * q)) 8) L :=
      isAff_st3 f r c0 L (fun q hq => (hlin q hq).2.1)
    exact IsCub.kPoly_div6
      (IsAff.sub (IsAff.add hb3_a (IsAff.mul_const 8 hst3_a)) (IsAff.const 11835 L) (fun q hq => (hlin q hq).2.2.1))
      (IsAff.sub hs35_a hst3_a (fun q hq => (hlin q hq).2.2.2))
  rw [h6, h3b, ← finset_sum_sub_nat]
  · exact Finset.sum_congr rfl (fun i hi => by
      have hi' := Finset.mem_range.mp hi
      exact (kStripAt_eq_R5 f r (lo + i) hf hr (by omega) (by omega)
        (hb3' _ (by omega)) (hN' _ (by omega))).1.symm)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact (kStripAt_eq_R5 f r (lo + i) hf hr (by omega) (by omega)
      (hb3' _ (by omega)) (hN' _ (by omega))).2

private theorem sumR6_eq (f r lo len : ℕ) (hf : f ≤ 500) (hr : r ≤ 2)
    (hc4 : (f - 311) / 2 ≤ lo) (hlo : 590 - f ≤ lo)
    (hb3 : (3872 - 3 * r - 7 * f) / 5 + 1 ≤ lo) (hN : lo + len ≤ (1681 - 3 * f) / 2 - 6) :
    sumR6 f r lo len = ∑ i ∈ Finset.range len, kStripAt f r (lo + i) := by
  have hc4' : f ≤ 2 * lo + 312 := by omega
  have hlo' : 590 ≤ lo + f := by omega
  have hb3' : 3873 ≤ 5 * lo + 7 * f + 3 * r := by omega
  have hN' : ∀ c, c < lo + len → 2 * c + 3 * f ≤ 1667 := fun c hc => by omega
  unfold sumR6
  have h6 : sumStride (gR6_6 f r) lo 6 len = ∑ i ∈ Finset.range len, gR6_6 f r (lo + i) := by
    apply sumStride_eq _ _ _ _ (by decide)
    intro rem _ hrem
    set L := (len - 1 - rem) / 6 + 1; set c0 := lo + rem
    have hin : ∀ q, q < L → lo ≤ c0 + 6 * q ∧ c0 + 6 * q < lo + len := fun q hq => by
      have := stride_in_range hrem hq; omega
    have hlin : ∀ q, q < L →
        let c := c0 + 6 * q
        rB5 f r c ≤ rB3 f r c ∧ 11835 ≤ rB3 f r c ∧
        11835 ≤ rB5 f r c + 12 * kCeil (rB3 f r c - rB5 f r c) 4 ∧
        kCeil (rB3 f r c - rB5 f r c) 4 ≤ rN f r c := fun q hq => by
      obtain ⟨hloq, hhiq⟩ := hin q hq
      have h4 := hN' _ hhiq
      have hrc := ray_lin_core f r (c0 + 6 * q) hf hr (by omega) (by omega)
      have hs35 := ceil_bounds (rB3 f r (c0 + 6 * q) - rB5 f r (c0 + 6 * q)) 4 (by decide)
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hn_a : IsAff (fun q => rN f r (c0 + (3 * 2) * q)) L :=
      isAff_rN f r c0 2 L (fun q hq => by have := hN' _ (hin q hq).2; omega)
    have hb3_a := isAff_rB3 f r c0 6 L
    have hb5_a := isAff_rB5 f r c0 6 L
    have hs35_a : IsAff (fun q => kCeil (rB3 f r (c0 + 6 * q) - rB5 f r (c0 + 6 * q)) 4) L :=
      isAff_s35 f r c0 3 L (fun q hq => (hlin q hq).1)
    exact IsCub.add
      (IsCub.sub
        (IsCub.kPoly_div6
          (IsAff.sub hb3_a (IsAff.const 10000 L) (fun q hq => le_trans (by decide : 10000 ≤ 11835) (hlin q hq).2.1))
          hs35_a)
        (IsCub.kPoly_div6
          (IsAff.sub hb3_a (IsAff.const 11835 L) (fun q hq => (hlin q hq).2.1))
          hs35_a)
        (fun q hq => kPoly_div6_mono (Nat.sub_le_sub_left (by decide) _) le_rfl))
      (IsCub.sub
        (IsCub.kPoly_div6
          (IsAff.sub (IsAff.add hb5_a (IsAff.mul_const 12 hs35_a)) (IsAff.const 10000 L) (fun q hq => le_trans (by decide : 10000 ≤ 11835) (hlin q hq).2.2.1))
          (IsAff.sub hn_a hs35_a (fun q hq => (hlin q hq).2.2.2)))
        (IsCub.kPoly_div6
          (IsAff.sub (IsAff.add hb5_a (IsAff.mul_const 12 hs35_a)) (IsAff.const 11835 L) (fun q hq => (hlin q hq).2.2.1))
          (IsAff.sub hn_a hs35_a (fun q hq => (hlin q hq).2.2.2)))
        (fun q hq => kPoly_div6_mono (Nat.sub_le_sub_left (by decide) _) le_rfl))
  rw [h6]
  exact Finset.sum_congr rfl (fun i hi => by
    have hi' := Finset.mem_range.mp hi
    exact (kStripAt_eq_R6 f r (lo + i) hf hr (by omega) (by omega)
      (by omega) (hN' _ (by omega))).symm)

private theorem sum_range_split {g : ℕ → ℕ} {a b : ℕ} (h : a ≤ b) :
    (∑ i ∈ Finset.range a, g i) + (∑ i ∈ Finset.range (b - a), g (a + i)) =
      ∑ i ∈ Finset.range b, g i := by
  rw [← Finset.sum_range_add, Nat.add_sub_of_le h]

private theorem kMin_eq' (a b : ℕ) : kMin a b = min a b := by
  simp only [kMin, cond_ble', Nat.min_def]

private theorem kMax_eq' (a b : ℕ) : kMax a b = max a b := by
  simp only [kMax, cond_ble', Nat.max_def]

private theorem kStripFast_eq (f r : ℕ) (hf : f ≤ 500) (hr : r ≤ 2) :
    kStripFast f r = ∑ c ∈ Finset.range ((1681 - 3 * f) / 2), kStripAt f r c := by
  unfold kStripFast
  dsimp only
  simp only [nadd', nsub', nmul', ndiv', kMin_eq', kMax_eq', cond_ble']
  set N := (1681 - 3 * f) / 2
  set cNo4 := (f - 311) / 2
  set cB0 := (359 - r - 4 * f) / 2
  set cB3 := (3872 - 3 * r - 7 * f) / 5
  set a1 := min N (max 4 cNo4)
  set b1 := max a1 (min N (min cB0 (318 - f)))
  set a2 := max b1 (min N (max 4 (max cNo4 cB0)))
  set b2 := max a2 (min N (318 - f))
  set a3 := max b2 (min N (max 4 (max cNo4 (330 - f))))
  set b3 := max a3 (min N (493 - f))
  set a4 := max b3 (min N (max cNo4 (524 - f)))
  set b4 := max a4 (if f ≤ 445 then min N (min (583 - f) cB3) else a4)
  set a5 := max b4 (min N (max cNo4 (590 - f)))
  set b5 := max a5 (min (N - 6) cB3)
  set a6 := max b5 (min N (max cNo4 (max (590 - f) (cB3 + 1))))
  set b6 := max a6 (N - 6)
  have ha1_le_N : a1 ≤ N := Nat.min_le_left _ _
  have hb1_le_N : b1 ≤ N := max_le ha1_le_N (Nat.min_le_left _ _)
  have ha2_le_N : a2 ≤ N := max_le hb1_le_N (Nat.min_le_left _ _)
  have hb2_le_N : b2 ≤ N := max_le ha2_le_N (Nat.min_le_left _ _)
  have ha3_le_N : a3 ≤ N := max_le hb2_le_N (Nat.min_le_left _ _)
  have hb3_le_N : b3 ≤ N := max_le ha3_le_N (Nat.min_le_left _ _)
  have ha4_le_N : a4 ≤ N := max_le hb3_le_N (Nat.min_le_left _ _)
  have hb4_le_N : b4 ≤ N := max_le ha4_le_N (by split_ifs; exact Nat.min_le_left _ _; exact ha4_le_N)
  have ha5_le_N : a5 ≤ N := max_le hb4_le_N (Nat.min_le_left _ _)
  have hb5_le_N : b5 ≤ N := max_le ha5_le_N (le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _))
  have ha6_le_N : a6 ≤ N := max_le hb5_le_N (Nat.min_le_left _ _)
  have hb6_le_N : b6 ≤ N := max_le ha6_le_N (Nat.sub_le _ _)
  have hord : a1 ≤ b1 ∧ b1 ≤ a2 ∧ a2 ≤ b2 ∧ b2 ≤ a3 ∧ a3 ≤ b3 ∧ b3 ≤ a4 ∧
      a4 ≤ b4 ∧ b4 ≤ a5 ∧ a5 ≤ b5 ∧ b5 ≤ a6 ∧ a6 ≤ b6 ∧ b6 ≤ N :=
    ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
     le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
     le_max_left _ _, hb6_le_N⟩
  have hr1 : sumR1 f r a1 (b1 - a1) = ∑ i ∈ Finset.range (b1 - a1), kStripAt f r (a1 + i) := by
    by_cases he : b1 = a1
    · rw [he, Nat.sub_self]; rfl
    · have hlt : a1 < b1 := lt_of_le_of_ne hord.1 (Ne.symm he)
      have hb1_eq : b1 = min N (min cB0 (318 - f)) := max_eq_right_of_lt (by
        by_contra h; exact absurd (max_eq_left (not_lt.mp h)) he)
      have ha1_lt_N : a1 < N := lt_of_lt_of_le hlt hb1_le_N
      have ha1_eq : a1 = max 4 cNo4 := min_eq_right (by
        by_contra h; exact absurd (min_eq_left (le_of_not_ge h)) (ne_of_lt ha1_lt_N))
      have h1 : 4 ≤ a1 := by rw [ha1_eq]; exact le_max_left _ _
      have h2 : cNo4 ≤ a1 := by rw [ha1_eq]; exact le_max_right _ _
      have h3 : a1 + (b1 - a1) = b1 := Nat.add_sub_of_le hord.1
      apply sumR1_eq f r a1 (b1 - a1) hf hr h1 h2
      · rw [h3, hb1_eq]; exact le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
      · rw [h3, hb1_eq]; exact le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
      · rw [h3]; exact hb1_le_N
  have hr2 : sumR2 f r a2 (b2 - a2) = ∑ i ∈ Finset.range (b2 - a2), kStripAt f r (a2 + i) := by
    by_cases he : b2 = a2
    · rw [he, Nat.sub_self]; rfl
    · have hlt : a2 < b2 := lt_of_le_of_ne hord.2.2.1 (Ne.symm he)
      have hb2_eq : b2 = min N (318 - f) := max_eq_right_of_lt (by
        by_contra h; exact absurd (max_eq_left (not_lt.mp h)) he)
      have ha2_lt_N : a2 < N := lt_of_lt_of_le hlt hb2_le_N
      have hge : min N (max 4 (max cNo4 cB0)) ≤ a2 := le_max_right _ _
      have hmin_eq : min N (max 4 (max cNo4 cB0)) = max 4 (max cNo4 cB0) := min_eq_right (by
        by_contra h; have := min_eq_left (le_of_not_ge h); omega)
      rw [hmin_eq] at hge
      have h3 : a2 + (b2 - a2) = b2 := Nat.add_sub_of_le hord.2.2.1
      apply sumR2_eq f r a2 (b2 - a2) hf hr
        (le_trans (le_max_left _ _) hge)
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hge)
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hge)
        (by rw [h3, hb2_eq]; exact Nat.min_le_right _ _)
        (by rw [h3]; exact hb2_le_N)
  have hr3 : sumR3 f r a3 (b3 - a3) = ∑ i ∈ Finset.range (b3 - a3), kStripAt f r (a3 + i) := by
    by_cases he : b3 = a3
    · rw [he, Nat.sub_self]; rfl
    · have hlt : a3 < b3 := lt_of_le_of_ne hord.2.2.2.2.1 (Ne.symm he)
      have hb3_eq : b3 = min N (493 - f) := max_eq_right_of_lt (by
        by_contra h; exact absurd (max_eq_left (not_lt.mp h)) he)
      have ha3_lt_N : a3 < N := lt_of_lt_of_le hlt hb3_le_N
      have hge : min N (max 4 (max cNo4 (330 - f))) ≤ a3 := le_max_right _ _
      have hmin_eq : min N (max 4 (max cNo4 (330 - f))) = max 4 (max cNo4 (330 - f)) := min_eq_right (by
        by_contra h; have := min_eq_left (le_of_not_ge h); omega)
      rw [hmin_eq] at hge
      have h3 : a3 + (b3 - a3) = b3 := Nat.add_sub_of_le hord.2.2.2.2.1
      apply sumR3_eq f r a3 (b3 - a3) hf hr
        (le_trans (le_max_left _ _) hge)
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hge)
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hge)
        (by rw [h3, hb3_eq]; exact Nat.min_le_right _ _)
        (by rw [h3]; exact hb3_le_N)
  have hr4 : sumR4 f r a4 (b4 - a4) = ∑ i ∈ Finset.range (b4 - a4), kStripAt f r (a4 + i) := by
    by_cases he : b4 = a4
    · rw [he, Nat.sub_self]; rfl
    · have hf445 : f ≤ 445 := by
        by_contra h
        have : b4 = a4 := by change max a4 (if f ≤ 445 then _ else a4) = a4; rw [if_neg h, max_self]
        exact he this
      have hlt : a4 < b4 := lt_of_le_of_ne hord.2.2.2.2.2.2.1 (Ne.symm he)
      have hb4_def : b4 = max a4 (min N (min (583 - f) cB3)) := by
        change max a4 (if f ≤ 445 then _ else a4) = _; rw [if_pos hf445]
      have hb4_eq : b4 = min N (min (583 - f) cB3) := by
        rw [hb4_def] at he ⊢
        exact max_eq_right_of_lt (by by_contra h; exact absurd (max_eq_left (not_lt.mp h)) he)
      have ha4_lt_N : a4 < N := lt_of_lt_of_le hlt hb4_le_N
      have hge : min N (max cNo4 (524 - f)) ≤ a4 := le_max_right _ _
      have hmin_eq : min N (max cNo4 (524 - f)) = max cNo4 (524 - f) := min_eq_right (by
        by_contra h; have := min_eq_left (le_of_not_ge h); omega)
      rw [hmin_eq] at hge
      have h3 : a4 + (b4 - a4) = b4 := Nat.add_sub_of_le hord.2.2.2.2.2.2.1
      apply sumR4_eq f r a4 (b4 - a4) hf445 hr
        (le_trans (le_max_left _ _) hge)
        (le_trans (le_max_right _ _) hge)
        (by rw [h3, hb4_eq]; exact le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
        (by rw [h3, hb4_eq]; exact le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))
        (by rw [h3]; exact hb4_le_N)
  have hr5 : sumR5 f r a5 (b5 - a5) = ∑ i ∈ Finset.range (b5 - a5), kStripAt f r (a5 + i) := by
    by_cases he : b5 = a5
    · rw [he, Nat.sub_self]; rfl
    · have hlt : a5 < b5 := lt_of_le_of_ne hord.2.2.2.2.2.2.2.2.1 (Ne.symm he)
      have hb5_eq : b5 = min (N - 6) cB3 := max_eq_right_of_lt (by
        by_contra h; exact absurd (max_eq_left (not_lt.mp h)) he)
      have ha5_lt_N : a5 < N := lt_of_lt_of_le hlt hb5_le_N
      have hge : min N (max cNo4 (590 - f)) ≤ a5 := le_max_right _ _
      have hmin_eq : min N (max cNo4 (590 - f)) = max cNo4 (590 - f) := min_eq_right (by
        by_contra h; have := min_eq_left (le_of_not_ge h); omega)
      rw [hmin_eq] at hge
      have h3 : a5 + (b5 - a5) = b5 := Nat.add_sub_of_le hord.2.2.2.2.2.2.2.2.1
      apply sumR5_eq f r a5 (b5 - a5) hf hr
        (le_trans (le_max_left _ _) hge)
        (le_trans (le_max_right _ _) hge)
        (by rw [h3, hb5_eq]; exact Nat.min_le_right _ _)
        (by rw [h3, hb5_eq]; exact Nat.min_le_left _ _)
  have hr6 : sumR6 f r a6 (b6 - a6) = ∑ i ∈ Finset.range (b6 - a6), kStripAt f r (a6 + i) := by
    by_cases he : b6 = a6
    · rw [he, Nat.sub_self]; rfl
    · have hlt : a6 < b6 := lt_of_le_of_ne hord.2.2.2.2.2.2.2.2.2.2.1 (Ne.symm he)
      have hb6_eq : b6 = N - 6 := max_eq_right_of_lt (by
        by_contra h; exact absurd (max_eq_left (not_lt.mp h)) he)
      have ha6_lt_N : a6 < N := lt_of_lt_of_le hlt hb6_le_N
      have hge : min N (max cNo4 (max (590 - f) (cB3 + 1))) ≤ a6 := le_max_right _ _
      have hmin_eq : min N (max cNo4 (max (590 - f) (cB3 + 1))) = max cNo4 (max (590 - f) (cB3 + 1)) :=
        min_eq_right (by by_contra h; have := min_eq_left (le_of_not_ge h); omega)
      rw [hmin_eq] at hge
      have h3 : a6 + (b6 - a6) = b6 := Nat.add_sub_of_le hord.2.2.2.2.2.2.2.2.2.2.1
      apply sumR6_eq f r a6 (b6 - a6) hf hr
        (le_trans (le_max_left _ _) hge)
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hge)
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hge)
        (by rw [h3, hb6_eq])
  simp only [sumRangeRec_eq, Nat.zero_add, hr1, hr2, hr3, hr4, hr5, hr6]
  rw [sum_range_split hord.1, sum_range_split hord.2.1, sum_range_split hord.2.2.1,
    sum_range_split hord.2.2.2.1, sum_range_split hord.2.2.2.2.1,
    sum_range_split hord.2.2.2.2.2.1, sum_range_split hord.2.2.2.2.2.2.1,
    sum_range_split hord.2.2.2.2.2.2.2.1, sum_range_split hord.2.2.2.2.2.2.2.2.1,
    sum_range_split hord.2.2.2.2.2.2.2.2.2.1, sum_range_split hord.2.2.2.2.2.2.2.2.2.2.1,
    sum_range_split hord.2.2.2.2.2.2.2.2.2.2.2]

theorem kRowFast_eq (f : ℕ) (hf : f ≤ 500) :
    kRowFast f = kColumns f 0 ((1681 - 3 * f) / 2) := by
  unfold kRowFast kColumns
  rw [nadd', nadd', kColumnsU_eq_sum_strips,
    kStripFast_eq f 0 hf (by decide),
    kStripFast_eq f 1 hf (by decide),
    kStripFast_eq f 2 hf (by decide)]


theorem row_of_kernel_total (f v : ℕ) (hf : f ≤ 500)
    (h : kRowFast f = v) : ExpandedPlateauSum6970.chunk f 1 = (v:ℤ) :=
  row_of_fast_total f v hf ((kColumns_eq f 0 _).symm.trans ((kRowFast_eq f hf).symm.trans h))

end ExpandedPlateauNatural6970

end Merged_Z6970PlateauFastPath

end ZMerged_Z6970PlateauFastPath
