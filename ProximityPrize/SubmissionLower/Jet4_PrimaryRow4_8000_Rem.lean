import ProximityPrize.SubmissionLower.Rescue739Rem8Cells
import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_8000_Rank

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# `O(1)` `HEAD` + `TAIL` Remainder Rank Bound (`Jet4_PrimaryRow4_8000_Rem`)

Proves the exact non-plateau remainder rank bounds for the `m_p = 8000` tapered `Row 4` bank:
- `HEAD` (`q ∈ [0, 4667)`): `≤ 33,649,407,910,832,312` (`24 * head = 807,585,789,859,975,488`)
  via closed-form `acHead8000 q` (`activeRun` + `targetRun`).
- `TAIL` (`q ∈ [9200, 10667]`): `≤ 424,144,217,928,562` (`24 * tail = 10,179,461,230,285,488`)
  via closed-form 3-interval partition `[0, a1) ∪ [a1, a2) ∪ [a2, a_end)` using `activeRun`,
  `O(1)` `sumDenLin` for `kl1`, and `targetRun`.
-/

namespace Koala6978.Jet4.Row4Bank8000.Rem

open Finset
open K1_13_2 (denominator cumulative cappedCount Flag oldCount targetCount kernelLower residualFlag)
open K1_13_2_3 (Powers)
open Wide50EulerPrimary (cappedCountI oldCountI targetCountI kernelLowerI
  cumulative_eq cappedCount_eq oldCount_eq targetCount_eq)
open Koala6978.Jet4.Row4Bank8000
open scoped BigOperators

/-! ## Part 4A: `activeRun` & `targetRun` Machinery (`HEAD` + `TAIL` Edges) -/

def rowFlag8000 (q a : ℕ) : Flag :=
  ⟨min q (cap8000 q), 4667 - (a : ℤ), 4667, 1390, 12667 - (q : ℤ) - (a : ℤ)⟩

def activeRowFlag8000 (q a : ℕ) : Flag :=
  { rowFlag8000 q a with upper := min 4667 (12666 - (a : ℤ)) }

theorem initialFlag8000_eq (i : BlockIndex8000) :
    initialFlag8000 (cap8000 i.1.val) i = rowFlag8000 i.1.val i.2.val := by
  unfold initialFlag8000 rawFlag8000 offset8000 residualDegree8000 rowFlag8000
  dsimp only
  congr 1 <;> (try push_cast) <;> omega

theorem activeFlag8000_eq (i : BlockIndex8000) :
    activeFlag8000 (cap8000 i.1.val) i = activeRowFlag8000 i.1.val i.2.val := by
  unfold activeFlag8000 rawFlag8000 offset8000 residualDegree8000 activeRowFlag8000 rowFlag8000
  dsimp only
  congr 1 <;> (try push_cast) <;> omega

def activeFee8000 (q a : ℕ) : ℤ := oldCountI (activeRowFlag8000 q a)
def targetFee8000 (q a : ℕ) : ℤ := targetCountI (rowFlag8000 q a)

private theorem active_nonneg8000 (q a : ℕ) : 0 ≤ activeFee8000 q a := by
  rw [activeFee8000, ← oldCount_eq, ← K1_13_2_2_3.proof K1_13_2_2_2.proof]
  positivity

private theorem target_nonneg8000 (q a : ℕ) : 0 ≤ targetFee8000 q a := by
  rw [targetFee8000, ← targetCount_eq, ← K1_13_2_2_4.proof K1_13_2_2_2.proof]
  positivity

theorem bound_eq_zero_of_ge (i : BlockIndex8000) (h : 12667 - i.1.val ≤ i.2.val) :
    bound8000 (cap8000 i.1.val) i (power8000 i) = 0 := by
  unfold bound8000
  have ho : (initialFlag8000 (cap8000 i.1.val) i).order ≤ 0 := by
    rw [initialFlag8000_eq]; unfold rowFlag8000; dsimp only; omega
  simp only [ho, ite_true]

theorem bound_le_active (i : BlockIndex8000) :
    (bound8000 (cap8000 i.1.val) i (power8000 i) : ℤ) ≤ activeFee8000 i.1.val i.2.val := by
  unfold bound8000
  dsimp only
  split
  · exact active_nonneg8000 i.1.val i.2.val
  · have h := active_nonneg8000 i.1.val i.2.val
    rw [activeFlag8000_eq, oldCount_eq]
    unfold activeFee8000 at h ⊢
    omega

theorem bound_le_target (i : BlockIndex8000) :
    (bound8000 (cap8000 i.1.val) i (power8000 i) : ℤ) ≤ targetFee8000 i.1.val i.2.val := by
  have ht := target_nonneg8000 i.1.val i.2.val
  unfold bound8000
  dsimp only
  split
  · exact ht
  · rw [initialFlag8000_eq]
    have hK : kernelLower (rowFlag8000 i.1.val i.2.val) =
        oldCount (rowFlag8000 i.1.val i.2.val) - targetFee8000 i.1.val i.2.val := by
      unfold kernelLower targetFee8000
      have hcond : (decide ((rowFlag8000 i.1.val i.2.val).degree < 0) ||
          decide ((rowFlag8000 i.1.val i.2.val).upper < 0) ||
          decide ((rowFlag8000 i.1.val i.2.val).cap < 0)) = false := by
        unfold rowFlag8000; dsimp only
        have h1 : ¬ ((min i.1.val (cap8000 i.1.val) : ℕ) : ℤ) < 0 := by omega
        simp [h1]
      rw [hcond, if_neg Bool.false_ne_true, targetCount_eq]
    rw [hK]
    omega

def cumLead8000 (d u : ℤ) : ℤ :=
  if d < 0 then 0 else TaperMoments.cumPrefix d.toNat u.toNat

theorem prefix_step8000 (d u : ℤ) :
    cumLead8000 d (u + 1) - cumLead8000 d u = 24 * cumulative d u := by
  by_cases hd : d < 0
  · simp [cumLead8000, cumulative, hd]
  by_cases hu : u < 0
  · have hx : (u + 1).toNat = 0 := by omega
    have hy : u.toNat = 0 := by omega
    simp [cumLead8000, hd, hx, hy, cumulative, hu]
  · have hx : (u + 1).toNat = u.toNat + 1 := by omega
    have hdc : (d.toNat : ℤ) = d := by omega
    have huc : (u.toNat : ℤ) = u := by omega
    simp only [cumLead8000, hd, ite_false, hx, TaperMoments.cumPrefix_succ, hdc, huc, add_sub_cancel_left]

theorem prefix_range8000 (d u : ℤ) (n : ℕ) :
    24 * (∑ a ∈ range n, cumulative d (u - (a : ℤ))) =
      cumLead8000 d (u + 1) - cumLead8000 d (u + 1 - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, ← prefix_step8000]
    push_cast; ring_nf

def cappedPrefix8000 (d u : ℤ) : ℤ := cumLead8000 d u - cumLead8000 (d - 1391) (u - 4173)

theorem capped_prefix_range8000 (d u : ℤ) (n : ℕ) :
    24 * (∑ a ∈ range n, cappedCountI d (u - (a : ℤ)) 1390) =
      cappedPrefix8000 d (u + 1) - cappedPrefix8000 d (u + 1 - n) := by
  simp only [← cappedCount_eq, cappedCount, show ¬ (1390 : ℤ) < 0 by decide, ite_false]
  rw [sum_sub_distrib, mul_sub, prefix_range8000]
  have h (a : ℕ) : u - (a : ℤ) - 3 * (1390 + 1) = u - 4173 - a := by ring
  simp_rw [h]
  rw [show d - 1390 - 1 = d - 1391 by ring, prefix_range8000]
  unfold cappedPrefix8000; ring_nf

def cappedWindow8000 (d u : ℤ) (n : ℕ) : ℤ :=
  cappedPrefix8000 d (u + 1) - cappedPrefix8000 d (u + 1 - n)

def targetWindow8000 (d u : ℤ) (n : ℕ) : ℤ :=
  cumLead8000 d (u + 1) - cumLead8000 d (u + 1 - n)

def activeRun8000 (q lo n : ℕ) : ℤ :=
  let d : ℤ := (min q (cap8000 q) : ℕ)
  let u := if lo < 8000 then 24 * n * cappedCountI d 4667 1390
    else cappedWindow8000 d (12666 - (lo : ℤ)) n
  u - cappedWindow8000 d (4666 - (lo : ℤ)) n

def targetRun8000 (q lo n : ℕ) : ℤ :=
  let d : ℤ := (min q (cap8000 q) : ℕ)
  let bal := 7999 - (q : ℤ) + d
  if bal < 0 then 0 else
    let rem := min d (bal / 4) + 1
    let u := 12666 - (q : ℤ) - (lo : ℤ)
    let v := 4666 - (lo : ℤ)
    targetWindow8000 d u n - targetWindow8000 (d - rem) (u - 3 * rem) n -
      targetWindow8000 d v n + targetWindow8000 (d - rem) v n

theorem activeRun8000_eq (q lo n : ℕ) (h : lo + n ≤ 8000 ∨ 8000 ≤ lo) :
    24 * (∑ a ∈ range n, activeFee8000 q (lo + a)) = activeRun8000 q lo n := by
  let d : ℤ := (min q (cap8000 q) : ℕ)
  have hrow (a : ℕ) :
      activeFee8000 q (lo + a) = cappedCountI d (min 4667 (12666 - (lo : ℤ) - (a : ℤ))) 1390 -
        cappedCountI d (4666 - (lo : ℤ) - (a : ℤ)) 1390 := by
    unfold activeFee8000 oldCountI activeRowFlag8000 rowFlag8000
    dsimp only
    have hd : min (q : ℤ) (cap8000 q : ℤ) = d := by dsimp [d]; omega
    have hU : (12666 : ℤ) - ((lo + a : ℕ) : ℤ) = 12666 - (lo : ℤ) - (a : ℤ) := by push_cast; ring
    have hL : (4667 : ℤ) - ((lo + a : ℕ) : ℤ) - 1 = 4666 - (lo : ℤ) - (a : ℤ) := by push_cast; ring
    rw [hd, hU, hL, min_eq_right (by omega : (4666 : ℤ) - lo - a ≤ min (4667 : ℤ) (12666 - lo - a))]
  simp_rw [hrow]
  unfold activeRun8000 cappedWindow8000
  dsimp only
  rw [sum_sub_distrib, mul_sub, capped_prefix_range8000]
  by_cases hx : lo < 8000
  · simp only [hx, ite_true]
    have hle : lo + n ≤ 8000 := by omega
    have hconst (a : ℕ) (ha : a ∈ range n) :
        min (4667 : ℤ) (12666 - (lo : ℤ) - (a : ℤ)) = 4667 := by
      have := mem_range.mp ha; omega
    have hsum : ∑ a ∈ range n, cappedCountI d (min 4667 (12666 - (lo : ℤ) - (a : ℤ))) 1390 =
        n * cappedCountI d 4667 1390 := by
      rw [sum_congr rfl fun a ha => by rw [hconst a ha], sum_const, card_range, nsmul_eq_mul]
    rw [hsum]; ring
  · simp only [hx, ite_false]
    have hvar (a : ℕ) : min (4667 : ℤ) (12666 - (lo : ℤ) - (a : ℤ)) = 12666 - (lo : ℤ) - (a : ℤ) := by omega
    simp_rw [hvar, capped_prefix_range8000]; rfl

theorem targetRun8000_eq (q lo n : ℕ) (hord : lo + n ≤ 12667 - q) (hq : q ≤ 10667) :
    24 * (∑ a ∈ range n, targetFee8000 q (lo + a)) = targetRun8000 q lo n := by
  let d : ℤ := (min q (cap8000 q) : ℕ)
  have hd_nn : 0 ≤ d := Int.natCast_nonneg _
  let bal := 7999 - (q : ℤ) + d
  have hrow (a : ℕ) (ha : a ∈ range n) :
      targetFee8000 q (lo + a) =
        if bal < 0 then 0 else
          let rem := min d (bal / 4) + 1
          cumulative d (12666 - (q : ℤ) - (lo : ℤ) - (a : ℤ)) -
            cumulative (d - rem) (12666 - (q : ℤ) - (lo : ℤ) - 3 * rem - (a : ℤ)) -
            cumulative d (4666 - (lo : ℤ) - (a : ℤ)) +
            cumulative (d - rem) (4666 - (lo : ℤ) - (a : ℤ)) := by
    have ha' := mem_range.mp ha
    unfold targetFee8000 targetCountI rowFlag8000
    dsimp only
    have hd : min (q : ℤ) (cap8000 q : ℤ) = d := by dsimp [d]; omega
    rw [hd]
    have hbal : (12667 - (q : ℤ) - ((lo + a : ℕ) : ℤ) - 1) - (4667 - ((lo + a : ℕ) : ℤ)) + d = bal := by
      dsimp [bal]; push_cast; ring
    rw [hbal]
    by_cases hb : bal < 0
    · simp [hb]
    · simp only [hb, ite_false, ← cumulative_eq]
      congr 1; congr 1; congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
  rw [sum_congr rfl hrow]
  unfold targetRun8000 targetWindow8000
  dsimp only
  change 24 * (∑ a ∈ range n, if bal < 0 then 0 else _) = if bal < 0 then 0 else _
  by_cases hb : bal < 0
  · simp [hb]
  · simp only [hb, ite_false]
    simp_rw [sum_add_distrib, sum_sub_distrib, mul_add, mul_sub, prefix_range8000]
    ring

/-! ### Fast Pure-`Nat` (`SP`) Evaluators for `activeRun8000` & `targetRun8000` -/

def cumLeadNatZ (d a b : ℕ) : SP :=
  cond (Nat.ble b a) (cumPrefixSP d (Nat.sub a b)) (0, 0)

theorem spv_cumLeadNatZ (d a b : ℕ) :
    spv (cumLeadNatZ d a b) = cumLead8000 (d : ℤ) ((a : ℤ) - (b : ℤ)) := by
  unfold cumLeadNatZ cumLead8000
  simp only [show ¬ ((d : ℤ) < 0) by omega, ite_false]
  by_cases h : b ≤ a
  · rw [Nat.ble_eq_true_of_le h, Bool.cond_true, spv_cumPrefixSP]
    have ed : (d : ℤ).toNat = d := by omega
    have eu : ((a : ℤ) - (b : ℤ)).toNat = Nat.sub a b := by simp only [Nat.sub_eq]; omega
    rw [ed, eu]
  · have hb : Nat.ble b a = false := Bool.eq_false_iff.mpr fun e => h (Nat.le_of_ble_eq_true e)
    rw [hb, Bool.cond_false]
    have eu : ((a : ℤ) - (b : ℤ)).toNat = 0 := by omega
    rw [eu]
    have hz : TaperMoments.cumPrefix (d : ℤ).toNat 0 = 0 := by
      have := TaperMoments.cumulative_prefix (d : ℤ).toNat 0
      simp at this; exact this.symm
    rw [hz]; rfl

def cappedPrefixNatZ8000 (d a b : ℕ) : SP :=
  cond (Nat.ble 1391 d)
    (spSub (cumLeadNatZ d a b) (cumLeadNatZ (Nat.sub d 1391) a (Nat.add b 4173)))
    (cumLeadNatZ d a b)

theorem spv_cappedPrefixNatZ8000 (d a b : ℕ) :
    spv (cappedPrefixNatZ8000 d a b) = cappedPrefix8000 (d : ℤ) ((a : ℤ) - (b : ℤ)) := by
  unfold cappedPrefixNatZ8000 cappedPrefix8000
  by_cases hd : 1391 ≤ d
  · rw [Nat.ble_eq_true_of_le hd, Bool.cond_true, spv_sub, spv_cumLeadNatZ, spv_cumLeadNatZ]
    have ed : ((Nat.sub d 1391 : ℕ) : ℤ) = (d : ℤ) - 1391 := by simp only [Nat.sub_eq]; omega
    have eu : (a : ℤ) - ((Nat.add b 4173 : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) - 4173 := by
      simp only [Nat.add_eq]; push_cast; ring
    rw [ed, eu]
  · have hb : Nat.ble 1391 d = false := Bool.eq_false_iff.mpr fun e => hd (Nat.le_of_ble_eq_true e)
    rw [hb, Bool.cond_false, spv_cumLeadNatZ]
    have h0 : cumLead8000 ((d : ℤ) - 1391) ((a : ℤ) - (b : ℤ) - 4173) = 0 := by
      unfold cumLead8000; simp [show (d : ℤ) - 1391 < 0 by omega]
    rw [h0, sub_zero]

def cappedWindowNatZ8000 (d a b n : ℕ) : SP :=
  spSub (cappedPrefixNatZ8000 d (Nat.add a 1) b) (cappedPrefixNatZ8000 d (Nat.add a 1) (Nat.add b n))

theorem spv_cappedWindowNatZ8000 (d a b n : ℕ) :
    spv (cappedWindowNatZ8000 d a b n) = cappedWindow8000 (d : ℤ) ((a : ℤ) - (b : ℤ)) n := by
  unfold cappedWindowNatZ8000 cappedWindow8000
  rw [spv_sub, spv_cappedPrefixNatZ8000, spv_cappedPrefixNatZ8000]
  have e1 : ((Nat.add a 1 : ℕ) : ℤ) - (b : ℤ) = (a : ℤ) - (b : ℤ) + 1 := by simp only [Nat.add_eq]; push_cast; ring
  have e2 : ((Nat.add a 1 : ℕ) : ℤ) - ((Nat.add b n : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) + 1 - n := by
    simp only [Nat.add_eq]; push_cast; ring
  rw [e1, e2]

def targetWindowNatZ8000 (d a b n : ℕ) : SP :=
  spSub (cumLeadNatZ d (Nat.add a 1) b) (cumLeadNatZ d (Nat.add a 1) (Nat.add b n))

theorem spv_targetWindowNatZ8000 (d a b n : ℕ) :
    spv (targetWindowNatZ8000 d a b n) = targetWindow8000 (d : ℤ) ((a : ℤ) - (b : ℤ)) n := by
  unfold targetWindowNatZ8000 targetWindow8000
  rw [spv_sub, spv_cumLeadNatZ, spv_cumLeadNatZ]
  have e1 : ((Nat.add a 1 : ℕ) : ℤ) - (b : ℤ) = (a : ℤ) - (b : ℤ) + 1 := by simp only [Nat.add_eq]; push_cast; ring
  have e2 : ((Nat.add a 1 : ℕ) : ℤ) - ((Nat.add b n : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) + 1 - n := by
    simp only [Nat.add_eq]; push_cast; ring
  rw [e1, e2]

def activeRunNat8000 (d : ℕ) (oldHi : SP) (lo n : ℕ) : SP :=
  spSub
    (cond (Nat.blt lo 8000) (spScale (Nat.mul 24 n) oldHi) (cappedWindowNatZ8000 d 12666 lo n))
    (cappedWindowNatZ8000 d 4666 lo n)

theorem spv_activeRunNat8000 (q lo n : ℕ) :
    spv (activeRunNat8000 (gradeCap8000 q) (cappedSP (gradeCap8000 q) 4667) lo n) =
      activeRun8000 q lo n := by
  unfold activeRunNat8000 activeRun8000 gradeCap8000
  dsimp only
  rw [spv_sub, spv_cappedWindowNatZ8000]
  congr 1
  by_cases h : lo < 8000
  · rw [Nat.blt_eq.mpr h, Bool.cond_true, spv_scale, spv_cappedSP, ← cappedCount_eq]
    simp only [h, ite_true, Nat.mul_eq]; push_cast; ring
  · have hb : Nat.blt lo 8000 = false := Bool.eq_false_iff.mpr fun e => h (Nat.blt_eq.mp e)
    rw [hb, Bool.cond_false, spv_cappedWindowNatZ8000]
    simp only [h, ite_false, Nat.cast_ofNat]

def targetRunNatR8000 (q d lo n rem : ℕ) : SP :=
  let ql := Nat.add q lo
  cond (Nat.ble rem d)
    (spAdd (spSub (spSub (targetWindowNatZ8000 d 12666 ql n)
        (targetWindowNatZ8000 (Nat.sub d rem) 12666 (Nat.add ql (Nat.mul 3 rem)) n))
      (targetWindowNatZ8000 d 4666 lo n))
      (targetWindowNatZ8000 (Nat.sub d rem) 4666 lo n))
    (spSub (targetWindowNatZ8000 d 12666 ql n) (targetWindowNatZ8000 d 4666 lo n))

def targetRunNat8000 (q d lo n : ℕ) : SP :=
  cond (Nat.blt (Nat.add 7999 d) q) (0, 0)
    (targetRunNatR8000 q d lo n (Nat.add (kMinN d (Nat.div (Nat.sub (Nat.add 7999 d) q) 4)) 1))

theorem spv_targetRunNat8000 (q lo n : ℕ) :
    spv (targetRunNat8000 q (gradeCap8000 q) lo n) = targetRun8000 q lo n := by
  unfold targetRunNat8000 targetRun8000 gradeCap8000
  dsimp only
  set d := min q (cap8000 q)
  by_cases hlt : 7999 + d < q
  · have hblt : Nat.blt (Nat.add 7999 d) q = true := Nat.blt_eq.mpr hlt
    rw [hblt, Bool.cond_true, if_pos (by omega)]; rfl
  · have hb : Nat.blt (Nat.add 7999 d) q = false := Bool.eq_false_iff.mpr fun e => hlt (Nat.blt_eq.mp e)
    rw [hb, Bool.cond_false, if_neg (by omega)]
    set rem : ℕ := Nat.add (kMinN d (Nat.div (Nat.sub (Nat.add 7999 d) q) 4)) 1
    have hrem : min (d : ℤ) ((7999 - (q : ℤ) + (d : ℤ)) / 4) + 1 = (rem : ℤ) := by
      dsimp only [rem]; rw [kMinN_eq]
      have hdiv : (7999 - (q : ℤ) + (d : ℤ)) / 4 = (((7999 + d - q) / 4 : ℕ) : ℤ) := by omega
      change min (d : ℤ) ((7999 - (q : ℤ) + (d : ℤ)) / 4) + 1 = ((min d ((7999 + d - q) / 4) + 1 : ℕ) : ℤ)
      rw [hdiv]; omega
    rw [hrem]
    unfold targetRunNatR8000
    dsimp only
    have e1 : (12666 : ℤ) - ((Nat.add q lo : ℕ) : ℤ) = 12666 - (q : ℤ) - (lo : ℤ) := by
      simp only [Nat.add_eq]; push_cast; ring
    have e2 : (12666 : ℤ) - ((Nat.add (Nat.add q lo) (Nat.mul 3 rem) : ℕ) : ℤ) =
        12666 - (q : ℤ) - (lo : ℤ) - 3 * (rem : ℤ) := by
      simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
    by_cases hrd : rem ≤ d
    · rw [Nat.ble_eq_true_of_le hrd, Bool.cond_true, spv_add, spv_sub, spv_sub,
        spv_targetWindowNatZ8000, spv_targetWindowNatZ8000, spv_targetWindowNatZ8000, spv_targetWindowNatZ8000]
      simp only [Nat.cast_ofNat]
      have ed : ((Nat.sub d rem : ℕ) : ℤ) = (d : ℤ) - (rem : ℤ) := by simp only [Nat.sub_eq]; omega
      rw [ed, e1, e2]
    · have hbr : Nat.ble rem d = false := Bool.eq_false_iff.mpr fun e => hrd (Nat.le_of_ble_eq_true e)
      rw [hbr, Bool.cond_false, spv_sub, spv_targetWindowNatZ8000, spv_targetWindowNatZ8000]
      simp only [Nat.cast_ofNat]
      rw [e1]
      have hz1 : targetWindow8000 ((d : ℤ) - (rem : ℤ)) (12666 - (q : ℤ) - (lo : ℤ) - 3 * (rem : ℤ)) n = 0 := by
        unfold targetWindow8000 cumLead8000; simp [show (d : ℤ) - (rem : ℤ) < 0 by omega]
      have hz2 : targetWindow8000 ((d : ℤ) - (rem : ℤ)) (4666 - (lo : ℤ)) n = 0 := by
        unfold targetWindow8000 cumLead8000; simp [show (d : ℤ) - (rem : ℤ) < 0 by omega]
      rw [hz1, hz2]; ring

/-! ## Part 4B: `HEAD` Closed-Form Bound (`q ∈ [0, 4667)`) -/

def acHead8000 (q : ℕ) : ℕ :=
  let aEnd := Nat.sub 12667 q
  let raw :=
    cond (Nat.blt q 1391) 0
      (cond (Nat.blt q 1940) (Nat.sub 7105 (Nat.div (Nat.mul (Nat.sub q 1391) 218) 100))
        (cond (Nat.blt q 2300) (Nat.sub 8010 q)
          (cond (Nat.blt q 4200) (Nat.sub 8004 q)
            (Nat.add (Nat.sub 8004 q) (Nat.div (Nat.sub q 4200) 14)))))
  kMinN raw (kMinN 8000 aEnd)

theorem acHead8000_bounds (q : ℕ) : acHead8000 q ≤ 8000 ∧ acHead8000 q ≤ 12667 - q := by
  unfold acHead8000
  rw [kMinN_eq, kMinN_eq]
  exact ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

def headGradeSP (q : ℕ) : SP :=
  let ac := acHead8000 q
  let aEnd := Nat.sub 12667 q
  spAdd (activeRunNat8000 q (cappedSP q 4667) 0 ac) (targetRunNat8000 q q ac (Nat.sub aEnd ac))

private def sumSP_rem (f : ℕ → SP) (lo len : ℕ) : SP :=
  let rec go (q rem : ℕ) (acc : SP) : SP :=
    match rem with
    | 0 => acc
    | rem1 + 1 => go (Nat.add q 1) rem1 (spAdd acc (f q))
  go lo len (0, 0)

private theorem spv_sumSP_rem_go (f : ℕ → SP) (q len : ℕ) (acc : SP) :
    spv (sumSP_rem.go f q len acc) = spv acc + ∑ k ∈ range len, spv (f (q + k)) := by
  induction len generalizing q acc with
  | zero => simp [sumSP_rem.go]
  | succ len ih =>
    rw [sumSP_rem.go, ih, spv_add, sum_range_succ']
    simp only [Nat.add_eq, Nat.add_zero]
    have hc : ∑ k ∈ range len, spv (f (q + 1 + k)) = ∑ k ∈ range len, spv (f (q + (k + 1))) :=
      sum_congr rfl fun k _ => by congr 2; omega
    rw [hc]; ring

theorem spv_sumSP_rem (f : ℕ → SP) (lo len : ℕ) :
    spv (sumSP_rem f lo len) = ∑ q ∈ Ico lo (lo + len), spv (f q) := by
  unfold sumSP_rem
  rw [spv_sumSP_rem_go]
  have h0 : spv (0, 0) = 0 := rfl
  rw [h0, zero_add]
  simpa only [Nat.add_sub_cancel_left] using (sum_Ico_eq_sum_range (fun q => spv (f q)) lo (lo + len)).symm

private def headRemAll : SP := sumSP_rem headGradeSP 0 4667

private theorem rescue_sum_go (f : ℕ → SP) (lo len : ℕ) (a : SP) :
    sumSP_rem.go f lo len a = Rescue739.Rem8.sumSP_rem.go f lo len a := by
  induction len generalizing lo a with
  | zero => rfl
  | succ len ih =>
    rw [sumSP_rem.go, Rescue739.Rem8.sumSP_rem.go]
    exact ih _ _

private theorem head_block_eq (lo len : ℕ) :
    spv (sumSP_rem headGradeSP lo len) = Rescue739.Rem8.spv (Rescue739.Rem8.sumSP_rem Rescue739.Rem8.headGradeSP lo len) :=
  congrArg spv (rescue_sum_go headGradeSP lo len (0, 0))

private theorem headRemAll_check : spv headRemAll = 807585789859975488 := (head_block_eq 0 4667).trans Rescue739.Rem8.headOK

private theorem sum_fin_prod_prefix {M N K : ℕ} (hKM : K ≤ M)
    (f : Fin M × Fin N → ℕ) (g : ℕ → ℕ → ℕ) (cut : ℕ → ℕ) (hcut : ∀ q < K, cut q ≤ N)
    (hmatch : ∀ (x : Fin M) (y : Fin N), x.val < K → f (x, y) = g x.val y.val)
    (hzero : ∀ q < K, ∀ a, cut q ≤ a → a < N → g q a = 0) :
    (∑ i : Fin M × Fin N, if i.1.val < K then f i else 0) =
      ∑ q ∈ Ico 0 K, ∑ a ∈ range (cut q), g q a := by
  rw [Fintype.sum_prod_type]
  have hrow (x : Fin M) :
      (∑ y : Fin N, if x.val < K then f (x, y) else 0) =
        if x.val < K then ∑ a ∈ range (cut x.val), g x.val a else 0 := by
    by_cases hx : x.val < K
    · simp only [hx, ite_true]
      have h1 : (∑ y : Fin N, f (x, y)) = ∑ y : Fin N, g x.val y.val :=
        sum_congr rfl fun y _ => hmatch x y hx
      rw [h1, Fin.sum_univ_eq_sum_range (g x.val) N, range_eq_Ico,
        ← sum_Ico_consecutive _ (Nat.zero_le (cut x.val)) (hcut x.val hx)]
      have hz : ∑ a ∈ Ico (cut x.val) N, g x.val a = 0 :=
        sum_eq_zero fun a ha => hzero x.val hx a (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
      rw [hz, add_zero, ← range_eq_Ico]
    · simp only [hx, ite_false, sum_const_zero]
  have houter : (∑ x : Fin M, ∑ y : Fin N, if (x, y).1.val < K then f (x, y) else 0) =
      ∑ x : Fin M, if x.val < K then ∑ a ∈ range (cut x.val), g x.val a else 0 :=
    sum_congr rfl fun x _ => hrow x
  rw [houter, Fin.sum_univ_eq_sum_range (fun q => if q < K then ∑ a ∈ range (cut q), g q a else 0) M,
    range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le K) hKM]
  have htail : ∑ q ∈ Ico K M, (if q < K then ∑ a ∈ range (cut q), g q a else 0) = 0 :=
    sum_eq_zero fun q hq => if_neg (by have := (mem_Ico.mp hq).1; omega)
  rw [htail, add_zero]
  exact sum_congr rfl fun q hq => if_pos (mem_Ico.mp hq).2

private theorem sum_fin_prod_suffix {M N K : ℕ} (hKM : K ≤ M)
    (f : Fin M × Fin N → ℕ) (g : ℕ → ℕ → ℕ) (cut : ℕ → ℕ) (hcut : ∀ q, K ≤ q → q < M → cut q ≤ N)
    (hmatch : ∀ (x : Fin M) (y : Fin N), K ≤ x.val → f (x, y) = g x.val y.val)
    (hzero : ∀ q, K ≤ q → q < M → ∀ a, cut q ≤ a → a < N → g q a = 0) :
    (∑ i : Fin M × Fin N, if K ≤ i.1.val then f i else 0) =
      ∑ q ∈ Ico K M, ∑ a ∈ range (cut q), g q a := by
  rw [Fintype.sum_prod_type]
  have hrow (x : Fin M) :
      (∑ y : Fin N, if K ≤ x.val then f (x, y) else 0) =
        if K ≤ x.val then ∑ a ∈ range (cut x.val), g x.val a else 0 := by
    by_cases hx : K ≤ x.val
    · simp only [hx, ite_true]
      have h1 : (∑ y : Fin N, f (x, y)) = ∑ y : Fin N, g x.val y.val :=
        sum_congr rfl fun y _ => hmatch x y hx
      rw [h1, Fin.sum_univ_eq_sum_range (g x.val) N, range_eq_Ico,
        ← sum_Ico_consecutive _ (Nat.zero_le (cut x.val)) (hcut x.val hx x.isLt)]
      have hz : ∑ a ∈ Ico (cut x.val) N, g x.val a = 0 :=
        sum_eq_zero fun a ha => hzero x.val hx x.isLt a (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
      rw [hz, add_zero, ← range_eq_Ico]
    · simp only [hx, ite_false, sum_const_zero]
  have houter : (∑ x : Fin M, ∑ y : Fin N, if K ≤ (x, y).1.val then f (x, y) else 0) =
      ∑ x : Fin M, if K ≤ x.val then ∑ a ∈ range (cut x.val), g x.val a else 0 :=
    sum_congr rfl fun x _ => hrow x
  rw [houter, Fin.sum_univ_eq_sum_range (fun q => if K ≤ q then ∑ a ∈ range (cut q), g q a else 0) M,
    range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le K) hKM]
  have hhead : ∑ q ∈ Ico 0 K, (if K ≤ q then ∑ a ∈ range (cut q), g q a else 0) = 0 :=
    sum_eq_zero fun q hq => if_neg (by have := (mem_Ico.mp hq).2; omega)
  rw [hhead, zero_add]
  exact sum_congr rfl fun q hq => if_pos (mem_Ico.mp hq).1

private def boundAt8000 (q a : ℕ) : ℕ :=
  if h : q < 10668 ∧ a < 12667 then
    bound8000 (cap8000 q) (⟨q, h.1⟩, ⟨a, h.2⟩) (power8000 (⟨q, h.1⟩, ⟨a, h.2⟩))
  else 0

theorem head_sum_le8000 :
    (∑ i : BlockIndex8000, if i.1.val < 4667 then debit8000 i else 0) ≤ 33649407910832312 := by
  have h24 : 24 * (↑(∑ i : BlockIndex8000, if i.1.val < 4667 then debit8000 i else 0) : ℤ) ≤
      spv headRemAll := by
    have hsplit : (∑ i : BlockIndex8000, if i.1.val < 4667 then debit8000 i else 0) =
        ∑ q ∈ Ico 0 4667, ∑ a ∈ range (12667 - q), boundAt8000 q a :=
      sum_fin_prod_prefix (by decide : 4667 ≤ 10668) debit8000 boundAt8000 (fun q => 12667 - q)
        (fun q _ => by omega)
        (fun x y hx => by
          unfold debit8000 boundAt8000
          rw [if_neg (by unfold plateau8000; dsimp; omega), dif_pos ⟨x.isLt, y.isLt⟩])
        (fun q hq a ha1 ha2 => by
          unfold boundAt8000; rw [dif_pos ⟨by omega, ha2⟩]
          exact bound_eq_zero_of_ge (⟨q, by omega⟩, ⟨a, ha2⟩) (by dsimp; omega))
    rw [hsplit]
    unfold headRemAll
    rw [spv_sumSP_rem, Nat.zero_add, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun q hq => ?_
    have hq4 : q < 4667 := (mem_Ico.mp hq).2
    have hgc : gradeCap8000 q = q := by unfold gradeCap8000 cap8000; simp only [show q < 9200 by omega, ite_true]; omega
    obtain ⟨hac1, hac2⟩ := acHead8000_bounds q
    set ac := acHead8000 q
    unfold headGradeSP
    dsimp only
    simp only [Nat.sub_eq]
    rw [spv_add,
      show activeRunNat8000 q (cappedSP q 4667) 0 ac =
          activeRunNat8000 (gradeCap8000 q) (cappedSP (gradeCap8000 q) 4667) 0 ac by rw [hgc],
      show targetRunNat8000 q q ac (12667 - q - ac) =
          targetRunNat8000 q (gradeCap8000 q) ac (12667 - q - ac) by rw [hgc],
      spv_activeRunNat8000, spv_targetRunNat8000,
      ← activeRun8000_eq q 0 ac (Or.inl (by omega)),
      ← targetRun8000_eq q ac (12667 - q - ac) (by omega) (by omega)]
    rw [← mul_add, Nat.cast_sum]
    apply mul_le_mul_of_nonneg_left _ (by decide : (0 : ℤ) ≤ 24)
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le ac) hac2]
    refine add_le_add ?_ ?_
    · rw [← range_eq_Ico]
      refine sum_le_sum fun a ha => ?_
      have ha' := mem_range.mp ha
      unfold boundAt8000; rw [dif_pos (by omega)]
      simpa only [Nat.zero_add] using bound_le_active (⟨q, by omega⟩, ⟨a, by omega⟩)
    · rw [sum_Ico_eq_sum_range]
      refine sum_le_sum fun a ha => ?_
      have ha' := mem_range.mp ha
      unfold boundAt8000; rw [dif_pos (by omega)]
      exact bound_le_target (⟨q, by omega⟩, ⟨ac + a, by omega⟩)
  rw [headRemAll_check] at h24
  omega

/-! ## Part 4C: `O(1)` `sumDenLin` & `TAIL` 3-Interval Bound (`q ∈ [9200, 10667]`) -/

private def S1N (Q : ℕ) : ℕ := Nat.div (Nat.mul Q (Nat.sub Q 1)) 2
private def S2N (Q : ℕ) : ℕ := Nat.div (Nat.mul (Nat.mul Q (Nat.sub Q 1)) (Nat.sub (Nat.mul 2 Q) 1)) 6
private def S3N (Q : ℕ) : ℕ := let s := S1N Q; Nat.mul s s

private theorem S1N_eq (Q : ℕ) : (S1N Q : ℚ) = ∑ k ∈ range Q, (k : ℚ) := by
  unfold S1N
  induction Q with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    have hd1 : 2 ∣ (m + 1) * m := (Nat.even_mul_pred_self (m + 1)).two_dvd
    have hd0 : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
    have h1 : (Nat.div (Nat.mul (m + 1) (Nat.sub (m + 1) 1)) 2 : ℚ) * 2 = ((m + 1) * m : ℕ) := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hd1)
    have h0 : (Nat.div (Nat.mul m (Nat.sub m 1)) 2 : ℚ) * 2 = (m * (m - 1) : ℕ) := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hd0)
    rcases m with _ | m <;> push_cast at h1 h0 ⊢ <;> linarith

private theorem S2N_eq (Q : ℕ) : (S2N Q : ℚ) = ∑ k ∈ range Q, (k : ℚ) ^ 2 := by
  unfold S2N
  have hdvd : ∀ n : ℕ, 6 ∣ n * (n - 1) * (2 * n - 1) := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      rcases k with _ | k
      · simp
      · refine ⟨t + (k + 1) * (k + 1), ?_⟩
        have h1 : k + 1 + 1 - 1 = k + 1 := rfl
        have h2 : 2 * (k + 1 + 1) - 1 = 2 * k + 3 := by omega
        have h3 : k + 1 - 1 = k := rfl
        have h4 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [h1, h2]
        rw [h3, h4] at ht
        linarith
  induction Q with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    have h1 : (Nat.div (Nat.mul (Nat.mul (m + 1) (Nat.sub (m + 1) 1)) (Nat.sub (Nat.mul 2 (m + 1)) 1)) 6 : ℚ) * 6 =
        ((m + 1) * m * (2 * m + 1) : ℕ) := by
      have hm := Nat.mul_div_cancel' (hdvd (m + 1))
      have heq : (m + 1) * (m + 1 - 1) * (2 * (m + 1) - 1) = (m + 1) * m * (2 * m + 1) := by
        rw [Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      rw [heq] at hm
      exact_mod_cast (by rw [Nat.mul_comm]; exact hm)
    have h0 : (Nat.div (Nat.mul (Nat.mul m (Nat.sub m 1)) (Nat.sub (Nat.mul 2 m) 1)) 6 : ℚ) * 6 =
        (m * (m - 1) * (2 * m - 1) : ℕ) := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' (hdvd m))
    rcases m with _ | m
    · norm_num at h1 h0 ⊢
    · have hsub1 : ((2 * (m + 1) - 1 : ℕ) : ℚ) = 2 * (m : ℚ) + 1 := by
        have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [this]; push_cast; ring
      push_cast at h1 h0 ⊢; rw [hsub1] at h0; linarith

private theorem S3N_eq (Q : ℕ) : (S3N Q : ℚ) = ∑ k ∈ range Q, (k : ℚ) ^ 3 := by
  unfold S3N; simp only [Nat.mul_eq, Nat.cast_mul]
  rw [S1N_eq]
  induction Q with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ← ih]
    have hlin : (∑ k ∈ range m, (k : ℚ)) = (m : ℚ) * (m - 1) / 2 := by
      clear ih; induction m with
      | zero => simp
      | succ k ihk => rw [sum_range_succ, ihk]; push_cast; ring
    rw [hlin]; ring

def sumDenProg6F (m0 step Q : ℕ) : ℕ :=
  cond (Nat.beq Q 0) 0 (
    let q0 := Nat.div m0 6; let r := Nat.mod m0 6
    let p1 := S1N Q; let p2 := S2N Q; let p3 := S3N Q
    let sq1 := Nat.add (Nat.mul q0 Q) (Nat.mul step p1)
    let q02 := Nat.mul q0 q0; let st2 := Nat.mul step step
    let sq2 := Nat.add (Nat.add (Nat.mul q02 Q) (Nat.mul (Nat.mul (Nat.mul 2 q0) step) p1)) (Nat.mul st2 p2)
    let sq3 := Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul q02 q0) Q)
                 (Nat.mul (Nat.mul (Nat.mul 3 q02) step) p1))
                 (Nat.mul (Nat.mul (Nat.mul 3 q0) st2) p2)) (Nat.mul (Nat.mul st2 step) p3)
    let c0 := Nat.add 2 (Nat.mul r (Nat.add r 1))
    let c1 := Nat.add (Nat.add 11 (Nat.mul 7 r)) (Nat.mul r r)
    let c2 := Nat.add 21 (Nat.mul 6 r)
    Nat.div (Nat.add (Nat.add (Nat.add (Nat.mul c0 Q) (Nat.mul c1 sq1)) (Nat.mul c2 sq2)) (Nat.mul 12 sq3)) 2)

private theorem two_mul_denF (u : ℕ) :
    2 * (denF u : ℚ) =
      (2 + (u % 6 : ℕ) * ((u % 6 : ℕ) + 1)) +
      (11 + 7 * (u % 6 : ℕ) + (u % 6 : ℕ) * (u % 6 : ℕ)) * (u / 6 : ℕ) +
      (21 + 6 * (u % 6 : ℕ)) * ((u / 6 : ℕ) : ℚ) ^ 2 +
      12 * ((u / 6 : ℕ) : ℚ) ^ 3 := by
  have hz : (denF u : ℤ) = K1_13_2.denominator (u : ℤ) := by
    rw [denF_eq, Low6969GateCell.denN_eq]
  have hsc := K1_13_2_3.scaled_denominator (u : ℤ) (Int.natCast_nonneg u)
  rw [← hz] at hsc
  unfold K1_13_2_3.polyDen at hsc
  have hq : ((u : ℤ) / 6) = ((u / 6 : ℕ) : ℤ) := by omega
  have hr : ((u : ℤ) % 6) = ((u % 6 : ℕ) : ℤ) := by omega
  rw [hq, hr] at hsc
  have hq' := congrArg (Int.cast : ℤ → ℚ) hsc
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at hq'
  ring_nf at hq' ⊢
  linarith

theorem sumDenProg6F_eq (m0 step Q : ℕ) :
    sumDenProg6F m0 step Q = ∑ k ∈ range Q, denF (m0 + 6 * step * k) := by
  unfold sumDenProg6F
  by_cases hQ : Q = 0
  · subst hQ; simp
  · have hb : Nat.beq Q 0 = false := Bool.eq_false_iff.mpr fun e => hQ (Nat.eq_of_beq_eq_true e)
    rw [hb, Bool.cond_false]
    have hsum : (2 : ℚ) * (∑ k ∈ range Q, denF (m0 + 6 * step * k) : ℕ) =
        ((2 + (m0 % 6) * (m0 % 6 + 1)) * Q +
         (11 + 7 * (m0 % 6) + (m0 % 6) * (m0 % 6)) * ((m0 / 6) * Q + step * S1N Q) +
         (21 + 6 * (m0 % 6)) * ((m0 / 6) * (m0 / 6) * Q + 2 * (m0 / 6) * step * S1N Q + step * step * S2N Q) +
         12 * ((m0 / 6) * (m0 / 6) * (m0 / 6) * Q + 3 * (m0 / 6) * (m0 / 6) * step * S1N Q +
               3 * (m0 / 6) * step * step * S2N Q + step * step * step * S3N Q) : ℕ) := by
      rw [Nat.cast_sum, mul_sum]
      have hterm (k : ℕ) : (2 : ℚ) * (denF (m0 + 6 * step * k) : ℚ) =
          (2 + (m0 % 6 : ℕ) * ((m0 % 6 : ℕ) + 1)) +
          (11 + 7 * (m0 % 6 : ℕ) + (m0 % 6 : ℕ) * (m0 % 6 : ℕ)) * ((m0 / 6 : ℕ) + step * k) +
          (21 + 6 * (m0 % 6 : ℕ)) * (((m0 / 6 : ℕ) + step * k : ℚ) ^ 2) +
          12 * (((m0 / 6 : ℕ) + step * k : ℚ) ^ 3) := by
        rw [two_mul_denF]
        have hmod : (m0 + 6 * step * k) % 6 = m0 % 6 := by
          rw [mul_assoc, Nat.add_mul_mod_self_left]
        have hdiv : (m0 + 6 * step * k) / 6 = m0 / 6 + step * k := by
          rw [mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
        rw [hmod, hdiv]; push_cast; ring
      simp_rw [hterm]
      have hexp (k : ℕ) :
          (2 + (m0 % 6 : ℕ) * ((m0 % 6 : ℕ) + 1)) +
          (11 + 7 * (m0 % 6 : ℕ) + (m0 % 6 : ℕ) * (m0 % 6 : ℕ)) * ((m0 / 6 : ℕ) + step * k) +
          (21 + 6 * (m0 % 6 : ℕ)) * (((m0 / 6 : ℕ) + step * k : ℚ) ^ 2) +
          12 * (((m0 / 6 : ℕ) + step * k : ℚ) ^ 3) =
          ((2 + (m0 % 6 : ℕ) * ((m0 % 6 : ℕ) + 1)) +
           (11 + 7 * (m0 % 6 : ℕ) + (m0 % 6 : ℕ) * (m0 % 6 : ℕ)) * (m0 / 6 : ℕ) +
           (21 + 6 * (m0 % 6 : ℕ)) * (m0 / 6 : ℕ) ^ 2 + 12 * (m0 / 6 : ℕ) ^ 3) +
          ((11 + 7 * (m0 % 6 : ℕ) + (m0 % 6 : ℕ) * (m0 % 6 : ℕ)) * step +
           (21 + 6 * (m0 % 6 : ℕ)) * (2 * (m0 / 6 : ℕ) * step) +
           12 * (3 * (m0 / 6 : ℕ) ^ 2 * step)) * k +
          ((21 + 6 * (m0 % 6 : ℕ)) * (step : ℚ) ^ 2 +
           12 * (3 * (m0 / 6 : ℕ) * (step : ℚ) ^ 2)) * (k : ℚ) ^ 2 +
          (12 * (step : ℚ) ^ 3) * (k : ℚ) ^ 3 := by ring
      simp_rw [hexp, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        ← mul_sum, ← S1N_eq, ← S2N_eq, ← S3N_eq]
      push_cast; ring
    have hnat : 2 * (∑ k ∈ range Q, denF (m0 + 6 * step * k)) =
        (2 + (m0 % 6) * (m0 % 6 + 1)) * Q +
         (11 + 7 * (m0 % 6) + (m0 % 6) * (m0 % 6)) * ((m0 / 6) * Q + step * S1N Q) +
         (21 + 6 * (m0 % 6)) * ((m0 / 6) * (m0 / 6) * Q + 2 * (m0 / 6) * step * S1N Q + step * step * S2N Q) +
         12 * ((m0 / 6) * (m0 / 6) * (m0 / 6) * Q + 3 * (m0 / 6) * (m0 / 6) * step * S1N Q +
               3 * (m0 / 6) * step * step * S2N Q + step * step * step * S3N Q) := by
      exact_mod_cast hsum
    symm
    dsimp only
    have hdiv := Nat.mul_div_cancel_left (∑ k ∈ range Q, denF (m0 + 6 * step * k)) (by decide : 0 < 2)
    rw [← hdiv, hnat]
    simp only [Nat.add_eq, Nat.mul_eq, show ∀ a b : ℕ, a.div b = a / b from fun _ _ => rfl,
      show ∀ a b : ℕ, a.mod b = a % b from fun _ _ => rfl]
    congr 1; ring

def sumDenStepF (a0 step n : ℕ) : ℕ :=
  cond (Nat.beq n 0) 0 (
    Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (sumDenProg6F a0 step (Nat.div (Nat.add n 5) 6))
      (sumDenProg6F (Nat.add a0 step) step (Nat.div (Nat.add n 4) 6)))
      (sumDenProg6F (Nat.add a0 (Nat.mul 2 step)) step (Nat.div (Nat.add n 3) 6)))
      (sumDenProg6F (Nat.add a0 (Nat.mul 3 step)) step (Nat.div (Nat.add n 2) 6)))
      (sumDenProg6F (Nat.add a0 (Nat.mul 4 step)) step (Nat.div (Nat.add n 1) 6)))
      (sumDenProg6F (Nat.add a0 (Nat.mul 5 step)) step (Nat.div n 6)))

private theorem nat_div_eq (a b : ℕ) : a.div b = a / b := rfl

theorem sumDenStepF_eq (a0 step n : ℕ) :
    sumDenStepF a0 step n = ∑ k ∈ range n, denF (a0 + step * k) := by
  unfold sumDenStepF
  by_cases hn : n = 0
  · subst hn; simp
  · have hb : Nat.beq n 0 = false := Bool.eq_false_iff.mpr fun e => hn (Nat.eq_of_beq_eq_true e)
    rw [hb, Bool.cond_false]
    simp only [Nat.add_eq, Nat.mul_eq, nat_div_eq, sumDenProg6F_eq]
    clear hb hn
    induction n with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ← ih]
      set q := m / 6
      have hmod : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hmod with h | h | h | h | h | h
      · rw [show (m + 1 + 5) / 6 = q + 1 by omega, show (m + 1 + 4) / 6 = q by omega,
          show (m + 1 + 3) / 6 = q by omega, show (m + 1 + 2) / 6 = q by omega,
          show (m + 1 + 1) / 6 = q by omega, show (m + 1) / 6 = q by omega, sum_range_succ]
        rw [show a0 + 6 * step * q = a0 + step * m by
          rw [show 6 * step * q = step * (6 * q) by ring, show 6 * q = m by omega]]; ring
      · rw [show (m + 1 + 5) / 6 = q + 1 by omega, show (m + 1 + 4) / 6 = q + 1 by omega,
          show (m + 1 + 3) / 6 = q by omega, show (m + 1 + 2) / 6 = q by omega,
          show (m + 1 + 1) / 6 = q by omega, show (m + 1) / 6 = q by omega,
          sum_range_succ (f := fun k => denF (a0 + step + 6 * step * k)) q]
        rw [show a0 + step + 6 * step * q = a0 + step * m by
          rw [show a0 + step + 6 * step * q = a0 + step * (6 * q + 1) by ring, show 6 * q + 1 = m by omega]]; ring
      · rw [show (m + 1 + 5) / 6 = q + 1 by omega, show (m + 1 + 4) / 6 = q + 1 by omega,
          show (m + 1 + 3) / 6 = q + 1 by omega, show (m + 1 + 2) / 6 = q by omega,
          show (m + 1 + 1) / 6 = q by omega, show (m + 1) / 6 = q by omega,
          sum_range_succ (f := fun k => denF (a0 + 2 * step + 6 * step * k)) q]
        rw [show a0 + 2 * step + 6 * step * q = a0 + step * m by
          rw [show a0 + 2 * step + 6 * step * q = a0 + step * (6 * q + 2) by ring, show 6 * q + 2 = m by omega]]; ring
      · rw [show (m + 1 + 5) / 6 = q + 1 by omega, show (m + 1 + 4) / 6 = q + 1 by omega,
          show (m + 1 + 3) / 6 = q + 1 by omega, show (m + 1 + 2) / 6 = q + 1 by omega,
          show (m + 1 + 1) / 6 = q by omega, show (m + 1) / 6 = q by omega,
          sum_range_succ (f := fun k => denF (a0 + 3 * step + 6 * step * k)) q]
        rw [show a0 + 3 * step + 6 * step * q = a0 + step * m by
          rw [show a0 + 3 * step + 6 * step * q = a0 + step * (6 * q + 3) by ring, show 6 * q + 3 = m by omega]]; ring
      · rw [show (m + 1 + 5) / 6 = q + 1 by omega, show (m + 1 + 4) / 6 = q + 1 by omega,
          show (m + 1 + 3) / 6 = q + 1 by omega, show (m + 1 + 2) / 6 = q + 1 by omega,
          show (m + 1 + 1) / 6 = q + 1 by omega, show (m + 1) / 6 = q by omega,
          sum_range_succ (f := fun k => denF (a0 + 4 * step + 6 * step * k)) q]
        rw [show a0 + 4 * step + 6 * step * q = a0 + step * m by
          rw [show a0 + 4 * step + 6 * step * q = a0 + step * (6 * q + 4) by ring, show 6 * q + 4 = m by omega]]; ring
      · rw [show (m + 1 + 5) / 6 = q + 1 by omega, show (m + 1 + 4) / 6 = q + 1 by omega,
          show (m + 1 + 3) / 6 = q + 1 by omega, show (m + 1 + 2) / 6 = q + 1 by omega,
          show (m + 1 + 1) / 6 = q + 1 by omega, show (m + 1) / 6 = q + 1 by omega,
          sum_range_succ (f := fun k => denF (a0 + 5 * step + 6 * step * k)) q]
        rw [show a0 + 5 * step + 6 * step * q = a0 + step * m by
          rw [show a0 + 5 * step + 6 * step * q = a0 + step * (6 * q + 5) by ring, show 6 * q + 5 = m by omega]]; ring

/-- `O(1)` sum of `denominator (A + B * a)` over `a ∈ Ico lo hi` for ANY `A B : ℤ`. -/
def sumDenLinZ (A B : ℤ) (lo hi : ℕ) : ℕ :=
  if hi ≤ lo then 0
  else if B = 0 then
    if A < 0 then 0 else Nat.mul (Nat.sub hi lo) (denF A.toNat)
  else if 0 < B then
    let A0 := A + B * (lo : ℤ); let len := Nat.sub hi lo
    let skip := if 0 ≤ A0 then 0 else ((-A0) + B - 1).toNat / B.toNat
    if len ≤ skip then 0 else sumDenStepF (A0 + B * (skip : ℤ)).toNat B.toNat (Nat.sub len skip)
  else
    let step := (-B).toNat
    let A_last := A + B * ((hi - 1 : ℕ) : ℤ); let len := Nat.sub hi lo
    let skip := if 0 ≤ A_last then 0 else ((-A_last).toNat + step - 1) / step
    if len ≤ skip then 0 else sumDenStepF (A_last + (step : ℤ) * (skip : ℤ)).toNat step (Nat.sub len skip)

private theorem denF_eq_denominator (z : ℤ) (hz : 0 ≤ z) :
    (denF z.toNat : ℤ) = denominator z := by
  rw [denF_eq, ← Low6969GateCell.denN_eq, Int.toNat_of_nonneg hz]

theorem sumDenLinZ_eq (A B : ℤ) (lo hi : ℕ) :
    (sumDenLinZ A B lo hi : ℤ) = ∑ a ∈ Ico lo hi, denominator (A + B * (a : ℤ)) := by
  unfold sumDenLinZ
  by_cases hle : hi ≤ lo
  · rw [if_pos hle, Ico_eq_empty_of_le hle, sum_empty]; rfl
  · rw [if_neg hle]
    by_cases hB0 : B = 0
    · rw [if_pos hB0]; subst hB0
      simp only [zero_mul, add_zero]
      by_cases hA : A < 0
      · rw [if_pos hA]; symm
        exact sum_eq_zero fun _ _ => K1_13_2_3.denominator_of_neg A hA
      · rw [if_neg hA, sum_const, Nat.card_Ico, nsmul_eq_mul]
        simp only [Nat.mul_eq, Nat.sub_eq, Nat.cast_mul]
        rw [denF_eq_denominator A (by omega)]
    · rw [if_neg hB0]
      by_cases hBp : 0 < B
      · rw [if_pos hBp]
        set A0 := A + B * (lo : ℤ); set len := hi - lo
        set skip := if 0 ≤ A0 then 0 else ((-A0) + B - 1).toNat / B.toNat
        have hskip_iff (k : ℕ) : skip ≤ k ↔ 0 ≤ A0 + B * (k : ℤ) := by
          dsimp [skip]
          by_cases h0 : 0 ≤ A0
          · rw [if_pos h0]; constructor <;> intro _ <;> nlinarith
          · rw [if_neg h0]
            have hBn : (B.toNat : ℤ) = B := by omega
            have hAn : ((-A0 + B - 1).toNat : ℤ) = -A0 + B - 1 := by omega
            have hBpN : 0 < B.toNat := by omega
            constructor
            · intro hk
              have h1 := Nat.mul_le_mul_right B.toNat hk
              have h2 := Nat.div_add_mod (-A0 + B - 1).toNat B.toNat
              have h3 := Nat.mod_lt (-A0 + B - 1).toNat hBpN
              have h1z : ((((-A0 + B - 1).toNat / B.toNat : ℕ) : ℤ) * (B.toNat : ℤ)) ≤ (k : ℤ) * (B.toNat : ℤ) := by
                exact_mod_cast h1
              have h2z : ((B.toNat : ℤ) * (((-A0 + B - 1).toNat / B.toNat : ℕ) : ℤ)) +
                  (((-A0 + B - 1).toNat % B.toNat : ℕ) : ℤ) = ((-A0 + B - 1).toNat : ℤ) := by
                exact_mod_cast h2
              have h3z : (((-A0 + B - 1).toNat % B.toNat : ℕ) : ℤ) < (B.toNat : ℤ) := by
                exact_mod_cast h3
              nlinarith
            · intro hk
              have h1 : (-A0 + B - 1).toNat < (k + 1) * B.toNat := by zify; nlinarith
              exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hBpN).mpr h1)
        rw [sum_Ico_eq_sum_range]
        have harg (k : ℕ) : A + B * ((lo + k : ℕ) : ℤ) = A0 + B * (k : ℤ) := by dsimp [A0]; push_cast; ring
        simp_rw [harg]
        simp only [Nat.sub_eq]
        change ((if len ≤ skip then 0 else sumDenStepF (A0 + B * (skip : ℤ)).toNat B.toNat (len - skip) : ℕ) : ℤ) = _
        by_cases hls : len ≤ skip
        · rw [if_pos hls]; symm
          refine sum_eq_zero fun k hk => K1_13_2_3.denominator_of_neg _ ?_
          have hlt : ¬ skip ≤ k := by have := mem_range.mp hk; omega
          have := (hskip_iff k).not.mp hlt; omega
        · rw [if_neg hls, sumDenStepF_eq, Nat.cast_sum]
          have hsl : skip ≤ len := by omega
          rw [show range (hi - lo) = Ico 0 len from range_eq_Ico len,
            ← sum_Ico_consecutive _ (Nat.zero_le skip) hsl]
          have hzero : ∑ k ∈ Ico 0 skip, denominator (A0 + B * (k : ℤ)) = 0 :=
            sum_eq_zero fun k hk => K1_13_2_3.denominator_of_neg _ (by
              have := (hskip_iff k).not.mp (by have := (mem_Ico.mp hk).2; omega); omega)
          rw [hzero, zero_add, sum_Ico_eq_sum_range]
          refine sum_congr rfl fun k _ => ?_
          have hnn : 0 ≤ A0 + B * (skip : ℤ) := (hskip_iff skip).mp le_rfl
          rw [denF_eq, ← Low6969GateCell.denN_eq]
          congr 1; push_cast
          have h1 : ((A0 + B * (skip : ℤ)).toNat : ℤ) = A0 + B * (skip : ℤ) := by omega
          have h2 : (B.toNat : ℤ) = B := by omega
          rw [h1, h2]; ring
      · rw [if_neg hBp]
        have hBn : B < 0 := by omega
        set step := (-B).toNat
        have hst : (step : ℤ) = -B := by omega
        have hst_pos : 0 < step := by omega
        set A_last := A + B * ((hi - 1 : ℕ) : ℤ); set len := hi - lo
        set skip := if 0 ≤ A_last then 0 else ((-A_last).toNat + step - 1) / step
        have hskip_iff (k : ℕ) : skip ≤ k ↔ 0 ≤ A_last + (step : ℤ) * (k : ℤ) := by
          dsimp [skip]
          by_cases h0 : 0 ≤ A_last
          · rw [if_pos h0]; constructor <;> intro _ <;> nlinarith
          · rw [if_neg h0]
            have hAn : ((-A_last).toNat : ℤ) = -A_last := by omega
            have hsub : ((((-A_last).toNat + step - 1 : ℕ) : ℤ)) = ((-A_last).toNat : ℤ) + (step : ℤ) - 1 := by omega
            constructor
            · intro hk
              have h1 := Nat.mul_le_mul_right step hk
              have h2 := Nat.div_add_mod ((-A_last).toNat + step - 1) step
              have h3 := Nat.mod_lt ((-A_last).toNat + step - 1) hst_pos
              have h1z : (((((-A_last).toNat + step - 1) / step : ℕ) : ℤ) * (step : ℤ)) ≤ (k : ℤ) * (step : ℤ) := by
                exact_mod_cast h1
              have h2z : ((step : ℤ) * ((((-A_last).toNat + step - 1) / step : ℕ) : ℤ)) +
                  ((((-A_last).toNat + step - 1) % step : ℕ) : ℤ) = ((((-A_last).toNat + step - 1 : ℕ) : ℤ)) := by
                exact_mod_cast h2
              have h3z : ((((-A_last).toNat + step - 1) % step : ℕ) : ℤ) < (step : ℤ) := by
                exact_mod_cast h3
              nlinarith
            · intro hk
              have h1 : (-A_last).toNat + step - 1 < (k + 1) * step := by
                have h1z : ((((-A_last).toNat + step - 1 : ℕ) : ℤ)) < (((k + 1) * step : ℕ) : ℤ) := by
                  push_cast; nlinarith
                exact_mod_cast h1z
              exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hst_pos).mpr h1)
        -- Reverse Ico lo hi to k = 0..len-1 via a = (hi - 1) - k!
        have hrev : ∑ a ∈ Ico lo hi, denominator (A + B * (a : ℤ)) =
            ∑ k ∈ range len, denominator (A_last + (step : ℤ) * (k : ℤ)) := by
          refine sum_nbij' (fun a => hi - 1 - a) (fun k => hi - 1 - k) ?_ ?_ ?_ ?_ ?_
          · intro a ha; exact mem_range.mpr (by have := mem_Ico.mp ha; omega)
          · intro k hk; exact mem_Ico.mpr (by have := mem_range.mp hk; omega)
          · intro a ha; have := mem_Ico.mp ha; omega
          · intro k hk; have := mem_range.mp hk; omega
          · intro a ha
            have ha1 := (mem_Ico.mp ha).1; have ha2 := (mem_Ico.mp ha).2
            congr 1; dsimp [A_last]
            have hsub : ((hi - 1 - a : ℕ) : ℤ) = ((hi - 1 : ℕ) : ℤ) - (a : ℤ) := by omega
            rw [hsub, hst]; ring
        rw [hrev]
        dsimp only; simp only [Nat.sub_eq]
        change ((if len ≤ skip then 0 else sumDenStepF (A_last + (step : ℤ) * (skip : ℤ)).toNat step (len - skip) : ℕ) : ℤ) = _
        by_cases hls : len ≤ skip
        · rw [if_pos hls]; symm
          refine sum_eq_zero fun k hk => K1_13_2_3.denominator_of_neg _ ?_
          have := (hskip_iff k).not.mp (by have := mem_range.mp hk; omega); omega
        · rw [if_neg hls, sumDenStepF_eq, Nat.cast_sum]
          have hsl : skip ≤ len := by omega
          rw [show range len = Ico 0 len from range_eq_Ico len,
            ← sum_Ico_consecutive _ (Nat.zero_le skip) hsl]
          have hzero : ∑ k ∈ Ico 0 skip, denominator (A_last + (step : ℤ) * (k : ℤ)) = 0 :=
            sum_eq_zero fun k hk => K1_13_2_3.denominator_of_neg _ (by
              have := (hskip_iff k).not.mp (by have := (mem_Ico.mp hk).2; omega); omega)
          rw [hzero, zero_add, sum_Ico_eq_sum_range]
          refine sum_congr rfl fun k _ => ?_
          have hnn : 0 ≤ A_last + (step : ℤ) * (skip : ℤ) := (hskip_iff skip).mp le_rfl
          rw [denF_eq, ← Low6969GateCell.denN_eq]
          congr 1; push_cast
          have h1 : ((A_last + (step : ℤ) * (skip : ℤ)).toNat : ℤ) = A_last + (step : ℤ) * (skip : ℤ) := by omega
          rw [h1]; ring

/-- `O(1)` sum of `cumulative (aD + bD * a) (aU + bU * a)` over `a ∈ Ico lo hi`,
    for the monotone regime `0 < bD ∧ bU ≤ 0` (covering ALL 6 `kl1` terms!). -/
def sumCumLinBlock (aD bD aV bV : ℤ) (lo hi : ℕ) : SP :=
  let p := Nat.add (Nat.add (Nat.add
    (sumDenLinZ aV bV lo hi)
    (sumDenLinZ (aV - 2 * aD - 3) (bV - 2 * bD) lo hi))
    (sumDenLinZ (aV - 2 * aD - 4) (bV - 2 * bD) lo hi))
    (sumDenLinZ (aV - 2 * aD - 5) (bV - 2 * bD) lo hi)
  let n := Nat.add (Nat.add (Nat.add
    (sumDenLinZ (aV - aD - 1) (bV - bD) lo hi)
    (sumDenLinZ (aV - aD - 2) (bV - bD) lo hi))
    (sumDenLinZ (aV - aD - 3) (bV - bD) lo hi))
    (sumDenLinZ (aV - 3 * aD - 6) (bV - 3 * bD) lo hi)
  (p, n)

private theorem spv_sumCumLinBlock (aD bD aV bV : ℤ) (lo hi : ℕ) :
    spv (sumCumLinBlock aD bD aV bV lo hi) =
      ∑ a ∈ Ico lo hi,
        (denominator (aV + bV * a) - denominator (aV + bV * a - (aD + bD * a) - 1) -
         denominator (aV + bV * a - (aD + bD * a) - 2) - denominator (aV + bV * a - (aD + bD * a) - 3) +
         denominator (aV + bV * a - 2 * (aD + bD * a) - 3) + denominator (aV + bV * a - 2 * (aD + bD * a) - 4) +
         denominator (aV + bV * a - 2 * (aD + bD * a) - 5) - denominator (aV + bV * a - 3 * (aD + bD * a) - 6)) := by
  unfold sumCumLinBlock spv
  dsimp only
  simp only [Nat.add_eq, Nat.cast_add, sumDenLinZ_eq]
  simp only [sum_add_distrib, sum_sub_distrib]
  have h1 : ∀ a : ℕ, aV - 2 * aD - 3 + (bV - 2 * bD) * a = aV + bV * a - 2 * (aD + bD * a) - 3 := fun _ => by ring
  have h2 : ∀ a : ℕ, aV - 2 * aD - 4 + (bV - 2 * bD) * a = aV + bV * a - 2 * (aD + bD * a) - 4 := fun _ => by ring
  have h3 : ∀ a : ℕ, aV - 2 * aD - 5 + (bV - 2 * bD) * a = aV + bV * a - 2 * (aD + bD * a) - 5 := fun _ => by ring
  have h4 : ∀ a : ℕ, aV - aD - 1 + (bV - bD) * a = aV + bV * a - (aD + bD * a) - 1 := fun _ => by ring
  have h5 : ∀ a : ℕ, aV - aD - 2 + (bV - bD) * a = aV + bV * a - (aD + bD * a) - 2 := fun _ => by ring
  have h6 : ∀ a : ℕ, aV - aD - 3 + (bV - bD) * a = aV + bV * a - (aD + bD * a) - 3 := fun _ => by ring
  have h7 : ∀ a : ℕ, aV - 3 * aD - 6 + (bV - 3 * bD) * a = aV + bV * a - 3 * (aD + bD * a) - 6 := fun _ => by ring
  simp_rw [h1, h2, h3, h4, h5, h6, h7]; ring

def sumCumLinZ (aD bD aU bU : ℤ) (lo hi : ℕ) : SP :=
  -- Active region: aD + bD*a ≥ 0 (a ≥ loD) ∧ aU + bU*a ≥ 0 (a < hiU)
  let loD := if 0 ≤ aD then 0 else ((-aD) + bD - 1).toNat / bD.toNat
  let hiU := if aU < 0 then 0 else if bU = 0 then hi else aU.toNat / (-bU).toNat + 1
  let lo1 := kMaxN lo loD
  let hi1 := kMinN hi hiU
  if hi1 ≤ lo1 then (0, 0)
  else
    -- Switch point: 3*(aD + bD*a) ≥ aU + bU*a <=> (3*bD - bU)*a ≥ aU - 3*aD
    let diff := aU - 3 * aD
    let slope := 3 * bD - bU
    let sw := if diff ≤ 0 then 0 else (diff + slope - 1).toNat / slope.toNat
    let mid := kMinN hi1 (kMaxN lo1 sw)
    -- On [lo1, mid): 3*D < U so v = 3*D; on [mid, hi1): U ≤ 3*D so v = U!
    spAdd (sumCumLinBlock aD bD (3 * aD) (3 * bD) lo1 mid)
          (sumCumLinBlock aD bD aU bU mid hi1)

theorem spv_sumCumLinZ {aD bD aU bU : ℤ} (hbD : 0 < bD) (hbU : bU ≤ 0) (lo hi : ℕ) :
    spv (sumCumLinZ aD bD aU bU lo hi) =
      ∑ a ∈ Ico lo hi, cumulative (aD + bD * (a : ℤ)) (aU + bU * (a : ℤ)) := by
  unfold sumCumLinZ
  dsimp only
  rw [kMaxN_eq, kMinN_eq]
  set loD := if 0 ≤ aD then 0 else ((-aD) + bD - 1).toNat / bD.toNat
  set hiU := if aU < 0 then 0 else if bU = 0 then hi else aU.toNat / (-bU).toNat + 1
  set lo1 := max lo loD
  set hi1 := min hi hiU
  have hloD (a : ℕ) : loD ≤ a ↔ 0 ≤ aD + bD * (a : ℤ) := by
    dsimp [loD]; by_cases h0 : 0 ≤ aD
    · rw [if_pos h0]; constructor <;> intro _ <;> nlinarith
    · rw [if_neg h0]
      have hbp : 0 < bD.toNat := by omega
      have hbn : (bD.toNat : ℤ) = bD := by omega
      have han : ((-aD + bD - 1).toNat : ℤ) = -aD + bD - 1 := by omega
      constructor
      · intro ha
        have h1 := Nat.mul_le_mul_right bD.toNat ha
        have h2 := Nat.div_add_mod (-aD + bD - 1).toNat bD.toNat
        have h3 := Nat.mod_lt (-aD + bD - 1).toNat hbp
        have h1z : ((((-aD + bD - 1).toNat / bD.toNat : ℕ) : ℤ) * (bD.toNat : ℤ)) ≤ (a : ℤ) * (bD.toNat : ℤ) := by
          exact_mod_cast h1
        have h2z : ((bD.toNat : ℤ) * (((-aD + bD - 1).toNat / bD.toNat : ℕ) : ℤ)) +
            (((-aD + bD - 1).toNat % bD.toNat : ℕ) : ℤ) = ((-aD + bD - 1).toNat : ℤ) := by
          exact_mod_cast h2
        have h3z : (((-aD + bD - 1).toNat % bD.toNat : ℕ) : ℤ) < (bD.toNat : ℤ) := by
          exact_mod_cast h3
        nlinarith
      · intro ha
        have h1 : (-aD + bD - 1).toNat < (a + 1) * bD.toNat := by zify; nlinarith
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hbp).mpr h1)
  have hhiU (a : ℕ) (ha : a < hi) : a < hiU ↔ 0 ≤ aU + bU * (a : ℤ) := by
    dsimp [hiU]; by_cases h0 : aU < 0
    · rw [if_pos h0]; constructor <;> intro _ <;> nlinarith
    · rw [if_neg h0]; by_cases hb0 : bU = 0
      · rw [if_pos hb0]; subst hb0; constructor <;> intro _ <;> omega
      · rw [if_neg hb0]
        have hbp : 0 < (-bU).toNat := by omega
        have hbn : ((-bU).toNat : ℤ) = -bU := by omega
        have han : (aU.toNat : ℤ) = aU := by omega
        constructor
        · intro hlt
          have hle : a ≤ aU.toNat / (-bU).toNat := Nat.lt_succ_iff.mp hlt
          have h1 := Nat.mul_le_mul_right (-bU).toNat hle
          have h2 := Nat.div_mul_le_self aU.toNat (-bU).toNat
          have h1z : (a : ℤ) * ((-bU).toNat : ℤ) ≤ ((aU.toNat / (-bU).toNat : ℕ) : ℤ) * ((-bU).toNat : ℤ) := by
            exact_mod_cast h1
          have h2z : ((aU.toNat / (-bU).toNat : ℕ) : ℤ) * ((-bU).toNat : ℤ) ≤ (aU.toNat : ℤ) := by
            exact_mod_cast h2
          nlinarith
        · intro hnn
          have hle : a * (-bU).toNat ≤ aU.toNat := by zify; nlinarith
          exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hbp).mpr hle)
  have hzero_out (a : ℕ) (ha : a ∈ Ico lo hi) (hout : a < lo1 ∨ hi1 ≤ a) :
      cumulative (aD + bD * (a : ℤ)) (aU + bU * (a : ℤ)) = 0 := by
    have ha1 := (mem_Ico.mp ha).1; have ha2 := (mem_Ico.mp ha).2
    unfold cumulative; rw [if_pos]; simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases hout with h1 | h2
    · left; have := (hloD a).not.mp (by omega); omega
    · right; have := (hhiU a ha2).not.mp (by omega); omega
  by_cases hemp : hi1 ≤ lo1
  · rw [if_pos hemp]; symm
    refine sum_eq_zero fun a ha => hzero_out a ha (by omega)
  · rw [if_neg hemp, kMinN_eq, kMaxN_eq, spv_add, spv_sumCumLinBlock, spv_sumCumLinBlock]
    set diff := aU - 3 * aD
    set slope := 3 * bD - bU
    set sw := if diff ≤ 0 then 0 else (diff + slope - 1).toNat / slope.toNat
    set mid := min hi1 (max lo1 sw)
    have hsw (a : ℕ) : sw ≤ a ↔ aU + bU * (a : ℤ) ≤ 3 * (aD + bD * (a : ℤ)) := by
      dsimp [sw, diff, slope]
      have hsl : 0 < 3 * bD - bU := by omega
      by_cases hd0 : aU - 3 * aD ≤ 0
      · rw [if_pos hd0]; constructor <;> intro _ <;> nlinarith
      · rw [if_neg hd0]
        have hsp : 0 < (3 * bD - bU).toNat := by omega
        have hsn : ((3 * bD - bU).toNat : ℤ) = 3 * bD - bU := by omega
        have hdn : ((aU - 3 * aD + (3 * bD - bU) - 1).toNat : ℤ) = aU - 3 * aD + (3 * bD - bU) - 1 := by omega
        constructor
        · intro ha
          have h1 := Nat.mul_le_mul_right (3 * bD - bU).toNat ha
          have h2 := Nat.div_add_mod (aU - 3 * aD + (3 * bD - bU) - 1).toNat (3 * bD - bU).toNat
          have h3 := Nat.mod_lt (aU - 3 * aD + (3 * bD - bU) - 1).toNat hsp
          have h1z : ((((aU - 3 * aD + (3 * bD - bU) - 1).toNat / (3 * bD - bU).toNat : ℕ) : ℤ) *
              ((3 * bD - bU).toNat : ℤ)) ≤ (a : ℤ) * ((3 * bD - bU).toNat : ℤ) := by
            exact_mod_cast h1
          have h2z : (((3 * bD - bU).toNat : ℤ) *
              (((aU - 3 * aD + (3 * bD - bU) - 1).toNat / (3 * bD - bU).toNat : ℕ) : ℤ)) +
              (((aU - 3 * aD + (3 * bD - bU) - 1).toNat % (3 * bD - bU).toNat : ℕ) : ℤ) =
              ((aU - 3 * aD + (3 * bD - bU) - 1).toNat : ℤ) := by
            exact_mod_cast h2
          have h3z : (((aU - 3 * aD + (3 * bD - bU) - 1).toNat % (3 * bD - bU).toNat : ℕ) : ℤ) <
              ((3 * bD - bU).toNat : ℤ) := by
            exact_mod_cast h3
          nlinarith
        · intro ha
          have h1 : (aU - 3 * aD + (3 * bD - bU) - 1).toNat < (a + 1) * (3 * bD - bU).toNat := by zify; nlinarith
          exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hsp).mpr h1)
    -- Split Ico lo hi = Ico lo lo1 + Ico lo1 mid + Ico mid hi1 + Ico hi1 hi!
    have hlo_le : lo ≤ lo1 := le_max_left _ _
    have hhi_le : hi1 ≤ hi := min_le_left _ _
    have hmid1 : lo1 ≤ mid := by omega
    have hmid2 : mid ≤ hi1 := min_le_left _ _
    rw [← sum_Ico_consecutive _ (by omega : lo ≤ hi1) hhi_le,
        ← sum_Ico_consecutive _ hlo_le (by omega : lo1 ≤ hi1)]
    have hzL : ∑ a ∈ Ico lo lo1, cumulative (aD + bD * (a : ℤ)) (aU + bU * (a : ℤ)) = 0 :=
      sum_eq_zero fun a ha => hzero_out a (mem_Ico.mpr ⟨(mem_Ico.mp ha).1, by have := (mem_Ico.mp ha).2; omega⟩)
        (Or.inl (mem_Ico.mp ha).2)
    have hzR : ∑ a ∈ Ico hi1 hi, cumulative (aD + bD * (a : ℤ)) (aU + bU * (a : ℤ)) = 0 :=
      sum_eq_zero fun a ha => hzero_out a (mem_Ico.mpr ⟨by have := (mem_Ico.mp ha).1; omega, (mem_Ico.mp ha).2⟩)
        (Or.inr (mem_Ico.mp ha).1)
    rw [hzL, hzR, zero_add, add_zero, ← sum_Ico_consecutive _ hmid1 hmid2]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun a ha => ?_
      obtain ⟨ha1, ha2⟩ := mem_Ico.mp ha
      have hDnn : 0 ≤ aD + bD * (a : ℤ) := (hloD a).mp (by omega)
      have hUnn : 0 ≤ aU + bU * (a : ℤ) := (hhiU a (by omega)).mp (by omega)
      have hlt : ¬ sw ≤ a := by omega
      have hv : min (aU + bU * (a : ℤ)) (3 * (aD + bD * (a : ℤ))) = 3 * aD + 3 * bD * (a : ℤ) := by
        have := (hsw a).not.mp hlt; rw [min_eq_right (by linarith)]; ring
      unfold cumulative
      simp only [show ¬ (aD + bD * (a : ℤ) < 0) by omega, show ¬ (aU + bU * (a : ℤ) < 0) by omega,
        Bool.false_or, decide_false, Bool.false_eq_true, ite_false, hv]
    · refine sum_congr rfl fun a ha => ?_
      obtain ⟨ha1, ha2⟩ := mem_Ico.mp ha
      have hDnn : 0 ≤ aD + bD * (a : ℤ) := (hloD a).mp (by omega)
      have hUnn : 0 ≤ aU + bU * (a : ℤ) := (hhiU a (by omega)).mp (by omega)
      have hge : sw ≤ a := by omega
      have hv : min (aU + bU * (a : ℤ)) (3 * (aD + bD * (a : ℤ))) = aU + bU * (a : ℤ) :=
        min_eq_left ((hsw a).mp hge)
      unfold cumulative
      simp only [show ¬ (aD + bD * (a : ℤ) < 0) by omega, show ¬ (aU + bU * (a : ℤ) < 0) by omega,
        Bool.false_or, decide_false, Bool.false_eq_true, ite_false, hv]

/-- `O(1)` sum of `kl1(q, a)` over `a ∈ Ico lo hi` for tail grades `q ∈ [9200, 10667]`. -/
def sumKl1SP (q lo hi : ℕ) : SP :=
  let qz : ℤ := q
  let t1 := sumCumLinZ (qz - 8000) 4 4667 0 lo hi
  let t2 := sumCumLinZ (qz - 9391) 4 494 0 lo hi
  let t3 := sumCumLinZ (qz - 9391) 4 493 (-1) lo hi
  let t4 := sumCumLinZ (qz - 8000) 4 (12666 - qz) (-1) lo hi
  let t5 := sumCumLinZ (qz - 8000) 3 (12666 - qz) (-4) lo hi
  let t6 := sumCumLinZ (qz - 8000) 3 4666 (-1) lo hi
  spSub (spAdd (spSub (spAdd (spSub t1 t2) t3) t4) t5) t6

theorem bound_le_active_sub_kl1 {q a : ℕ} (hq1 : 9200 ≤ q) (hq2 : q ≤ 10667)
    (ha1 : 1 ≤ a) (ha2 : 4 * a < 8000 + cap8000 q - q) :
    (bound8000 (cap8000 q) (⟨q, by omega⟩, ⟨a, by unfold cap8000 at ha2; simp only [show ¬ (q < 9200) by omega, ite_false] at ha2; omega⟩)
      (power8000 (⟨q, by omega⟩, ⟨a, by unfold cap8000 at ha2; simp only [show ¬ (q < 9200) by omega, ite_false] at ha2; omega⟩)) : ℤ) ≤
      activeFee8000 q a -
        (cumulative ((q : ℤ) - 8000 + 4 * a) 4667
         - cumulative ((q : ℤ) - 9391 + 4 * a) 494
         + cumulative ((q : ℤ) - 9391 + 4 * a) (493 - a)
         - cumulative ((q : ℤ) - 8000 + 4 * a) (12666 - q - a)
         + cumulative ((q : ℤ) - 8000 + 3 * a) (12666 - q - 4 * a)
         - cumulative ((q : ℤ) - 8000 + 3 * a) (4666 - a)) := by
  have hcap_le : cap8000 q ≤ 4434 := by unfold cap8000; simp only [show ¬ (q < 9200) by omega, ite_false]; omega
  have ha_lt : a < 1000 := by omega
  let i : BlockIndex8000 := (⟨q, by omega⟩, ⟨a, by omega⟩)
  change (bound8000 (cap8000 q) i (power8000 i) : ℤ) ≤ _
  have hF_eq : initialFlag8000 (cap8000 q) i = rowFlag8000 q a := initialFlag8000_eq i
  have hord : ¬ (initialFlag8000 (cap8000 q) i).order ≤ 0 := by rw [hF_eq]; unfold rowFlag8000; dsimp only; omega
  have hact_eq : oldCount (rowFlag8000 q a) = activeFee8000 q a := by
    unfold activeFee8000 activeRowFlag8000
    rw [← oldCount_eq]
    congr 1; unfold rowFlag8000; congr 1; omega
  -- Unfold bound8000 and use `kernelLower (residualFlag F power) ≤ lower`!
  unfold bound8000
  dsimp only
  rw [if_neg hord]
  have hmin_le : (min (oldCount (activeFlag8000 (cap8000 q) i))
      (oldCount (initialFlag8000 (cap8000 q) i) -
        max 0 (max (kernelLower (initialFlag8000 (cap8000 q) i))
          (kernelLower (residualFlag (initialFlag8000 (cap8000 q) i) (power8000 i)))))).toNat ≤
      oldCount (rowFlag8000 q a) - kernelLower (residualFlag (rowFlag8000 q a) (power8000 i)) := by
    rw [hF_eq]
    have hact_nn : 0 ≤ oldCount (activeFlag8000 (cap8000 q) i) := by
      change 0 ≤ oldCount (activeFlag8000 (cap8000 i.1.val) i)
      rw [activeFlag8000_eq, oldCount_eq]; exact active_nonneg8000 q a
    have h1 : kernelLower (residualFlag (rowFlag8000 q a) (power8000 i)) ≤
        max 0 (max (kernelLower (rowFlag8000 q a)) (kernelLower (residualFlag (rowFlag8000 q a) (power8000 i)))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 : min (oldCount (activeFlag8000 (cap8000 q) i))
        (oldCount (rowFlag8000 q a) -
          max 0 (max (kernelLower (rowFlag8000 q a)) (kernelLower (residualFlag (rowFlag8000 q a) (power8000 i))))) ≤
        oldCount (rowFlag8000 q a) - kernelLower (residualFlag (rowFlag8000 q a) (power8000 i)) := by
      exact (min_le_right _ _).trans (by omega)
    have hnonneg_rhs : 0 ≤ oldCount (rowFlag8000 q a) - kernelLower (residualFlag (rowFlag8000 q a) (power8000 i)) := by
      have hcols := K1_13_2_2_3.proof K1_13_2_2_2.proof
      have hrows := K1_13_2_2_4.proof K1_13_2_2_2.proof
      obtain ⟨f, hf⟩ := K1_13_2_2_5.proof (rowFlag8000 q a) (power8000 i)
      have hle_ker := LinearMap.finrank_le_finrank_of_injective (f := f) hf
      have hk1 := K1_13_2_2.lower_le_kernel (residualFlag (rowFlag8000 q a) (power8000 i))
        (hcols _) (hrows _)
      have hker_le := Submodule.finrank_le (LinearMap.ker (K1_13_2_2.flagContact (rowFlag8000 q a)))
      rw [K1_13_2_2.finrank_oldSpace] at hker_le
      have hFcol := hcols (rowFlag8000 q a)
      omega
    omega
  refine hmin_le.trans (le_of_eq ?_)
  rw [hact_eq]
  congr 1
  -- Expand kernelLower (residualFlag (rowFlag8000 q a) (power8000 i)) to the exact 6 cumulative terms!
  have hres : residualFlag (rowFlag8000 q a) (power8000 i) =
      ⟨(q : ℤ) - 8000 + 4 * a, 4667 - a, 4667, 1390, 12667 - q - a⟩ := by
    have hd : residualDegree8000 (cap8000 q) i = cap8000 q := by
      unfold residualDegree8000; dsimp [i]; omega
    have hp : (power8000 i) = (⟨8000 + cap8000 q - (q + 4 * a), 0, 0⟩ : Powers).expand := by
      unfold power8000; dsimp [i]; rw [hd, if_pos hq1]
      congr 2; omega
    unfold residualFlag rowFlag8000 K1_13_2.factorFlag
    rw [hp]
    dsimp [Powers.expand]
    simp [Fin.sum_univ_succ]
    congr 1 <;> omega
  rw [hres]
  unfold kernelLower
  have hcond_kl : (decide (((q : ℤ) - 8000 + 4 * a) < 0) || decide ((4667 : ℤ) < 0) || decide ((1390 : ℤ) < 0)) = false := by
    simp [show ¬ ((q : ℤ) - 8000 + 4 * a < 0) by omega]
  dsimp only
  rw [hcond_kl, if_neg Bool.false_ne_true]
  rw [oldCount_eq, targetCount_eq]
  unfold oldCountI targetCountI
  dsimp only
  have hbal' : (12667 - (q : ℤ) - a - 1) - (4667 - a) + ((q : ℤ) - 8000 + 4 * a) = 4 * (a : ℤ) - 1 := by ring
  have hbal_nn : ¬ (4 * (a : ℤ) - 1 < 0) := by omega
  have hrem' : min ((q : ℤ) - 8000 + 4 * a) ((4 * (a : ℤ) - 1) / 4) + 1 = (a : ℤ) := by omega
  rw [hbal', if_neg hbal_nn, hrem']
  simp only [← cappedCount_eq, ← cumulative_eq, cappedCount, show ¬ (1390 : ℤ) < 0 by decide, ite_false]
  have hmin_lo : min (4667 : ℤ) (4667 - a - 1) = 4666 - a := by omega
  rw [hmin_lo]
  have e1 : (q : ℤ) - 8000 + 4 * a - 1390 - 1 = (q : ℤ) - 9391 + 4 * a := by ring
  have e2 : (4667 : ℤ) - 3 * (1390 + 1) = 494 := by norm_num
  have e3 : (4666 : ℤ) - a - 3 * (1390 + 1) = 493 - a := by ring
  have e4 : (12667 : ℤ) - q - a - 1 = 12666 - q - a := by ring
  have e5 : (q : ℤ) - 8000 + 4 * a - a = (q : ℤ) - 8000 + 3 * a := by ring
  have e6 : (12667 : ℤ) - q - a - 1 - 3 * a = 12666 - q - 4 * a := by ring
  have e7 : (4667 : ℤ) - a - 1 = 4666 - a := by ring
  rw [e1, e2, e3, e6, e4, e5, e7]; ring

def a2Tail8000 (q : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add 7999 (capF q)) q) 4
def a1Tail8000 (q : ℕ) : ℕ :=
  kMinN (a2Tail8000 q) (cond (Nat.blt q 9665) (kMaxN 1 (Nat.div (Nat.mul (Nat.sub 9665 q) 3) 4)) 1)

def tailGradeSP (q : ℕ) : SP :=
  let d := capF q
  let aEnd := Nat.sub 12667 q
  let a1 := a1Tail8000 q
  let a2 := a2Tail8000 q
  -- `[0, a1) + [a1, a2)` both contribute `activeFee` ⇒ merge into ONE `activeRunNat8000 d (cappedSP d 4667) 0 a2`!
  -- Subtract `24 * sumKl1SP q a1 a2`, add `targetRunNat8000 q d a2 (aEnd - a2)`!
  spAdd (spSub (activeRunNat8000 d (cappedSP d 4667) 0 a2) (spScale 24 (sumKl1SP q a1 a2)))
        (targetRunNat8000 q d a2 (Nat.sub aEnd a2))

private def tailRemAll : SP := sumSP_rem tailGradeSP 9200 1468

private theorem tail_block_eq (lo len : ℕ) :
    spv (sumSP_rem tailGradeSP lo len) = Rescue739.Rem8.spv (Rescue739.Rem8.sumSP_rem Rescue739.Rem8.tailGradeSP lo len) :=
  congrArg spv (rescue_sum_go tailGradeSP lo len (0, 0))

private theorem tailRemAll_check : spv tailRemAll = 10179461230285488 := (tail_block_eq 9200 1468).trans Rescue739.Rem8.tailOK

theorem tail_sum_le8000 :
    (∑ i : BlockIndex8000, if 9200 ≤ i.1.val then debit8000 i else 0) ≤ 424144217928562 := by
  have h24 : 24 * (↑(∑ i : BlockIndex8000, if 9200 ≤ i.1.val then debit8000 i else 0) : ℤ) ≤
      spv tailRemAll := by
    have hsplit : (∑ i : BlockIndex8000, if 9200 ≤ i.1.val then debit8000 i else 0) =
        ∑ q ∈ Ico 9200 10668, ∑ a ∈ range (12667 - q), boundAt8000 q a :=
      sum_fin_prod_suffix (by decide : 9200 ≤ 10668) debit8000 boundAt8000 (fun q => 12667 - q)
        (fun q _ _ => by omega)
        (fun x y hx => by
          unfold debit8000 boundAt8000
          rw [if_neg (by unfold plateau8000; dsimp; omega), dif_pos ⟨x.isLt, y.isLt⟩])
        (fun q _ hq2 a ha1 ha2 => by
          unfold boundAt8000; rw [dif_pos ⟨hq2, ha2⟩]
          exact bound_eq_zero_of_ge (⟨q, hq2⟩, ⟨a, ha2⟩) (by dsimp; omega))
    rw [hsplit]
    unfold tailRemAll
    rw [spv_sumSP_rem, show 9200 + 1468 = 10668 by decide, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := mem_Ico.mp hq
    have hgc : gradeCap8000 q = capF q := by
      rw [capF_eq]; unfold gradeCap8000 cap8000; simp only [show ¬ (q < 9200) by omega, ite_false]; omega
    have hcap_bds : 2908 ≤ cap8000 q ∧ cap8000 q ≤ 4434 := by
      unfold cap8000; simp only [show ¬ (q < 9200) by omega, ite_false]; omega
    set a1 := a1Tail8000 q; set a2 := a2Tail8000 q
    have ha2_bds : 1 ≤ a2 ∧ a2 ≤ 808 ∧ a2 ≤ 12667 - q := by
      dsimp [a2]; unfold a2Tail8000; rw [capF_eq]; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]; omega
    have ha1_bds : 1 ≤ a1 ∧ a1 ≤ a2 := by
      dsimp [a1]; unfold a1Tail8000; rw [kMinN_eq]
      refine ⟨?_, min_le_left _ _⟩
      apply le_min ha2_bds.1
      by_cases hlt : q < 9665
      · rw [Nat.blt_eq.mpr hlt, Bool.cond_true, kMaxN_eq]; exact le_max_left _ _
      · rw [Bool.eq_false_iff.mpr (fun e => hlt (Nat.blt_eq.mp e)), Bool.cond_false]
    unfold tailGradeSP
    dsimp only
    simp only [Nat.sub_eq]
    rw [spv_add, spv_sub, spv_scale,
      show activeRunNat8000 (capF q) (cappedSP (capF q) 4667) 0 a2 =
          activeRunNat8000 (gradeCap8000 q) (cappedSP (gradeCap8000 q) 4667) 0 a2 by rw [hgc],
      show targetRunNat8000 q (capF q) a2 (12667 - q - a2) =
          targetRunNat8000 q (gradeCap8000 q) a2 (12667 - q - a2) by rw [hgc],
      spv_activeRunNat8000, spv_targetRunNat8000,
      ← activeRun8000_eq q 0 a2 (Or.inl (by omega)),
      ← targetRun8000_eq q a2 (12667 - q - a2) (by omega) (by omega)]
    rw [show ((24 : ℕ) : ℤ) = 24 from rfl, ← mul_sub, ← mul_add, Nat.cast_sum]
    apply mul_le_mul_of_nonneg_left _ (by decide : (0 : ℤ) ≤ 24)
    -- Rewrite spv (sumKl1SP q a1 a2) as sum over Ico a1 a2!
    have hkl : spv (sumKl1SP q a1 a2) = ∑ a ∈ Ico a1 a2,
        (cumulative ((q : ℤ) - 8000 + 4 * a) 4667
         - cumulative ((q : ℤ) - 9391 + 4 * a) 494
         + cumulative ((q : ℤ) - 9391 + 4 * a) (493 - a)
         - cumulative ((q : ℤ) - 8000 + 4 * a) (12666 - q - a)
         + cumulative ((q : ℤ) - 8000 + 3 * a) (12666 - q - 4 * a)
         - cumulative ((q : ℤ) - 8000 + 3 * a) (4666 - a)) := by
      unfold sumKl1SP
      dsimp only
      rw [spv_sub, spv_add, spv_sub, spv_add, spv_sub,
        spv_sumCumLinZ (by decide) (by decide),
        spv_sumCumLinZ (by decide) (by decide),
        spv_sumCumLinZ (by decide) (by decide),
        spv_sumCumLinZ (by decide) (by decide),
        spv_sumCumLinZ (by decide) (by decide),
        spv_sumCumLinZ (by decide) (by decide)]
      rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp only [zero_mul, add_zero, show ∀ x y : ℤ, x + -1 * y = x - y from fun _ _ => by ring,
        show ∀ x y : ℤ, x + -4 * y = x - 4 * y from fun _ _ => by ring]
    rw [hkl]
    -- Split LHS `range (12667 - q)` into `[0, a1) + [a1, a2) + [a2, 12667 - q)`
    -- and RHS `range a2` into `[0, a1) + [a1, a2)`!
    have hact_split : ∑ a ∈ range a2, activeFee8000 q (0 + a) =
        (∑ a ∈ Ico 0 a1, activeFee8000 q a) + (∑ a ∈ Ico a1 a2, activeFee8000 q a) := by
      simp only [Nat.zero_add]; rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le a1) ha1_bds.2]
    rw [hact_split, add_sub_assoc, ← sum_sub_distrib,
      range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le a2) ha2_bds.2.2,
      ← sum_Ico_consecutive _ (Nat.zero_le a1) ha1_bds.2]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · refine sum_le_sum fun a ha => ?_
      have ha2 := (mem_Ico.mp ha).2
      unfold boundAt8000; rw [dif_pos (by omega)]
      exact bound_le_active (⟨q, hq2⟩, ⟨a, by omega⟩)
    · refine sum_le_sum fun a ha => ?_
      obtain ⟨h1, h2⟩ := mem_Ico.mp ha
      have h4a : 4 * a < 8000 + cap8000 q - q := by
        dsimp [a2] at h2; unfold a2Tail8000 at h2; rw [capF_eq] at h2
        simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq] at h2; omega
      unfold boundAt8000; rw [dif_pos (by omega)]
      exact bound_le_active_sub_kl1 hq1 (by omega) (by omega) h4a
    · rw [sum_Ico_eq_sum_range]
      refine sum_le_sum fun a ha => ?_
      have ha' := mem_range.mp ha
      unfold boundAt8000; rw [dif_pos (by omega)]
      exact bound_le_target (⟨q, hq2⟩, ⟨a2 + a, by omega⟩)
  rw [tailRemAll_check] at h24
  omega

end Koala6978.Jet4.Row4Bank8000.Rem
