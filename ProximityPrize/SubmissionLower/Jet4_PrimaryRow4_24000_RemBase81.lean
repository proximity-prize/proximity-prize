import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_Rank

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# `O(1)` `HEAD` + `TAIL` Remainder Rank Bound (`Jet4_PrimaryRow4_24000_Rem`)

Proves the exact non-plateau remainder rank bounds for the `m_p = 24000` tapered `Row 4` bank:
- `HEAD` (`q ∈ [0, 13920)`): `≤ 8,017,320,592,809,188,341` (`24 * head = 192,415,694,227,420,520,184`)
  via closed-form `acHead24000 q` (`activeRun` + `targetRun`).
- `TAIL` (`q ∈ [28800, 32160]`): `≤ 41,689,695,081,882,450` (`24 * tail = 1,000,552,681,965,178,800`)
  via closed-form 3-interval partition `[0, a1) ∪ [a1, a2) ∪ [a2, a_end)` using `activeRun`,
  `O(1)` `sumDenLin` for `kl1`, and `targetRun`.
-/

namespace Koala6978.Jet4.Row4Bank24000.Rem

open Finset
open K1_13_2 (denominator cumulative cappedCount Flag oldCount targetCount kernelLower residualFlag)
open K1_13_2_3 (Powers)
open Wide50EulerPrimary (cappedCountI oldCountI targetCountI kernelLowerI
  cumulative_eq cappedCount_eq oldCount_eq targetCount_eq)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators

/-! ## Part 4A: `activeRun` & `targetRun` Machinery (`HEAD` + `TAIL` Edges) -/

def rowFlag24000 (q a : ℕ) : Flag :=
  ⟨min q (cap24000 q), 13920 - (a : ℤ), 13920, 4320, 37920 - (q : ℤ) - (a : ℤ)⟩

def activeRowFlag24000 (q a : ℕ) : Flag :=
  { rowFlag24000 q a with upper := min 13920 (37919 - (a : ℤ)) }

theorem initialFlag24000_eq (i : BlockIndex24000) :
    initialFlag24000 (cap24000 i.1.val) i = rowFlag24000 i.1.val i.2.val := by
  unfold initialFlag24000 rawFlag24000 offset24000 residualDegree24000 rowFlag24000
  dsimp only
  congr 1 <;> (try push_cast) <;> omega

theorem activeFlag24000_eq (i : BlockIndex24000) :
    activeFlag24000 (cap24000 i.1.val) i = activeRowFlag24000 i.1.val i.2.val := by
  unfold activeFlag24000 rawFlag24000 offset24000 residualDegree24000 activeRowFlag24000 rowFlag24000
  dsimp only
  congr 1 <;> (try push_cast) <;> omega

def activeFee24000 (q a : ℕ) : ℤ := oldCountI (activeRowFlag24000 q a)
def targetFee24000 (q a : ℕ) : ℤ := targetCountI (rowFlag24000 q a)

theorem active_nonneg24000 (q a : ℕ) : 0 ≤ activeFee24000 q a := by
  rw [activeFee24000, ← oldCount_eq, ← K1_13_2_2_3.proof K1_13_2_2_2.proof]
  positivity

theorem target_nonneg24000 (q a : ℕ) : 0 ≤ targetFee24000 q a := by
  rw [targetFee24000, ← targetCount_eq, ← K1_13_2_2_4.proof K1_13_2_2_2.proof]
  positivity

theorem bound_eq_zero_of_ge (i : BlockIndex24000) (h : 37920 - i.1.val ≤ i.2.val) :
    bound24000 (cap24000 i.1.val) i (power24000 i) = 0 := by
  unfold bound24000
  have ho : (initialFlag24000 (cap24000 i.1.val) i).order ≤ 0 := by
    rw [initialFlag24000_eq]; unfold rowFlag24000; dsimp only; omega
  simp only [ho, ite_true]

theorem bound_le_active (i : BlockIndex24000) :
    (bound24000 (cap24000 i.1.val) i (power24000 i) : ℤ) ≤ activeFee24000 i.1.val i.2.val := by
  unfold bound24000
  dsimp only
  split
  · exact active_nonneg24000 i.1.val i.2.val
  · have h := active_nonneg24000 i.1.val i.2.val
    rw [activeFlag24000_eq, oldCount_eq]
    unfold activeFee24000 at h ⊢
    omega

theorem bound_le_target (i : BlockIndex24000) :
    (bound24000 (cap24000 i.1.val) i (power24000 i) : ℤ) ≤ targetFee24000 i.1.val i.2.val := by
  have ht := target_nonneg24000 i.1.val i.2.val
  unfold bound24000
  dsimp only
  split
  · exact ht
  · rw [initialFlag24000_eq]
    have hK : kernelLower (rowFlag24000 i.1.val i.2.val) =
        oldCount (rowFlag24000 i.1.val i.2.val) - targetFee24000 i.1.val i.2.val := by
      unfold kernelLower targetFee24000
      have hcond : (decide ((rowFlag24000 i.1.val i.2.val).degree < 0) ||
          decide ((rowFlag24000 i.1.val i.2.val).upper < 0) ||
          decide ((rowFlag24000 i.1.val i.2.val).cap < 0)) = false := by
        unfold rowFlag24000; dsimp only
        simp
      rw [hcond, ite_eq_right Bool.false_ne_true, targetCount_eq]
    rw [hK]
    omega

def cumLead24000 (d u : ℤ) : ℤ :=
  if d < 0 then 0 else TaperMoments.cumPrefix d.toNat u.toNat

theorem prefix_step24000 (d u : ℤ) :
    cumLead24000 d (u + 1) - cumLead24000 d u = 24 * cumulative d u := by
  by_cases hd : d < 0
  · simp [cumLead24000, cumulative, hd]
  by_cases hu : u < 0
  · have hx : (u + 1).toNat = 0 := by omega
    have hy : u.toNat = 0 := by omega
    simp [cumLead24000, hd, hx, hy, cumulative, hu]
  · have hx : (u + 1).toNat = u.toNat + 1 := by omega
    have hdc : (d.toNat : ℤ) = d := by omega
    have huc : (u.toNat : ℤ) = u := by omega
    simp only [cumLead24000, hd, ite_false, hx, TaperMoments.cumPrefix_succ, hdc, huc, add_sub_cancel_left]

theorem prefix_range24000 (d u : ℤ) (n : ℕ) :
    24 * (∑ a ∈ range n, cumulative d (u - (a : ℤ))) =
      cumLead24000 d (u + 1) - cumLead24000 d (u + 1 - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, ← prefix_step24000]
    push_cast; ring_nf

def cappedPrefix24000 (d u : ℤ) : ℤ := cumLead24000 d u - cumLead24000 (d - 4321) (u - 12963)

theorem capped_prefix_range24000 (d u : ℤ) (n : ℕ) :
    24 * (∑ a ∈ range n, cappedCountI d (u - (a : ℤ)) 4320) =
      cappedPrefix24000 d (u + 1) - cappedPrefix24000 d (u + 1 - n) := by
  simp only [← cappedCount_eq, cappedCount, show ¬ (4320 : ℤ) < 0 by decide, ite_false]
  rw [sum_sub_distrib, mul_sub, prefix_range24000]
  have h (a : ℕ) : u - (a : ℤ) - 3 * (4320 + 1) = u - 12963 - a := by ring
  simp_rw [h]
  rw [show d - 4320 - 1 = d - 4321 by ring, prefix_range24000]
  unfold cappedPrefix24000; ring_nf

def cappedWindow24000 (d u : ℤ) (n : ℕ) : ℤ :=
  cappedPrefix24000 d (u + 1) - cappedPrefix24000 d (u + 1 - n)

def targetWindow24000 (d u : ℤ) (n : ℕ) : ℤ :=
  cumLead24000 d (u + 1) - cumLead24000 d (u + 1 - n)

def activeRun24000 (q lo n : ℕ) : ℤ :=
  let d : ℤ := (min q (cap24000 q) : ℕ)
  let u := if lo < 24000 then 24 * n * cappedCountI d 13920 4320
    else cappedWindow24000 d (37919 - (lo : ℤ)) n
  u - cappedWindow24000 d (13919 - (lo : ℤ)) n

def targetRun24000 (q lo n : ℕ) : ℤ :=
  let d : ℤ := (min q (cap24000 q) : ℕ)
  let bal := 23999 - (q : ℤ) + d
  if bal < 0 then 0 else
    let rem := min d (bal / 4) + 1
    let u := 37919 - (q : ℤ) - (lo : ℤ)
    let v := 13919 - (lo : ℤ)
    targetWindow24000 d u n - targetWindow24000 (d - rem) (u - 3 * rem) n -
      targetWindow24000 d v n + targetWindow24000 (d - rem) v n

theorem activeRun24000_eq (q lo n : ℕ) (h : lo + n ≤ 24000 ∨ 24000 ≤ lo) :
    24 * (∑ a ∈ range n, activeFee24000 q (lo + a)) = activeRun24000 q lo n := by
  let d : ℤ := (min q (cap24000 q) : ℕ)
  have hrow (a : ℕ) :
      activeFee24000 q (lo + a) = cappedCountI d (min 13920 (37919 - (lo : ℤ) - (a : ℤ))) 4320 -
        cappedCountI d (13919 - (lo : ℤ) - (a : ℤ)) 4320 := by
    unfold activeFee24000 oldCountI activeRowFlag24000 rowFlag24000
    dsimp only
    have hd : min (q : ℤ) (cap24000 q : ℤ) = d := by dsimp [d]; omega
    have hU : (37919 : ℤ) - ((lo + a : ℕ) : ℤ) = 37919 - (lo : ℤ) - (a : ℤ) := by push_cast; ring
    have hL : (13920 : ℤ) - ((lo + a : ℕ) : ℤ) - 1 = 13919 - (lo : ℤ) - (a : ℤ) := by push_cast; ring
    rw [hd, hU, hL, min_eq_right (by omega : (13919 : ℤ) - lo - a ≤ min (13920 : ℤ) (37919 - lo - a))]
  simp_rw [hrow]
  unfold activeRun24000 cappedWindow24000
  dsimp only
  rw [sum_sub_distrib, mul_sub, capped_prefix_range24000]
  by_cases hx : lo < 24000
  · simp only [hx, ite_true]
    have hle : lo + n ≤ 24000 := by omega
    have hconst (a : ℕ) (ha : a ∈ range n) :
        min (13920 : ℤ) (37919 - (lo : ℤ) - (a : ℤ)) = 13920 := by
      have := mem_range.mp ha; omega
    have hsum : ∑ a ∈ range n, cappedCountI d (min 13920 (37919 - (lo : ℤ) - (a : ℤ))) 4320 =
        n * cappedCountI d 13920 4320 := by
      rw [sum_congr rfl fun a ha => by rw [hconst a ha], sum_const, card_range, nsmul_eq_mul]
    rw [hsum]; ring
  · simp only [hx, ite_false]
    have hvar (a : ℕ) : min (13920 : ℤ) (37919 - (lo : ℤ) - (a : ℤ)) = 37919 - (lo : ℤ) - (a : ℤ) := by omega
    simp_rw [hvar, capped_prefix_range24000]; rfl

theorem targetRun24000_eq (q lo n : ℕ) (_hord : lo + n ≤ 37920 - q) (_hq : q ≤ 32160) :
    24 * (∑ a ∈ range n, targetFee24000 q (lo + a)) = targetRun24000 q lo n := by
  let d : ℤ := (min q (cap24000 q) : ℕ)
  have hd_nn : 0 ≤ d := Int.natCast_nonneg _
  let bal := 23999 - (q : ℤ) + d
  have hrow (a : ℕ) (ha : a ∈ range n) :
      targetFee24000 q (lo + a) =
        if bal < 0 then 0 else
          let rem := min d (bal / 4) + 1
          cumulative d (37919 - (q : ℤ) - (lo : ℤ) - (a : ℤ)) -
            cumulative (d - rem) (37919 - (q : ℤ) - (lo : ℤ) - 3 * rem - (a : ℤ)) -
            cumulative d (13919 - (lo : ℤ) - (a : ℤ)) +
            cumulative (d - rem) (13919 - (lo : ℤ) - (a : ℤ)) := by
    have ha' := mem_range.mp ha
    unfold targetFee24000 targetCountI rowFlag24000
    dsimp only
    have hd : min (q : ℤ) (cap24000 q : ℤ) = d := by dsimp [d]; omega
    rw [hd]
    have hbal : (37920 - (q : ℤ) - ((lo + a : ℕ) : ℤ) - 1) - (13920 - ((lo + a : ℕ) : ℤ)) + d = bal := by
      dsimp [bal]; ring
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
  unfold targetRun24000 targetWindow24000
  dsimp only
  change 24 * (∑ a ∈ range n, if bal < 0 then 0 else _) = if bal < 0 then 0 else _
  by_cases hb : bal < 0
  · simp [hb]
  · simp only [hb, ite_false]
    simp_rw [sum_add_distrib, sum_sub_distrib, mul_add, mul_sub, prefix_range24000]
    ring

/-! ### Fast Pure-`Nat` (`SP`) Evaluators for `activeRun24000` & `targetRun24000` -/

def cumLeadNatZ (d a b : ℕ) : SP :=
  cond (Nat.ble b a) (cumPrefixSP d (Nat.sub a b)) (0, 0)

theorem spv_cumLeadNatZ (d a b : ℕ) :
    spv (cumLeadNatZ d a b) = cumLead24000 (d : ℤ) ((a : ℤ) - (b : ℤ)) := by
  unfold cumLeadNatZ cumLead24000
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

def cappedPrefixNatZ24000 (d a b : ℕ) : SP :=
  cond (Nat.ble 4321 d)
    (spSub (cumLeadNatZ d a b) (cumLeadNatZ (Nat.sub d 4321) a (Nat.add b 12963)))
    (cumLeadNatZ d a b)

theorem spv_cappedPrefixNatZ24000 (d a b : ℕ) :
    spv (cappedPrefixNatZ24000 d a b) = cappedPrefix24000 (d : ℤ) ((a : ℤ) - (b : ℤ)) := by
  unfold cappedPrefixNatZ24000 cappedPrefix24000
  by_cases hd : 4321 ≤ d
  · rw [Nat.ble_eq_true_of_le hd, Bool.cond_true, spv_sub, spv_cumLeadNatZ, spv_cumLeadNatZ]
    have ed : ((Nat.sub d 4321 : ℕ) : ℤ) = (d : ℤ) - 4321 := by simp only [Nat.sub_eq]; omega
    have eu : (a : ℤ) - ((Nat.add b 12963 : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) - 12963 := by
      simp only [Nat.add_eq]; push_cast; ring
    rw [ed, eu]
  · have hb : Nat.ble 4321 d = false := Bool.eq_false_iff.mpr fun e => hd (Nat.le_of_ble_eq_true e)
    rw [hb, Bool.cond_false, spv_cumLeadNatZ]
    have h0 : cumLead24000 ((d : ℤ) - 4321) ((a : ℤ) - (b : ℤ) - 12963) = 0 := by
      unfold cumLead24000; simp [show (d : ℤ) - 4321 < 0 by omega]
    rw [h0, sub_zero]

def cappedWindowNatZ24000 (d a b n : ℕ) : SP :=
  spSub (cappedPrefixNatZ24000 d (Nat.add a 1) b) (cappedPrefixNatZ24000 d (Nat.add a 1) (Nat.add b n))

theorem spv_cappedWindowNatZ24000 (d a b n : ℕ) :
    spv (cappedWindowNatZ24000 d a b n) = cappedWindow24000 (d : ℤ) ((a : ℤ) - (b : ℤ)) n := by
  unfold cappedWindowNatZ24000 cappedWindow24000
  rw [spv_sub, spv_cappedPrefixNatZ24000, spv_cappedPrefixNatZ24000]
  have e1 : ((Nat.add a 1 : ℕ) : ℤ) - (b : ℤ) = (a : ℤ) - (b : ℤ) + 1 := by simp only [Nat.add_eq]; push_cast; ring
  have e2 : ((Nat.add a 1 : ℕ) : ℤ) - ((Nat.add b n : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) + 1 - n := by
    simp only [Nat.add_eq]; push_cast; ring
  rw [e1, e2]

def targetWindowNatZ24000 (d a b n : ℕ) : SP :=
  spSub (cumLeadNatZ d (Nat.add a 1) b) (cumLeadNatZ d (Nat.add a 1) (Nat.add b n))

theorem spv_targetWindowNatZ24000 (d a b n : ℕ) :
    spv (targetWindowNatZ24000 d a b n) = targetWindow24000 (d : ℤ) ((a : ℤ) - (b : ℤ)) n := by
  unfold targetWindowNatZ24000 targetWindow24000
  rw [spv_sub, spv_cumLeadNatZ, spv_cumLeadNatZ]
  have e1 : ((Nat.add a 1 : ℕ) : ℤ) - (b : ℤ) = (a : ℤ) - (b : ℤ) + 1 := by simp only [Nat.add_eq]; push_cast; ring
  have e2 : ((Nat.add a 1 : ℕ) : ℤ) - ((Nat.add b n : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) + 1 - n := by
    simp only [Nat.add_eq]; push_cast; ring
  rw [e1, e2]

def activeRunNat24000 (d : ℕ) (oldHi : SP) (lo n : ℕ) : SP :=
  spSub
    (cond (Nat.blt lo 24000) (spScale (Nat.mul 24 n) oldHi) (cappedWindowNatZ24000 d 37919 lo n))
    (cappedWindowNatZ24000 d 13919 lo n)

theorem spv_activeRunNat24000 (q lo n : ℕ) :
    spv (activeRunNat24000 (gradeCap24000 q) (cappedSP (gradeCap24000 q) 13920) lo n) =
      activeRun24000 q lo n := by
  unfold activeRunNat24000 activeRun24000 gradeCap24000
  dsimp only
  rw [spv_sub, spv_cappedWindowNatZ24000]
  congr 1
  by_cases h : lo < 24000
  · rw [Nat.blt_eq.mpr h, Bool.cond_true, spv_scale, spv_cappedSP, ← cappedCount_eq]
    simp only [h, ite_true, Nat.mul_eq]; push_cast; ring
  · have hb : Nat.blt lo 24000 = false := Bool.eq_false_iff.mpr fun e => h (Nat.blt_eq.mp e)
    rw [hb, Bool.cond_false, spv_cappedWindowNatZ24000]
    simp only [h, ite_false, Nat.cast_ofNat]

def targetRunNatR24000 (q d lo n rem : ℕ) : SP :=
  let ql := Nat.add q lo
  cond (Nat.ble rem d)
    (spAdd (spSub (spSub (targetWindowNatZ24000 d 37919 ql n)
        (targetWindowNatZ24000 (Nat.sub d rem) 37919 (Nat.add ql (Nat.mul 3 rem)) n))
      (targetWindowNatZ24000 d 13919 lo n))
      (targetWindowNatZ24000 (Nat.sub d rem) 13919 lo n))
    (spSub (targetWindowNatZ24000 d 37919 ql n) (targetWindowNatZ24000 d 13919 lo n))

def targetRunNat24000 (q d lo n : ℕ) : SP :=
  cond (Nat.blt (Nat.add 23999 d) q) (0, 0)
    (targetRunNatR24000 q d lo n (Nat.add (kMinN d (Nat.div (Nat.sub (Nat.add 23999 d) q) 4)) 1))

theorem spv_targetRunNat24000 (q lo n : ℕ) :
    spv (targetRunNat24000 q (gradeCap24000 q) lo n) = targetRun24000 q lo n := by
  unfold targetRunNat24000 targetRun24000 gradeCap24000
  dsimp only
  set d := min q (cap24000 q)
  by_cases hlt : 23999 + d < q
  · have hblt : Nat.blt (Nat.add 23999 d) q = true := Nat.blt_eq.mpr hlt
    rw [hblt, Bool.cond_true, ite_eq_left (by omega)]; rfl
  · have hb : Nat.blt (Nat.add 23999 d) q = false := Bool.eq_false_iff.mpr fun e => hlt (Nat.blt_eq.mp e)
    rw [hb, Bool.cond_false, ite_eq_right (by omega)]
    set rem : ℕ := Nat.add (kMinN d (Nat.div (Nat.sub (Nat.add 23999 d) q) 4)) 1
    have hrem : min (d : ℤ) ((23999 - (q : ℤ) + (d : ℤ)) / 4) + 1 = (rem : ℤ) := by
      dsimp only [rem]; rw [kMinN_eq]
      have hdiv : (23999 - (q : ℤ) + (d : ℤ)) / 4 = (((23999 + d - q) / 4 : ℕ) : ℤ) := by omega
      change min (d : ℤ) ((23999 - (q : ℤ) + (d : ℤ)) / 4) + 1 = ((min d ((23999 + d - q) / 4) + 1 : ℕ) : ℤ)
      rw [hdiv]; omega
    rw [hrem]
    unfold targetRunNatR24000
    dsimp only
    have e1 : (37919 : ℤ) - ((Nat.add q lo : ℕ) : ℤ) = 37919 - (q : ℤ) - (lo : ℤ) := by
      simp only [Nat.add_eq]; push_cast; ring
    have e2 : (37919 : ℤ) - ((Nat.add (Nat.add q lo) (Nat.mul 3 rem) : ℕ) : ℤ) =
        37919 - (q : ℤ) - (lo : ℤ) - 3 * (rem : ℤ) := by
      simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
    by_cases hrd : rem ≤ d
    · rw [Nat.ble_eq_true_of_le hrd, Bool.cond_true, spv_add, spv_sub, spv_sub,
        spv_targetWindowNatZ24000, spv_targetWindowNatZ24000, spv_targetWindowNatZ24000, spv_targetWindowNatZ24000]
      simp only [Nat.cast_ofNat]
      have ed : ((Nat.sub d rem : ℕ) : ℤ) = (d : ℤ) - (rem : ℤ) := by simp only [Nat.sub_eq]; omega
      rw [ed, e1, e2]
    · have hbr : Nat.ble rem d = false := Bool.eq_false_iff.mpr fun e => hrd (Nat.le_of_ble_eq_true e)
      rw [hbr, Bool.cond_false, spv_sub, spv_targetWindowNatZ24000, spv_targetWindowNatZ24000]
      simp only [Nat.cast_ofNat]
      rw [e1]
      have hz1 : targetWindow24000 ((d : ℤ) - (rem : ℤ)) (37919 - (q : ℤ) - (lo : ℤ) - 3 * (rem : ℤ)) n = 0 := by
        unfold targetWindow24000 cumLead24000; simp [show (d : ℤ) - (rem : ℤ) < 0 by omega]
      have hz2 : targetWindow24000 ((d : ℤ) - (rem : ℤ)) (13919 - (lo : ℤ)) n = 0 := by
        unfold targetWindow24000 cumLead24000; simp [show (d : ℤ) - (rem : ℤ) < 0 by omega]
      rw [hz1, hz2]; ring

/-! ## Part 4B: `HEAD` Closed-Form Bound (`q ∈ [0, 13920)`) -/

def acHead24000 (q : ℕ) : ℕ :=
  let aEnd := Nat.sub 37920 q
  let raw :=
    cond (Nat.blt q 4321) 0
      (cond (Nat.blt q 4980) (Nat.sub 20640 (Nat.div (Nat.mul (Nat.sub q 4321) 109) 50))
        (cond (Nat.blt q 5600) (Nat.sub 19200 (Nat.div (Nat.mul (Nat.sub q 4980) 5) 4))
          (cond (Nat.blt q 11500) (Nat.sub 24004 q)
            (Nat.add (Nat.sub 24004 q) (Nat.div (Nat.mul (Nat.sub q 11500) 3) 100)))))
  kMinN raw (kMinN 24000 aEnd)

theorem acHead24000_bounds (q : ℕ) : acHead24000 q ≤ 24000 ∧ acHead24000 q ≤ 37920 - q := by
  unfold acHead24000
  rw [kMinN_eq, kMinN_eq]
  exact ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

def headGradeSP (q : ℕ) : SP :=
  let ac := acHead24000 q
  let aEnd := Nat.sub 37920 q
  let act := cond (Nat.beq ac 0) (0, 0) (activeRunNat24000 q (cappedSP q 13920) 0 ac)
  spAdd act (targetRunNat24000 q q ac (Nat.sub aEnd ac))

def sumSP_rem (f : ℕ → SP) (lo len : ℕ) : SP :=
  let rec go (q rem : ℕ) (acc : SP) : SP :=
    match rem with
    | 0 => acc
    | rem1 + 1 => go (Nat.add q 1) rem1 (spAdd acc (f q))
  go lo len (0, 0)

theorem spv_sumSP_rem_go (f : ℕ → SP) (q len : ℕ) (acc : SP) :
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

def headRemAll : SP := sumSP_rem headGradeSP 0 13920


end Koala6978.Jet4.Row4Bank24000.Rem
