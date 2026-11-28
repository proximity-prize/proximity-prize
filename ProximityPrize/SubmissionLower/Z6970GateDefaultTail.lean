import ProximityPrize.SubmissionLower.Z6970GateRowReceipt
import ProximityPrize.SubmissionLower.Z6970GateTailArithmetic

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

namespace Gate6970Row
open Gate6966Cell

attribute [local irreducible] Gate6966Cell.cell

private theorem noClass {word r a : Nat} (hw : word % 256 = 0) :
    wordCV word r a = fallbackPair r a := by
  by_cases h : a = 0
  · simp [wordCV, fallbackPair, h]
  · simp [wordCV, fallbackPair, fallbackRounded, hw, h, Bool.cond_eq_ite]

private def baseOnly (G : Gt) (r : Nat) : Bool :=
  cellF (mkPr G r 0 0 0 0 4024 1679 500) 80 0 0 0 4024 1679 500

def baseTailOK (G : Gt) (lo n : Nat) : Bool :=
  (List.range n).all fun i => baseOnly G (lo+i+1)

private theorem rowAtLeast (G : Gt) {r s word : Nat}
    (classLimit : min (4024/G.lb) (min (1679/G.lj) (500/G.lt)) < r)
    (hrs : r ≤ s) (fallback : word % 256 = 0) (base : baseOnly G s = true)
    (h : rowOK G r 0 (4024,1679,500,0) = true) :
    rowOK G s word (4024,1679,500,0) = true := by
  simp only [rowOK, levelOKF_eq, levelOK, List.all_eq_true] at h ⊢
  intro a ha
  have hab : a < r := (Nat.lt_succ_iff.mp (List.mem_range.mp ha)).trans_lt classLimit
  have has : a < s := hab.trans_le hrs
  specialize h a ha
  simp only [Bool.cond_eq_ite, Nat.ble_eq, Nat.not_le.mpr hab, Nat.not_le.mpr has, if_false,
    noClass (show 0 % 256 = 0 by rfl), noClass fallback] at h ⊢
  by_cases az : a = 0
  · subst a
    rw [baseOnly, cellF_eq] at base
    simpa only [fallbackPair, if_pos (show (0 : Nat) = 0 by rfl), ite_true, Nat.zero_mul, Nat.sub_zero] using base
  · let P := mkPr G r a (fallbackPair r a).1 (fallbackPair r a).2 0 4024 1679 500
    let Q := mkPr G s a (fallbackPair s a).1 (fallbackPair s a).2 0 4024 1679 500
    exact cell_transfer P Q rfl rfl rfl rfl
      (fun _ _ _ _ _ _ => fallback_lhs (G:=G) (r:=r) (s:=s) (a:=a)
        (W:=0) (B0:=4024) (B1:=1679) (B2:=500) (Nat.pos_of_ne_zero az) hab hrs)
      80 0 0 0 (4024-a*G.lb) (1679-a*G.lj) (500-a*G.lt) h

open ExpandedGate6970.H2307Numeric (checked defaultRow)

def defaultTailOK (ws : List Nat) (lv : Lv) (lo n : Nat) : Bool :=
  (List.range n).all fun i =>
    let row := lv.getD (lo+i) defaultRow
    decide (row = defaultRow ∧ (ws.getD (lo+i) 0) % 256 = 0)

theorem defaultTail (G : Gt) (ws : List Nat) (lv : Lv) (lo n : Nat)
    (classLimit : min (4024/G.lb) (min (1679/G.lj) (500/G.lt)) < lo+1)
    (fallback : defaultTailOK ws lv lo n = true)
    (first : rowOK G (lo+1) 0 defaultRow = true)
    (base : baseTailOK G lo n = true)
    (mass : Gate6970Leading.sparseMass lv lo n = 0) : Receipt G ws lv lo n 0 := by
  refine ⟨?_, (Gate6970Leading.sparseMass_eq lv lo n).symm.trans mass⟩
  simp only [checked, List.all_eq_true]
  intro i hi
  have localOK : decide (lv.getD (lo+i) defaultRow = defaultRow ∧
      (ws.getD (lo+i) 0) % 256 = 0) = true := List.all_eq_true.mp fallback i hi
  obtain ⟨hrow, hword⟩ := of_decide_eq_true localOK
  rw [hrow]
  simp only [← wordCV_eq ws (lo+i)]
  exact rowAtLeast G classLimit (by omega) hword (List.all_eq_true.mp base i hi) first

end Gate6970Row
