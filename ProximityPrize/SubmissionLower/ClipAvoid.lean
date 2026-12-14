import ProximityPrize.SubmissionLower.ClipFloor
import ProximityPrize.SubmissionLower.R6960RescueSourceReceipt2
-- Uses the helper bank argument of Mahmoud514 #789.

namespace AxisBound

-- Place the larger seed degree along the shorter side.
theorem balanced (a b x y s k : Nat) (hab : b ≤ a) (hxy : x ≤ y) (hs : s ≤ x + y) :
    (a + 1 - k*x) * (b + 1 - k*y) ≤
      (a + 1 - k*(s/2)) * (b + 1 - k*((s+1)/2)) := by
  let d := s/2
  let e := (s+1)/2
  let A := a+1-k*d
  let t := k*y-k*e
  let r := b+1-k*y
  have he : k*e ≤ k*y := Nat.mul_le_mul_left k (by unfold e; omega)
  have hd : k*d ≤ k*e := Nat.mul_le_mul_left k (by unfold d e; omega)
  have hh : k*d + k*e ≤ k*x + k*y := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left k (by unfold d e; omega)
  by_cases z : b + 1 ≤ k*y
  · rw [Nat.sub_eq_zero_of_le z, Nat.mul_zero]
    exact Nat.zero_le _
  have hr : r ≤ A := by unfold r A; omega
  have ht : r + t = b+1-k*e := by unfold r t; omega
  have ha : a+1-k*x ≤ A+t := by unfold A t; omega
  calc
    _ ≤ (A+t)*r := Nat.mul_le_mul_right r ha
    _ = A*r + t*r := Nat.add_mul _ _ _
    _ ≤ A*r + A*t := Nat.add_le_add_left (by rw [Nat.mul_comm t]; exact Nat.mul_le_mul_right t hr) _
    _ = A*(r+t) := (Nat.mul_add _ _ _).symm
    _ = _ := by rw [ht]
end AxisBound

namespace Research6966.HelperAvoidance.Clip82
open KoalaRect.Clip82
open Polynomial Finset Module
open K1_14 (Shape FX L Jet shapeSum triangle)
open K1_14_1 (CRTLift PoleData centerEval)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open KoalaRect (area rectEvaluated rectComplete rectDebit)
open HelperBankRank (cells)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
private theorem cells_mono (s:Shape) (h W k:ℕ) {a A b B L L':ℕ} (aa:a≤A) (bb:b≤B) (ll:L≤L') :
    cells s h W k A B L' ⊆cells s h W k a b L := by
  intro t ht
  have ax:=Nat.mul_le_mul_left k aa
  have bx:=Nat.mul_le_mul_left k bb
  have lx:=Nat.mul_le_mul_left k ll
  unfold cells at ht ⊢
  split at ht
  · rename_i room
    rw [ite_eq_left (by omega)]
    obtain ⟨pos,weight⟩:=mem_filter.mp ht
    apply mem_filter.mpr
    constructor
    · simp [PadeRank.positions] at pos ⊢;omega
    · exact weight.trans (Nat.sub_le_sub_left lx W)
  · simp at ht

private theorem tri_mono (U:ℕ) {a b:ℕ} (le:a≤b) (k:ℕ) : triSlots U b k≤triSlots U a k := by
  have less:=Nat.mul_le_mul_left k le
  unfold triSlots
  split
  · rename_i room
    rw [ite_eq_left (less.trans room)]
    unfold triangle
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul (by omega) (by omega)
  · exact Nat.zero_le _

private theorem width {h N:ℕ} {s:Shape} (nz:0<N) (wide:s.B*(131071-h)≤N) :
    K1_14_1.rawWidthCond h s (N-1) := by
  intro q hq j _
  rw [Nat.sub_add_cancel nz]
  exact (Nat.mul_le_mul_right _ hq).trans (wide.trans (Nat.le_add_right N j))

theorem seedDegree_le_axis_sum (F : Jet) :
    seedDegree F ≤ PadeNativeQuotient.axis F 0 + PadeNativeQuotient.axis F 1 := by
  unfold seedDegree PadeNativeQuotient.axis MvPolynomial.totalDegree
  refine Finset.sup_le fun e he => ?_
  have h0 : e 0 ≤ (K1_14_2_2_2_1.seedVariables F).degreeOf 0 :=
    (MvPolynomial.degreeOf_le_iff.mp le_rfl) e he
  have h1 : e 1 ≤ (K1_14_2_2_2_1.seedVariables F).degreeOf 1 :=
    (MvPolynomial.degreeOf_le_iff.mp le_rfl) e he
  have hsum : (e.sum fun _ k => k) = e 0 + e 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega
def slots (n v u k : ℕ) :=
  min (triSlots n u k) ((v+1-k*(u/2))*(v+1-k*((u+1)/2)))

private theorem square_le (v x y u k : ℕ) (hs : u ≤ x+y) :
    (v+1-k*x)*(v+1-k*y) ≤ (v+1-k*(u/2))*(v+1-k*((u+1)/2)) := by
  rcases Nat.le_total x y with h|h
  · exact AxisBound.balanced v v x y u k le_rfl h hs
  · rw [Nat.mul_comm (v+1-k*x)]
    exact AxisBound.balanced v v y x u k le_rfl h (by omega)

theorem clip_avoiding {h N:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (v:ℕ) {F:Jet}
    (M:HelperPhysicalModel.Model Crt F) (prime:Irreducible F) (slope:0<F.natDegree)
    (seeded:K1_14_2.UsesSeed F) (char:s.U<K1.p) {a b L0 nodes moment u:ℕ}
    (aCap:a≤jetDegree F) (bCap:b≤F.natDegree) (lCap:L0≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw)
    (uCap:u≤seedDegree F) (box:v≤s.U) (small:s.B<K1.p)
    (nz:0<N) (wide:s.B*(131071-h)≤N) (num:P1_7_1.nodeRows s≤nodes)
    (pole:P1_7_1.groupedPoleMoment s.B s.J≤moment)
    (positive:((v+1)*(v+1)-(v+v-s.U)*(v+v-s.U+1)/2)*nodes + h*(v+v+2)*moment +
      ∑ W∈range N,debitAt s h N W a b L0 (slots s.U v u) <
      ((v+1)*(v+1)-(v+v-s.U)*(v+v-s.U+1)/2)*shapeSum s (fun q j=>N+j-q*(131071-h))) :
    ∃ Q∈rectEvaluated Crt word s (N-1) (fun _=>v),¬F∣Q := by
  classical
  by_contra! common
  let U : Fin 2 → ℕ := fun _ => v
  have floor := KoalaRect.Clip82.rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word s (N-1) U
    (fun _ => box) small (width nz wide) num pole
  rw [Nat.sub_add_cancel nz, slice_card U s.U box box] at floor
  have cost (W:ℕ) (hw:W∈range N) : finrank FX (rectEvaluated Crt word s W U) ≤
      debitAt s h N W a b L0 (slots s.U v u) := by
    let k := power N h W
    have force : ∀ P∈rectComplete Crt word s W U,F^k∣centerEval P :=
      RectangularHelperShift.common_power hp (mem_range.mp hw) Crt word s U prime slope seeded char common
    have rank := HelperBankRank.bank_rank hp hl Crt word s U M prime.ne_zero force
    unfold debitAt slots
    have mm (x y z : ℕ) : x * min y z = min (x*y) (x*z) := by
      rcases Nat.le_total y z with h|h
      · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left x h)]
      · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left x h)]
    rw [mm]
    apply le_min
    · exact rank.2.trans (Nat.mul_le_mul (card_le_card (cells_mono s h W _ aCap bCap lCap)) (tri_mono _ uCap _))
    apply rank.1.trans
    apply Nat.mul_le_mul (card_le_card (cells_mono s h W _ aCap bCap lCap))
    split
    · rename_i hax
      have ha := hax 0
      have hb := hax 1
      dsimp only [U] at ha hb
      refine le_trans ?_ (square_le v _ _ u k (uCap.trans (seedDegree_le_axis_sum F)))
      dsimp only [area, U]
      exact Nat.mul_le_mul (by omega) (by omega)
    · exact Nat.zero_le _
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left (sum_le_sum cost) _))) positive
#print axioms clip_avoiding
end
end Research6966.HelperAvoidance.Clip82
