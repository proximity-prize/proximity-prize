import ProximityPrize.SubmissionLower.Layer89Force
import ProximityPrize.SubmissionLower.Oct86Cover
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
open Oct86 Research6966
open K1_14 (triangle L shapeSum)
open K1_14_1 (PoleData CRTLift centerEval evaluated)
open Research6966.HelperBankRank (cells)
open KoalaRect (rectEvaluated rectComplete)
open Module
open HelperAvoidance (debitAt triSlots power)
open HelperWindowIntervals (bound cutoff slotLimit)
open HelperWindowPrefix (volume)
open Research6969.PhysicalWindow (Request agreement Cover covered)
open scoped Polynomial

def Tail (b:Request) : Prop:= 0<b.slope ∨ b.shape.B < b.shape.J*b.jet ∨ b.shape.U<b.shape.J*b.seed

instance (b:Request):Decidable (Tail b):=by unfold Tail;infer_instance
theorem positive (b:Request) (x y:ℕ) {lo hi h:ℕ} (hh:0<h) (low:lo≤h) (high:h≤hi)
    (narrow:b.shape.J<131071-hi) (extend:Tail b) (checked:Check b x y lo hi) :
    Margin b x y h := by
  apply HelperWindowIntervals.positive b.shape agreement b.reserve lo hi h b.jet b.slope b.weight
    (b.limit b.shape.U) _ _ b.bank.nodeRows b.bank.poleMoment _ hh low high narrow _ checked
  intro k hk
  rcases HelperWindowIntervals.triangle_tail b.shape b.jet b.shape.U b.seed k hk with h | h | h
  · left
    unfold triSlots at h
    split at h
    · unfold triangle at h
      have m := Nat.mul_le_mul (Nat.le_add_left 1 (b.shape.U - k*b.seed))
        (Nat.le_add_left 2 (b.shape.U - k*b.seed))
      omega
    · rename_i hn
      simp [short,hn]
  · exact Or.inr (Or.inl h)
  · have hh:b.shape.J < k:=by simpa using h
    rcases extend with slope|bnd|u
    · exact Or.inr (Or.inr (h.trans_le (Nat.mul_le_mul_left k slope)))
    · exact Or.inr (Or.inl (bnd.trans_le (Nat.mul_le_mul_right _ hh.le)))
    · have bad:=u.trans_le (Nat.mul_le_mul_right _ hh.le)
      left
      simp [short,bad.not_ge]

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

private theorem width {h N:ℕ} {s:Shape} (nz:0<N) (wide:s.B*(131071-h)≤N) :
    K1_14_1.rawWidthCond h s (N-1) := by
  intro q hq j _
  rw [Nat.sub_add_cancel nz]
  exact (Nat.mul_le_mul_right _ hq).trans (wide.trans (Nat.le_add_right N j))

theorem contradiction (b:Request) (x y:ℕ) (xy:x≤y) (yu:y≤b.shape.U)
    {h:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {F:Jet} (fn:F≠0)
    (htot:b.seed≤seedDegree F) (aCap:b.jet≤jetDegree F) (bCap:b.slope≤F.natDegree)
    (lCap:b.weight≤(131071-h-1)*jetDegree F)
    (small:b.shape.B<K1.p) (nz:0<b.top h) (wide:b.shape.B*(131071-h)≤b.top h)
    (num:P1_7_1.nodeRows b.shape≤b.bank.nodeRows)
    (pole:P1_7_1.groupedPoleMoment b.shape.B b.shape.J≤b.bank.poleMoment)
    (pos:Margin b x y h)
    (force:∀ i W,W<b.top h→∀ P∈rectComplete Crt word b.shape W (byAxis i x y),
      F^(power (b.top h) h W)∣centerEval P) : False := by
  obtain ⟨i,p,q,hpq,hlarge,haxes⟩ :=
    orient b.seed (PadeNativeQuotient.axis F) (htot.trans (seedDegree_le_axis_sum F))
  have box : ∀ z, byAxis i x y z ≤ b.shape.U := by
    intro z; unfold byAxis; split <;> omega
  have floor := rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word b.shape (b.top h-1)
    (byAxis i x y) box small (width nz wide) num pole
  rw [Nat.sub_add_cancel nz, area_axis, debit_axis] at floor
  have cost (W:ℕ) (hw:W∈range (b.top h)) :
      finrank FX (rectEvaluated Crt word b.shape W (byAxis i x y)) ≤
      debitAt b.shape h (b.top h) W b.jet b.slope b.weight (short b.shape.U x y b.seed) := by
    have rank := Layer89.bank_rank hp hl Crt word b.shape (byAxis i x y) fn htot haxes
      (force i W (mem_range.mp hw))
    exact rank.trans (Nat.mul_le_mul (card_le_card (cells_mono b.shape h W _ aCap bCap lCap))
      (slots_le _ _ _ _ _ _ _ _ xy hpq hlarge))
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left (sum_le_sum cost) _))) pos


end Layer89
end
