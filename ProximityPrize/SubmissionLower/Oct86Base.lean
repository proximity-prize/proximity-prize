import ProximityPrize.SubmissionLower.Oct86Slots
import ProximityPrize.SubmissionLower.Z6969Pack0558

set_option maxRecDepth 24000
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Oct86
open Finset Polynomial Module
open K1_14 (Shape FX L Jet shapeSum triangle)
open K1_14_1 (CRTLift PoleData centerEval evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open KoalaRect (rectEvaluated rectComplete)
open Research6966
open HelperBankRank (cells)
open HelperAvoidance (debitAt triSlots power)
open HelperWindowIntervals (bound cutoff slotLimit)
open HelperWindowPrefix (volume)
open Research6969.PhysicalWindow (Request agreement Cover covered)
open scoped Polynomial

def Check (b:Request) (x y lo hi:ℕ) : Prop :=
  area3 b.shape.U x y * b.bank.nodeRows + hi*(x+y+2)*b.bank.poleMoment +
    bound b.shape agreement b.reserve lo hi b.jet b.slope b.weight (b.limit b.shape.U)
      (short b.shape.U x y b.seed) <
  area3 b.shape.U x y * volume (b.top hi) b.shape.B b.shape.J (131071-lo)

instance (b : Request) (x y lo hi : ℕ) : Decidable (Check b x y lo hi) := by
  unfold Check
  infer_instance

def Margin (b:Request) (x y h:ℕ) : Prop :=
  area3 b.shape.U x y * b.bank.nodeRows + h*(x+y+2)*b.bank.poleMoment +
    (∑ W∈range (b.top h),debitAt b.shape h (b.top h) W b.jet b.slope b.weight
        (short b.shape.U x y b.seed)) <
    area3 b.shape.U x y * shapeSum b.shape (fun q j => b.top h+j-q*(131071-h))

theorem positive (b:Request) (x y:ℕ) {lo hi h:ℕ} (hh:0<h) (low:lo≤h) (high:h≤hi)
    (narrow:b.shape.J<131071-hi) (slope:0<b.slope) (checked:Check b x y lo hi) :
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
  · exact Or.inr (Or.inr (h.trans_le (Nat.mul_le_mul_left k slope)))

noncomputable section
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

private theorem width {h N:ℕ} {s:Shape} (nz:0<N) (wide:s.B*(131071-h)≤N) :
    K1_14_1.rawWidthCond h s (N-1) := by
  intro q hq j _
  rw [Nat.sub_add_cancel nz]
  exact (Nat.mul_le_mul_right _ hq).trans (wide.trans (Nat.le_add_right N j))

theorem contradiction (b:Request) (x y:ℕ) (xy:x≤y) (yu:y≤b.shape.U)
    {h:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {F:Jet} (M:HelperPhysicalModel.Model Crt F) (fn:F≠0)
    (htot:b.seed≤seedDegree F) (aCap:b.jet≤jetDegree F) (bCap:b.slope≤F.natDegree)
    (lCap:b.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw)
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
    have rank := bank_rank hp hl Crt word b.shape (byAxis i x y) M fn htot haxes
      (force i W (mem_range.mp hw))
    exact rank.trans (Nat.mul_le_mul (card_le_card (cells_mono b.shape h W _ aCap bCap lCap))
      (slots_le _ _ _ _ _ _ _ _ xy hpq hlarge))
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left (sum_le_sum cost) _))) pos

theorem avoiding (row:Request) (x y first last:ℕ) (ends:List ℕ)
    (xy:x≤y) (yu:y≤row.shape.U) (cert:Cover (Check row x y) last first ends)
    (rank:P3_7_1.BankOK row.bank) (narrow:row.shape.J<131071-last)
    (seedChar:row.shape.U<K1.p) (push:2*row.reserve≤row.shape.B)
    (wide:Lower6960.HelperSource.WidthGuard row.bank 179497 first row.reserve)
    (slp:0<row.slope) {h:ℕ} (lo:first≤h) (hi:h≤last) (hp:0<h) (hl:h≤131070)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L) {G:Jet} (M:HelperPhysicalModel.Model Crt G)
    (irr:Irreducible G) (sl:0<G.natDegree) (us:UsesSeed G) (jd:row.jet≤jetDegree G)
    (sd:row.slope≤G.natDegree)
    (wd:row.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw)
    (td:row.seed≤seedDegree G) :
    ∃ Q∈evaluated Crt word row.shape (row.top h-1), ¬G∣Q := by
  classical
  obtain ⟨l,r,lh,hr,rl,ck⟩ := covered cert lo hi
  have margin := positive row x y hp lh hr (narrow.trans_le (Nat.sub_le_sub_left rl _)) slp ck
  have hw := Lower6960.HelperSource.width_at_height row.bank 179497 first h row.reserve lo (by omega) push wide
  have nz : 0 < row.top h := (Nat.zero_le _).trans_lt hw
  by_contra! common
  apply contradiction row x y xy yu hp hl Crt word M irr.ne_zero td jd sd wd rank.moment.2 nz hw.le
    rank.nodes.le rank.moment.1 margin
  intro i W hW
  exact RectangularHelperShift.common_power hp hW Crt word row.shape (byAxis i x y) irr sl us seedChar
    (fun P mem => common _ (KoalaRect.rectEvaluated_le Crt word _ _ _ mem))
end
end Oct86
