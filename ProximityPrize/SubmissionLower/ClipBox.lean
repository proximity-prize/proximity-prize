import ProximityPrize.SubmissionLower.ClipAvoid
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

private theorem width {h N:ℕ} {s:Shape} (nz:0<N) (wide:s.B*(131071-h)≤N) :
    K1_14_1.rawWidthCond h s (N-1) := by
  intro q hq j _
  rw [Nat.sub_add_cancel nz]
  exact (Nat.mul_le_mul_right _ hq).trans (wide.trans (Nat.le_add_right N j))

theorem box_avoiding {h N:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (U:Fin 2 → ℕ) {F:Jet}
    (M:HelperPhysicalModel.Model Crt F) (prime:Irreducible F) (slope:0<F.natDegree)
    (seeded:K1_14_2.UsesSeed F) (char:s.U<K1.p) {a b L0 nodes moment:ℕ}
    (aCap:a≤jetDegree F) (bCap:b≤F.natDegree) (lCap:L0≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw)
    (box:U 0 + U 1 ≤ s.U) (small:s.B<K1.p)
    (nz:0<N) (wide:s.B*(131071-h)≤N) (num:P1_7_1.nodeRows s≤nodes)
    (pole:P1_7_1.groupedPoleMoment s.B s.J≤moment)
    (positive:area U*nodes + h*(U 0+U 1+2)*moment +
      ∑ W∈range N,debitAt s h N W a b L0 (fun k => (U 0+1-k*PadeNativeQuotient.axis F 0)*(U 1+1-k*PadeNativeQuotient.axis F 1)) <
      area U*shapeSum s (fun q j=>N+j-q*(131071-h))) :
    ∃ Q∈rectEvaluated Crt word s (N-1) U,¬F∣Q := by
  classical
  by_contra! common
  have floor := KoalaRect.rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word s (N-1) U
    box small (width nz wide) num pole
  rw [Nat.sub_add_cancel nz] at floor
  have cost (W:ℕ) (hw:W∈range N) : finrank FX (rectEvaluated Crt word s W U) ≤
      debitAt s h N W a b L0 (fun k => (U 0+1-k*PadeNativeQuotient.axis F 0)*(U 1+1-k*PadeNativeQuotient.axis F 1)) := by
    let k := power N h W
    have force : ∀ P∈rectComplete Crt word s W U,F^k∣centerEval P :=
      RectangularHelperShift.common_power hp (mem_range.mp hw) Crt word s U prime slope seeded char common
    have rank := HelperBankRank.bank_rank hp hl Crt word s U M prime.ne_zero force

    apply rank.1.trans
    apply Nat.mul_le_mul (card_le_card (cells_mono s h W _ aCap bCap lCap))
    split
    · rename_i hax
      have ha := hax 0
      have hb := hax 1
      dsimp only [area,k] at ha hb ⊢
      exact Nat.mul_le_mul (by omega) (by omega)
    · exact Nat.zero_le _
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left (sum_le_sum cost) _))) positive
theorem balanced_avoiding {h N:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (v w:ℕ) {F:Jet}
    (M:HelperPhysicalModel.Model Crt F) (prime:Irreducible F) (slope:0<F.natDegree)
    (seeded:K1_14_2.UsesSeed F) (char:s.U<K1.p) {a b L0 nodes moment u:ℕ}
    (aCap:a≤jetDegree F) (bCap:b≤F.natDegree) (lCap:L0≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw)
    (uCap:u≤seedDegree F) (box:v+w≤s.U) (ord:w≤v) (small:s.B<K1.p)
    (nz:0<N) (wide:s.B*(131071-h)≤N) (num:P1_7_1.nodeRows s≤nodes)
    (pole:P1_7_1.groupedPoleMoment s.B s.J≤moment)
    (positive:((v+1)*(w+1))*nodes + h*(v+w+2)*moment +
      ∑ W∈range N,debitAt s h N W a b L0 (fun k => (v+1-k*(u/2))*(w+1-k*((u+1)/2))) <
      ((v+1)*(w+1))*shapeSum s (fun q j=>N+j-q*(131071-h))) :
    ∃ U : Fin 2 → ℕ, (U 0 = v ∧ U 1 = w ∨ U 0 = w ∧ U 1 = v) ∧ ∃ Q∈rectEvaluated Crt word s (N-1) U,¬F∣Q := by

  have hs := uCap.trans (seedDegree_le_axis_sum F)
  rcases Nat.le_total (PadeNativeQuotient.axis F 0) (PadeNativeQuotient.axis F 1) with le|le
  · refine ⟨![v,w], Or.inl ⟨rfl,rfl⟩, box_avoiding hp hl Crt word s _ M prime slope seeded char aCap bCap lCap box small nz wide num pole ?_⟩
    refine lt_of_le_of_lt (Nat.add_le_add_left (sum_le_sum ?_) _) positive
    intro W _
    exact Nat.mul_le_mul_left _ (AxisBound.balanced v w _ _ u _ ord le hs)
  · refine ⟨![w,v], Or.inr ⟨rfl,rfl⟩, box_avoiding hp hl Crt word s _ M prime slope seeded char aCap bCap lCap (by change w+v≤s.U; omega) small nz wide num pole ?_⟩
    have eq : area ![w,v] = (v+1)*(w+1) := Nat.mul_comm _ _
    rw [eq, show ![w,v] 0 + ![w,v] 1 = v+w from Nat.add_comm w v]
    refine lt_of_le_of_lt (Nat.add_le_add_left (sum_le_sum ?_) _) positive
    intro W _
    apply Nat.mul_le_mul_left
    dsimp only
    rw [Nat.mul_comm]
    exact AxisBound.balanced v w _ _ u _ ord le (by omega)
#print axioms balanced_avoiding
end
end Research6966.HelperAvoidance.Clip82
