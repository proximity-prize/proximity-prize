import ProximityPrize.SubmissionLower.Oct86Cover
import ProximityPrize.SubmissionLower.Band78_RectHelper

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Oct86
open Finset Polynomial
open Koala6978.ShaveS2Core
open K1 (I K p)
open K1_14 (L FX Seeds Equation Jet Shape shapeSum triangle)
open K1_14_1 (PoleData CRTLift centerEval)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_mul seedDegree_mul)
open _root_.Lower6960 _root_.Research6969 Research6966
open Research6966.HelperAvoidance (power rectSlots triSlots debitAt)
open Research6969.PhysicalWindow (Request Triangular Cover covered triangle_positive)
open Lower6960.HelperSource (WidthGuard cutoffCount gain)
open Lower6960.PrefixRows (Common)

open KoalaRect (rectEvaluated rectComplete)
open Koala6978.RectHelper (rectEvaluated_subbox_le)
def side (u : ℕ) : ℕ := if u ≤ 46538 then u else 81298
def auxBox (u : ℕ) : Fin 2 → ℕ := fun _ => side u
theorem side_le {u v : ℕ} (h : u ≤ v) : side u ≤ side v := by
  unfold side; split_ifs <;> omega
theorem aux_mono {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {m B J u U W : ℕ} (hu : u ≤ U) :
    rectEvaluated Crt word ⟨m,B,J,u⟩ W (auxBox u) ≤
    rectEvaluated Crt word ⟨m,B,J,U⟩ W (auxBox U) :=
  rectEvaluated_subbox_le Crt word hu (fun _ => side_le hu)

theorem sub_axis {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {s : Shape} {W x y : ℕ} (i : Fin 2) (xy : x ≤ y) (hc : y ≤ side s.U) :
    rectEvaluated Crt word s W (byAxis i x y) ≤ rectEvaluated Crt word s W (auxBox s.U) := by
  apply Submodule.span_mono
  apply Set.image_mono
  intro Q hQ
  refine ⟨hQ.1, ?_⟩
  intro j u a e hz z
  apply (hQ.2 j u a e hz z).trans
  unfold byAxis auxBox
  split <;> omega
noncomputable section
private theorem width {h N:ℕ} {s:Shape} (nz:0<N) (wide:s.B*(131071-h)≤N) :
    K1_14_1.rawWidthCond h s (N-1) := by
  intro q hq j _
  rw [Nat.sub_add_cancel nz]
  exact (Nat.mul_le_mul_right _ hq).trans (wide.trans (Nat.le_add_right N j))

/- Generic lemmas and bank data adapted from gunjoh001, Apache-2.0,
submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e. -/
theorem exists_single_of_volume (b : P1_7.Bank) (top x y : ℕ) (xy : x ≤ y)
    (yu : y ≤ b.shape.U) (i : Fin 2) {h : ℕ} (hp : 0 < h)
    (hl : h ≤ 131070) {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (rank : P3_7_1.BankOK b) (hw : b.shape.B * (131071 - h) < top)
    (pos' : area3 b.shape.U x y * b.nodeRows + h * (x + y + 2) * b.poleMoment <
      area3 b.shape.U x y * shapeSum b.shape (fun q j => top + j - q * (131071 - h))) :
    ∃ P ∈ rectEvaluated Crt word b.shape (top - 1) (byAxis i x y), P ≠ 0 := by
  have nz : 0 < top := (Nat.zero_le _).trans_lt hw
  have box : ∀ z, byAxis i x y z ≤ b.shape.U := by
    intro z; unfold byAxis; split <;> omega
  have floor := rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word b.shape (top-1)
    (byAxis i x y) box rank.moment.2 (width nz hw.le) rank.nodes.le rank.moment.1
  rw [Nat.sub_add_cancel nz, area_axis, debit_axis] at floor
  have hsum_pos : 0 < ∑ t ∈ range (top),
      Module.finrank FX (KoalaRect.rectEvaluated Crt word b.shape t (byAxis i x y)) := by
    omega
  obtain ⟨t, ht, hpos_t⟩ : ∃ t ∈ range (top),
      0 < Module.finrank FX (KoalaRect.rectEvaluated Crt word b.shape t (byAxis i x y)) := by
    by_contra hno
    push Not at hno
    have h0 : ∑ t ∈ range (top),
        Module.finrank FX (KoalaRect.rectEvaluated Crt word b.shape t (byAxis i x y)) = 0 :=
      Finset.sum_eq_zero fun t ht => Nat.eq_zero_of_le_zero (hno t ht)
    omega
  have hnt : Nontrivial (KoalaRect.rectEvaluated Crt word b.shape t (byAxis i x y)) :=
    Module.nontrivial_of_finrank_pos hpos_t
  obtain ⟨⟨P, hP⟩, hPne⟩ := exists_ne (0 : KoalaRect.rectEvaluated Crt word b.shape t (byAxis i x y))
  have ht_le : t ≤ (top) - 1 := by have := mem_range.mp ht; omega
  have hmono : KoalaRect.rectEvaluated Crt word b.shape t (byAxis i x y) ≤
      KoalaRect.rectEvaluated Crt word b.shape (top - 1) (byAxis i x y) := by
    apply Submodule.span_mono
    apply Set.image_mono
    intro Q hQ
    exact ⟨K1_14_1.complete_mono Crt word rfl rfl rfl le_rfl ht_le hQ.1, hQ.2⟩
  exact ⟨P, hmono hP, fun h0 => hPne (Subtype.ext h0)⟩

theorem exists_single (b:Request) (x y:ℕ) (xy:x≤y) (yu:y≤b.shape.U) (i:Fin 2)
    {h:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h} (Crt:CRTLift D) (word:I→L)
    (rank:P3_7_1.BankOK b.bank) (hw:b.shape.B*(131071-h)<b.top h)
    (pos:Margin b x y h) :
    ∃ P ∈ rectEvaluated Crt word b.shape (b.top h-1) (byAxis i x y), P ≠ 0 := by
  have nz : 0 < b.top h := (Nat.zero_le _).trans_lt hw
  have box : ∀ z, byAxis i x y z ≤ b.shape.U := by
    intro z; unfold byAxis; split <;> omega
  have floor := rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word b.shape (b.top h-1)
    (byAxis i x y) box rank.moment.2 (width nz hw.le) rank.nodes.le rank.moment.1
  rw [Nat.sub_add_cancel nz, area_axis, debit_axis] at floor
  have pos' := (Nat.le_add_right _ _).trans_lt pos
  have hsum_pos : 0 < ∑ t ∈ range (b.top h),
      Module.finrank FX (KoalaRect.rectEvaluated Crt word b.shape t (byAxis i x y)) := by
    omega
  obtain ⟨t, ht, hpos_t⟩ : ∃ t ∈ range (b.top h),
      0 < Module.finrank FX (KoalaRect.rectEvaluated Crt word b.shape t (byAxis i x y)) := by
    by_contra hno
    push Not at hno
    have h0 : ∑ t ∈ range (b.top h),
        Module.finrank FX (KoalaRect.rectEvaluated Crt word b.shape t (byAxis i x y)) = 0 :=
      Finset.sum_eq_zero fun t ht => Nat.eq_zero_of_le_zero (hno t ht)
    omega
  have hnt : Nontrivial (KoalaRect.rectEvaluated Crt word b.shape t (byAxis i x y)) :=
    Module.nontrivial_of_finrank_pos hpos_t
  obtain ⟨⟨P, hP⟩, hPne⟩ := exists_ne (0 : KoalaRect.rectEvaluated Crt word b.shape t (byAxis i x y))
  have ht_le : t ≤ (b.top h) - 1 := by have := mem_range.mp ht; omega
  have hmono : KoalaRect.rectEvaluated Crt word b.shape t (byAxis i x y) ≤
      KoalaRect.rectEvaluated Crt word b.shape (b.top h - 1) (byAxis i x y) := by
    apply Submodule.span_mono
    apply Set.image_mono
    intro Q hQ
    exact ⟨K1_14_1.complete_mono Crt word rfl rfl rfl le_rfl ht_le hQ.1, hQ.2⟩
  exact ⟨P, hmono hP, fun h0 => hPne (Subtype.ext h0)⟩

theorem exists_aux (b:Request) (x y:ℕ) (xy:x≤y) (yu:y≤b.shape.U) (hc:y≤side b.shape.U)
    {h:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h} (Crt:CRTLift D) (word:I→L)
    (rank:P3_7_1.BankOK b.bank) (hw:b.shape.B*(131071-h)<b.top h)
    (pos:Margin b x y h) :
    ∃ P ∈ rectEvaluated Crt word b.shape (b.top h-1) (auxBox b.shape.U), P ≠ 0 := by
  obtain ⟨P,mem,nz⟩ := exists_single b x y xy yu 0 hp hl Crt word rank hw pos
  exact ⟨P,sub_axis Crt word 0 xy hc mem,nz⟩

theorem cert_margin (q:Request) {x y :ℕ} {ends:List ℕ}
    (c:Cover (Check q x y) 2619 2402 ends) (hn:q.shape.J<131071-2619) (hs:0<q.slope)
    {h:ℕ} (lo:2402≤h) (hi:h≤2619) : Margin q x y h := by
  obtain ⟨l,r,lh,hr,rl,ck⟩ := covered c lo hi
  exact positive q x y (by omega) lh hr (hn.trans_le (Nat.sub_le_sub_left rl _)) hs ck

theorem avoid_aux (row:Request) {x y:ℕ} (xy:x≤y) (yu:y≤row.shape.U) (hc:y≤side row.shape.U)
    (rank:P3_7_1.BankOK row.bank) (seedChar:row.shape.U<K1.p)
    {h:ℕ} (lo:2402≤h) (hi:h≤2619) (hw:row.shape.B*(131071-h)<row.top h) (m:Margin row x y h)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L) {G:Jet} (M:HelperPhysicalModel.Model Crt G)
    (irr:Irreducible G) (sl:0<G.natDegree) (us:UsesSeed G) (jd:row.jet≤jetDegree G)
    (sd:row.slope≤G.natDegree)
    (wd:row.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw)
    (td:row.seed≤seedDegree G) :
    ∃ Q∈rectEvaluated Crt word row.shape (row.top h-1) (auxBox row.shape.U), ¬G∣Q := by
  classical
  have hp : 0 < h := by omega
  have nz : 0 < row.top h := (Nat.zero_le _).trans_lt hw
  by_contra! common
  apply contradiction row x y xy yu hp (by omega) Crt word M irr.ne_zero td jd sd wd rank.moment.2 nz hw.le
    rank.nodes.le rank.moment.1 m
  intro i W hW
  exact RectangularHelperShift.common_power hp hW Crt word row.shape (byAxis i x y) irr sl us seedChar
    (fun P mem => common _ (sub_axis Crt word i xy hc mem))

theorem shrunk (bank : P1_7.Bank) (reserve deg wt sd otherWt lo0 hi0 : ℕ)
    (ends : List ℕ) {x y : ℕ} (xy : x ≤ y) (yu : y ≤ bank.shape.U) (hc : y ≤ side bank.shape.U)
    (hr : P3_7_1.BankOK bank) (hJ : bank.shape.J < 131071 - hi0) (hU : bank.shape.U < p)
    (hloPos : 0 < lo0) (hhiMax : hi0 ≤ 131070) (hres : 2 * reserve ≤ bank.shape.B)
    (hw : WidthGuard bank 179536 lo0 reserve)
    (hcov : Cover (Check ⟨bank, reserve, deg + 1, 2, wt + otherWt, sd + 1⟩ x y) hi0 lo0 ends)
    {h : ℕ} (lo : lo0 ≤ h) (hi : h ≤ hi0)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (hcom : Common (KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape 179536 h reserve - 1)
        (auxBox bank.shape.U)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) (other : otherWt ≤ 131071 - h - 1) :
    (∃ H ∈ KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape 179536 h reserve - 1)
        (auxBox bank.shape.U), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      Common (KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape 179536 h reserve - 1)
          (auxBox bank.shape.U)) Q₁ →
      Common (KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape 179536 h reserve - 1)
          (auxBox bank.shape.U)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  obtain ⟨a, b, ha, hb, _, htri⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := HelperSource.width_at_height bank 179536 lo0 h reserve lo (by omega) hres hw
  have hnz : 0 < cutoffCount bank.shape 179536 h reserve := (Nat.zero_le _).trans_lt hwide
  let req : Request := ⟨bank, reserve, deg+1, 2, wt+otherWt, sd+1⟩
  have hm := positive req x y hp ha hb (hJ.trans_le (by omega)) (by decide : 0 < (2:ℕ)) htri
  constructor
  · exact exists_aux req x y xy yu hc hp hl Crt word hr hwide hm
  · apply HelperKnownPrime.unique_from_known hcom
    intro H otherC cop
    obtain ⟨T⟩ := HelperPhysicalModel.exists_model Crt otherC.1 otherC.2.1
    have hslopeH : H.natDegree ≤ jetDegree H := by
      have coef : (H.coeff H.natDegree).coeff H.leadingCoeff.natDegree ≠ 0 := by
        rw [coeff_natDegree, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr otherC.1.ne_zero)
      have bound := (K1_14_2_2_2_1.jetDegree_le H _).1 le_rfl _ _ coef
      omega
    have sj : 1 ≤ jetDegree H := otherC.2.1.trans_le hslopeH
    have us : 1 ≤ seedDegree H := by
      obtain ⟨j, i, hs⟩ := otherC.2.2.1
      have b := (K1_14_2_2_2_1.seedDegree_le H _).1 le_rfl j i
      omega
    let w := 131071 - h
    have wp : 0 < w := by dsimp [w]; omega
    have rhs := HelperWeightCap.weight_lower T otherC.1.ne_zero w wp
    have wh : w - 1 ≤ RawPhysicalDegree.weight w (w - 1) T.raw := by
      have prod : (w - 1) * jetDegree H + jetDegree H = w * jetDegree H := by
        rw [← Nat.succ_mul, show (w - 1).succ = w by omega]
      have ge := Nat.mul_le_mul_left (w - 1) sj
      omega
    have dg : deg + 1 ≤ jetDegree (G * H) := by
      rw [jetDegree_mul hcom.1.ne_zero otherC.1.ne_zero]; omega
    have ds : 2 ≤ (G * H).natDegree := by
      rw [natDegree_mul hcom.1.ne_zero otherC.1.ne_zero]
      have := hcom.2.1; have := otherC.2.1; omega
    have du : sd + 1 ≤ seedDegree (G * H) := by
      rw [seedDegree_mul hcom.1.ne_zero otherC.1.ne_zero]; omega
    have dw : wt + otherWt ≤ RawPhysicalDegree.weight w (w - 1) (phys.mul T).raw := by
      change _ ≤ RawPhysicalDegree.weight w (w - 1) (phys.raw * T.raw)
      rw [RawPhysicalDegree.weight_product _ _ phys.primitive.ne_zero T.primitive.ne_zero]
      exact Nat.add_le_add wd (other.trans wh)
    apply contradiction req x y xy yu hp hl Crt word (phys.mul T) (mul_ne_zero hcom.1.ne_zero otherC.1.ne_zero)
      du dg ds dw hr.moment.2 hnz hwide.le hr.nodes.le hr.moment.1 hm
    intro i W hW P inside
    apply HelperPrefix.product_power cop
    · exact RectangularHelperShift.common_power hp hW Crt word bank.shape (byAxis i x y)
        hcom.1 hcom.2.1 hcom.2.2.1 hU (fun _ mem => hcom.2.2.2 _ (sub_axis Crt word i xy hc mem)) P inside
    · exact RectangularHelperShift.common_power hp hW Crt word bank.shape (byAxis i x y)
        otherC.1 otherC.2.1 otherC.2.2.1 hU (fun _ mem => otherC.2.2.2 _ (sub_axis Crt word i xy hc mem)) P inside

end
end Oct86
