import ProximityPrize.SubmissionLower.Oct86Cover
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap
import ProximityPrize.SubmissionLower.Band78A1_Banks
/- Agreement 179506 and physical weights through 2669, from gunjoh001
   8991a39f, Apache-2.0, adapted by Codex GPT-6. -/
/- Adapted from gunjoh001 submission 8991a39f, Apache-2.0,
Oct86Base, Oct86Cover and Z6969Pack0642 for 179506 179506. -/
namespace GateMath93
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
open Oct86 Research6969.PhysicalWindow Research6969.PhysicalWindow.Fast
open Research6966.HelperWindowIntervals Research6966.HelperWindowPrefix
def boundG93 (sl : ℕ → ℕ) (m B J reserve lo hi a b wt limit : ℕ) : ℕ :=
  let w := Nat.sub 131071 hi
  let c := Nat.sub (Nat.mul m 179506) (Nat.mul (Nat.mul 2 lo) reserve)
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (termG sl B J reserve lo hi a b wt c w k)) limit
theorem boundG93_eq (s : K1_14.Shape) (sl : ℕ → ℕ) (slots : ℕ → ℕ)
    (hs : ∀ j, sl (j+1) = slots (j+1)) (reserve lo hi a b wt limit : ℕ) :
    boundG93 sl s.m s.B s.J reserve lo hi a b wt limit =
      bound s 179506 reserve lo hi a b wt limit slots := by
  unfold boundG93 Research6966.HelperWindowIntervals.bound
  apply rec_eq
  intro k
  unfold termG Research6966.HelperWindowIntervals.layerBound
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Research6966.HelperWindowIntervals.cutoff, volF_eq,
    hs]
  by_cases h1 : (k+1)*a ≤ s.B <;> by_cases h2 : (k+1)*b ≤ s.J <;>
    simp [h1, h2, Nat.ble_eq]
def Check93 (b:Request) (x y lo hi:ℕ) : Prop :=
  area3 b.shape.U x y * b.bank.nodeRows + hi*(x+y+2)*b.bank.poleMoment +
    bound b.shape 179506 b.reserve lo hi b.jet b.slope b.weight (b.limit b.shape.U)
      (short b.shape.U x y b.seed) <
  area3 b.shape.U x y * volume (cutoff b.shape 179506 hi b.reserve) b.shape.B b.shape.J (131071-lo)
def evalF93 (r:Request) (x y lo hi:ℕ) : Bool :=
  let u := r.shape.U
  let s := areaF u x y
  Nat.blt
    (Nat.add (Nat.add (Nat.mul s r.bank.nodeRows) (Nat.mul (Nat.mul hi (Nat.add (Nat.add x y) 2)) r.bank.poleMoment))
       (boundG93 (shortF u x y r.seed) r.shape.m r.shape.B r.shape.J r.reserve lo hi r.jet r.slope r.weight
         (limF r.shape.J u r.seed)))
    (Nat.mul s (volF (Nat.sub (Nat.mul r.shape.m 179506) (Nat.mul (Nat.mul 2 hi) r.reserve))
         r.shape.B r.shape.J (Nat.sub 131071 lo)))

def test93 (r:Request) (x y last:ℕ) : ℕ → List ℕ → Bool
  | lo, [] => Nat.beq lo (Nat.add last 1)
  | lo, hi::ends => Nat.ble lo hi && Nat.ble hi last && evalF93 r x y lo hi &&
      test93 r x y last (Nat.add hi 1) ends

theorem eval_ok93 (r:Request) (x y lo hi:ℕ) (h:evalF93 r x y lo hi = true) : Check93 r x y lo hi := by
  unfold evalF93 at h
  dsimp only at h
  rw [Nat.blt_eq, Nat.add_eq, Nat.mul_eq, limF_eq r.shape,
    boundG93_eq r.shape _ _ (fun j => short_eq _ _ _ _ (j+1)), volF_eq] at h
  exact h

theorem cover93 {r:Request} {x y last first:ℕ} {ends:List ℕ}
    (h:test93 r x y last first ends = true) : Cover (Check93 r x y) last first ends := by
  induction ends generalizing first with
  | nil => simpa [test93,Nat.beq_eq,Cover] using h
  | cons hi ends ih =>
    simp only [test93,Bool.and_eq_true,Nat.ble_eq] at h
    exact ⟨h.1.1.1,h.1.1.2,eval_ok93 r x y first hi h.1.2,ih h.2⟩

end GateMath93
/- Adapted from gunjoh001 public 8991a39f, Apache-2.0, Oct86Base and Gate88.
The agreement and physical weight are specific to the new interval. -/
namespace GateMath93
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
open Oct86 (area3 short byAxis orient rectRankFloor area_axis debit_axis bank_rank slots_le)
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
def Margin (b:Request) (x y h:ℕ) : Prop :=
  area3 b.shape.U x y * b.bank.nodeRows + h*(x+y+2)*b.bank.poleMoment +
    (∑ W∈range (cutoff b.shape 179506 h b.reserve),debitAt b.shape h (cutoff b.shape 179506 h b.reserve) W b.jet b.slope b.weight
        (short b.shape.U x y b.seed)) <
    area3 b.shape.U x y * shapeSum b.shape (fun q j => cutoff b.shape 179506 h b.reserve+j-q*(131071-h))

theorem positive (b:Request) (x y:ℕ) {lo hi h:ℕ} (hh:0<h) (low:lo≤h) (high:h≤hi)
    (narrow:b.shape.J<131071-hi) (slope:0<b.slope) (checked:Check93 b x y lo hi) :
    Margin b x y h := by
  apply HelperWindowIntervals.positive b.shape 179506 b.reserve lo hi h b.jet b.slope b.weight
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
    (small:b.shape.B<K1.p) (nz:0<cutoff b.shape 179506 h b.reserve) (wide:b.shape.B*(131071-h)≤cutoff b.shape 179506 h b.reserve)
    (num:P1_7_1.nodeRows b.shape≤b.bank.nodeRows)
    (pole:P1_7_1.groupedPoleMoment b.shape.B b.shape.J≤b.bank.poleMoment)
    (pos:Margin b x y h)
    (force:∀ i W,W<cutoff b.shape 179506 h b.reserve→∀ P∈rectComplete Crt word b.shape W (byAxis i x y),
      F^(power (cutoff b.shape 179506 h b.reserve) h W)∣centerEval P) : False := by
  obtain ⟨i,p,q,hpq,hlarge,haxes⟩ :=
    orient b.seed (PadeNativeQuotient.axis F) (htot.trans (seedDegree_le_axis_sum F))
  have box : ∀ z, byAxis i x y z ≤ b.shape.U := by
    intro z; unfold byAxis; split <;> omega
  have floor := rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word b.shape (cutoff b.shape 179506 h b.reserve-1)
    (byAxis i x y) box small (width nz wide) num pole
  rw [Nat.sub_add_cancel nz, area_axis, debit_axis] at floor
  have cost (W:ℕ) (hw:W∈range (cutoff b.shape 179506 h b.reserve)) :
      finrank FX (rectEvaluated Crt word b.shape W (byAxis i x y)) ≤
      debitAt b.shape h (cutoff b.shape 179506 h b.reserve) W b.jet b.slope b.weight (short b.shape.U x y b.seed) := by
    have rank := bank_rank hp hl Crt word b.shape (byAxis i x y) M fn htot haxes
      (force i W (mem_range.mp hw))
    exact rank.trans (Nat.mul_le_mul (card_le_card (cells_mono b.shape h W _ aCap bCap lCap))
      (slots_le _ _ _ _ _ _ _ _ xy hpq hlarge))
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left (sum_le_sum cost) _))) pos

theorem avoiding (row:Request) (x y first last:ℕ) (ends:List ℕ)
    (xy:x≤y) (yu:y≤row.shape.U) (cert:Cover (Check93 row x y) last first ends)
    (rank:P3_7_1.BankOK row.bank) (narrow:row.shape.J<131071-last)
    (seedChar:row.shape.U<K1.p) (push:2*row.reserve≤row.shape.B)
    (wide:Lower6960.HelperSource.WidthGuard row.bank 179506 first row.reserve)
    (slp:0<row.slope) {h:ℕ} (lo:first≤h) (hi:h≤last) (hp:0<h) (hl:h≤131070)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L) {G:Jet} (M:HelperPhysicalModel.Model Crt G)
    (irr:Irreducible G) (sl:0<G.natDegree) (us:UsesSeed G) (jd:row.jet≤jetDegree G)
    (sd:row.slope≤G.natDegree)
    (wd:row.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw)
    (td:row.seed≤seedDegree G) :
    ∃ Q∈evaluated Crt word row.shape (cutoff row.shape 179506 h row.reserve-1), ¬G∣Q := by
  classical
  obtain ⟨l,r,lh,hr,rl,ck⟩ := covered cert lo hi
  have margin := positive row x y hp lh hr (narrow.trans_le (Nat.sub_le_sub_left rl _)) slp ck
  have hw := Lower6960.HelperSource.width_at_height row.bank 179506 first h row.reserve lo (by omega) push wide
  have nz : 0 < cutoff row.shape 179506 h row.reserve := (Nat.zero_le _).trans_lt hw
  by_contra! common
  apply contradiction row x y xy yu hp hl Crt word M irr.ne_zero td jd sd wd rank.moment.2 nz hw.le
    rank.nodes.le rank.moment.1 margin
  intro i W hW
  exact RectangularHelperShift.common_power hp hW Crt word row.shape (byAxis i x y) irr sl us seedChar
    (fun P mem => common _ (KoalaRect.rectEvaluated_le Crt word _ _ _ mem))
end

open Lower6960.HelperSource (WidthGuard cutoffCount)
open Koala6978.Band78A1.Banks (bank_ok_fast)
abbrev helper (u : ℕ) : P1_7.Bank := ⟨⟨455,632,139,u⟩,2883935272960,4483689134⟩
theorem goodHelper (u : ℕ) : P3_7_1.BankOK (helper u) :=
  bank_ok_fast 455 632 139 u 2883935272960 4483689134 (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def Supply (bank:P1_7.Bank) (r:ℕ) {h : ℕ} {D : PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (G:Jet) : Prop :=
  ∃ Q∈evaluated Crt word bank.shape (cutoffCount bank.shape 179506 h r - 1), ¬G∣Q

def request93 (bank:P1_7.Bank) (r a j u:ℕ): Request :=
  ⟨bank, r, a, j, 128401*a, u⟩

private theorem answer {b:P1_7.Bank} {r a j u x y:ℕ} {ends:List ℕ}
    (xy : x ≤ y) (yu:y≤b.shape.U)
    (cert:Cover (Check93 (request93 b r a j u) x y) 2669 2412 ends)
    (good:P3_7_1.BankOK b) (jb:b.shape.J < 131071 - 2669)
    (su:b.shape.U<K1.p) (rb:2*r≤b.shape.B) (fit:WidthGuard b 179506 2412 r)
    (jp:0<j)
    {h:ℕ} (lo:2412≤h) (hi:h≤2669)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G)
    (jj:a≤jetDegree G ∧ j≤G.natDegree ∧ u≤seedDegree G) :
    Supply b r Crt word G := by
  obtain ⟨ja,jb',td⟩:=jj
  have sl:=jp.trans_le jb'
  obtain ⟨M⟩:=HelperPhysicalModel.exists_model Crt ir sl
  have w:=HelperWeightCap.weight_lower M ir.ne_zero (131071-h) (by omega)
  have bound : G.natDegree ≤ jetDegree G := by
    have coef : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr ir.ne_zero)
    have v := (K1_14_2_2_2_1.jetDegree_le G _).1 le_rfl _ _ coef
    omega
  have cost : 128401*a ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw:=by
    have ge:=Nat.mul_le_mul_right (jetDegree G) (by omega:128402≤131071-h)
    omega
  exact avoiding (request93 b r a j u) x y 2412 2669 ends xy yu cert good jb su rb fit
    jp lo hi (by omega) (by omega) Crt word M ir sl us ja jb' cost td

theorem fixedOrientation (i:Fin 2) (b:Request) (zero:b.seed=0) (x y:ℕ) (xy:x≤y) (yu:y≤b.shape.U)
    {h:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {F:Jet} (M:HelperPhysicalModel.Model Crt F) (fn:F≠0)
    (htot:b.seed≤seedDegree F) (aCap:b.jet≤jetDegree F) (bCap:b.slope≤F.natDegree)
    (lCap:b.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw)
    (small:b.shape.B<K1.p) (nz:0<cutoff b.shape 179506 h b.reserve) (wide:b.shape.B*(131071-h)≤cutoff b.shape 179506 h b.reserve)
    (num:P1_7_1.nodeRows b.shape≤b.bank.nodeRows)
    (pole:P1_7_1.groupedPoleMoment b.shape.B b.shape.J≤b.bank.poleMoment)
    (pos:Margin b x y h)
    (force:∀ W,W<cutoff b.shape 179506 h b.reserve→∀ P∈rectComplete Crt word b.shape W (byAxis i x y),
      F^(power (cutoff b.shape 179506 h b.reserve) h W)∣centerEval P) : False := by
  have haxes : ∀ z, byAxis i 0 0 z ≤ PadeNativeQuotient.axis F z := by
    intro z; simp [byAxis]
  have hpq : 0+0=b.seed := zero.symm
  have hlarge : (b.seed+1)/2 ≤ 0 := by rw [zero]
  have box : ∀ z, byAxis i x y z ≤ b.shape.U := by
    intro z; unfold byAxis; split <;> omega
  have floor := rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word b.shape (cutoff b.shape 179506 h b.reserve-1)
    (byAxis i x y) box small (width nz wide) num pole
  rw [Nat.sub_add_cancel nz, area_axis, debit_axis] at floor
  have cost (W:ℕ) (hw:W∈range (cutoff b.shape 179506 h b.reserve)) :
      finrank FX (rectEvaluated Crt word b.shape W (byAxis i x y)) ≤
      debitAt b.shape h (cutoff b.shape 179506 h b.reserve) W b.jet b.slope b.weight (short b.shape.U x y b.seed) := by
    have rank := bank_rank hp hl Crt word b.shape (byAxis i x y) M fn htot haxes
      (force W (mem_range.mp hw))
    exact rank.trans (Nat.mul_le_mul (card_le_card (cells_mono b.shape h W _ aCap bCap lCap))
      (slots_le _ _ _ _ _ _ _ _ xy hpq hlarge))
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left (sum_le_sum cost) _))) pos

#print axioms fixedOrientation
end GateMath93
