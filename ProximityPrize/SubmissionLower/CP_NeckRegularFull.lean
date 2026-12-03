import ProximityPrize.SubmissionLower.CP_Batch_HeadLimits_307ea10b8117ff31
import ProximityPrize.SubmissionLower.CP_MidJoinStockWindow
import ProximityPrize.SubmissionLower.CP_LightPacketQuadRows
import ProximityPrize.SubmissionLower.CP_Batch_CubicHelperFree_1e15e2c3575bdc46
set_option Elab.async false

-- merge9 module CP_NeckHead
section Merged_CP_NeckHead

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace Checkpoint.NeckHead

noncomputable section
open Finset Polynomial
open K1 (I)
open K1_14 (L Jet Shape)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2_2_1 (jetDegree jetDegree_mul seedDegree seedDegree_mul)
open Research6966
open HelperAvoidance (debitAt rectSlots)
open Lower6960.PrefixRows (Common)
open KoalaRect (area rectDebit rectEvaluated)
open scoped Classical

structure Spec where
  x : ℕ
  y : ℕ
  reserve : ℕ
  degree : ℕ
  seed : ℕ

def Spec.shape (c : Spec) : Shape := {LightRows.head with U := c.x + c.y}
def Spec.box (c : Spec) : Fin 2 → ℕ := ![c.x,c.y]
def Spec.top (c : Spec) (h : ℕ) : ℕ := HelperWindowIntervals.cutoff c.shape 179720 h c.reserve
def Spec.weight (c : Spec) : ℕ := (c.degree+1)*128738-2
def Spec.slots (c : Spec) (k : ℕ) : ℕ := PowerBox.balanced (c.x+c.y+2-k*(c.seed+1))

abbrev Spec.space (c : Spec) {h : ℕ} {D : PoleData h} (crt : CRTLift D) (w : I → L) :=
  rectEvaluated crt w c.shape (c.top h-1) c.box

def Spec.ready (c : Spec) (l r : ℕ) : Prop :=
  area c.box*LightRows.nodes+r*(c.box 0+c.box 1+2)*LightRows.pole+
    HelperWindowIntervals.bound c.shape 179720 c.reserve l r (c.degree+1) 2 c.weight 71 c.slots <
    area c.box*HelperWindowPrefix.volume (c.top r) c.shape.B c.shape.J (131071-l)

instance (c : Spec) (l r : ℕ) : Decidable (c.ready l r) := by unfold Spec.ready; infer_instance

structure Checked (c : Spec) : Prop where
  left : c.x ≤ 5622
  right : c.y ≤ 5621
  reserve : 10 ≤ c.reserve
  wide : 653*(131071-2329) ≤ c.top 2333
  covers : ∃ ends, MidJoinStockWindow.Cover c.ready 2333 2329 ends

theorem Checked.sub {c : Spec} (ok : Checked c) {h : ℕ} {D : PoleData h}
    (crt : CRTLift D) (w : I → L) : c.space crt w ≤ LightRows.space crt w := by
  have seed : c.shape.U ≤ LightRows.head.U := Nat.add_le_add ok.left ok.right
  have top : c.top h ≤ LightRows.top h :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_left (2*h) ok.reserve) _
  apply Submodule.span_mono
  apply Set.image_mono
  intro P mem
  obtain ⟨raw,r⟩ := mem
  refine ⟨K1_14_1.complete_mono crt w (s := c.shape) (s' := LightRows.head)
    rfl rfl rfl seed (Nat.sub_le_sub_right top 1) raw, ?_⟩
  intro j i a e nz z
  exact (r j i a e nz z).trans (by fin_cases z; exacts [ok.left,ok.right])

theorem Checked.width {c : Spec} (ok : Checked c) {h : ℕ}
    (lo : 2329 ≤ h) (hi : h ≤ 2333) : c.shape.B*(131071-h) ≤ c.top h := by
  exact (Nat.mul_le_mul_left 653 (Nat.sub_le_sub_left lo _)).trans
    (ok.wide.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_right c.reserve (Nat.mul_le_mul_left 2 hi)) _))

theorem Checked.top_pos {c : Spec} (ok : Checked c) {h : ℕ} (hi : h ≤ 2333) : 0 < c.top h :=
  (show 0 < 653*(131071-2329) by decide).trans_le (ok.wide.trans
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right c.reserve (Nat.mul_le_mul_left 2 hi)) _))

private theorem box_fit (c : Spec) : c.box 0+c.box 1 ≤ c.shape.U := le_rfl

private theorem surplus {c : Spec} (ok : Checked c) {h : ℕ} (lo : 2329 ≤ h) (hi : h ≤ 2333) :
    rectDebit h LightRows.nodes LightRows.pole c.box +
      ∑ W ∈ range (c.top h), debitAt c.shape h (c.top h) W (c.degree+1) 2 c.weight c.slots <
      area c.box*K1_14.shapeSum c.shape (fun q j => c.top h+j-q*(131071-h)) := by
  obtain ⟨ends, cert⟩ := ok.covers
  obtain ⟨l,r,lh,hr,high,within⟩ := MidJoinStockWindow.covered cert lo hi
  exact HelperWindowIntervals.positive c.shape 179720 c.reserve l r h (c.degree+1) 2 c.weight 71
    (area c.box) (c.box 0+c.box 1+2) LightRows.nodes LightRows.pole c.slots (by omega) lh hr
    (by change 143 < 131071-r; omega) (fun k hk => Or.inr (Or.inr (by change 143 < k*2; omega))) within

theorem Checked.head_exists {c : Spec} (ok : Checked c) {h : ℕ} {D : PoleData h}
    (crt : CRTLift D) (w : I → L) (lo : 2329 ≤ h) (hi : h ≤ 2333) :
    ∃ P ∈ c.space crt w, P ≠ 0 := by
  apply LightRows.rect_nonzero (by omega) (by omega) crt w c.shape c.box
    (box_fit c) (by change 653 < K1.p; decide) (ok.top_pos hi) (ok.width lo hi) LightRows.rank_nodes.le LightRows.rank_poles
  exact (Nat.le_add_right _ _).trans_lt (surplus ok lo hi)

private theorem slot_cap (c : Spec) {P : Jet} (seed : c.seed+1 ≤ seedDegree P) (k : ℕ) :
    rectSlots c.box (PadeNativeQuotient.axis P) k ≤ c.slots k := by
  unfold rectSlots
  split
  · rename_i fits
    have x := fits 0
    have y := fits 1
    have sum := Nat.mul_le_mul_left k (seed.trans (PowerBox.seed_sum P))
    simp only [Nat.mul_add, Nat.mul_one] at sum
    change k*PadeNativeQuotient.axis P 0 ≤ c.x at x
    change k*PadeNativeQuotient.axis P 1 ≤ c.y at y
    apply PowerBox.balanced_le
    change c.x-k*PadeNativeQuotient.axis P 0+1+(c.y-k*PadeNativeQuotient.axis P 1+1) ≤ c.x+c.y+2-k*(c.seed+1)
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  · exact Nat.zero_le _

private theorem slope_le {G : Jet} (nz : G ≠ 0) : G.natDegree ≤ jetDegree G := by
  have cf : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree ≠ 0 := by
    rw [coeff_natDegree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have := (K1_14_2_2_2_1.jetDegree_le G _).mp le_rfl _ _ cf
  omega

/-- A thinner rectangle preserves the given common helper. A second
coprime helper would force a product with too much physical debit. -/
theorem Checked.no_second {c : Spec} (ok : Checked c) {h : ℕ} {D : PoleData h}
    (crt : CRTLift D) (w : I → L) (lo : 2329 ≤ h) (hi : h ≤ 2333) {G H : Jet}
    (g : Common (c.space crt w) G) (q : Common (c.space crt w) H)
    (slope : G.natDegree = 1) (degree : c.degree ≤ jetDegree G) (seed : c.seed ≤ seedDegree G)
    (cop : IsRelPrime G H) : False := by
  obtain ⟨P⟩ := HelperPhysicalModel.exists_model crt g.1 g.2.1
  obtain ⟨Q⟩ := HelperPhysicalModel.exists_model crt q.1 q.2.1
  have nz := mul_ne_zero g.1.ne_zero q.1.ne_zero
  have d : c.degree+1 ≤ jetDegree (G*H) := by
    rw [jetDegree_mul g.1.ne_zero q.1.ne_zero]
    have h := q.2.1.trans_le (slope_le q.1.ne_zero)
    omega
  have v : 2 ≤ (G*H).natDegree := by
    rw [natDegree_mul g.1.ne_zero q.1.ne_zero,slope]
    have := q.2.1
    omega
  have sd : c.seed+1 ≤ seedDegree (G*H) := by
    obtain ⟨i,j,hj⟩ := q.2.2.1
    have sp := hj.trans_le ((K1_14_2_2_2_1.seedDegree_le H _).mp le_rfl i j)
    rw [seedDegree_mul g.1.ne_zero q.1.ne_zero]
    omega
  have wt : c.weight ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) (P.mul Q).raw := by
    change c.weight ≤ RawPhysicalDegree.weight _ _ (P.raw*Q.raw)
    rw [RawPhysicalDegree.weight_product _ _ P.primitive.ne_zero Q.primitive.ne_zero]
    have gl := HelperWeightCap.weight_lower P g.1.ne_zero (131071-h) (by omega)
    rw [slope] at gl
    have main := (Nat.mul_le_mul (show 128738 ≤ 131071-h by omega) degree).trans gl
    have hl := HelperWeightCap.weight_lower Q q.1.ne_zero (131071-h) (by omega)
    have hs := slope_le q.1.ne_zero
    have hdeg := q.2.1.trans_le hs
    have sides : (131071-h-1)*jetDegree H+jetDegree H=(131071-h)*jetDegree H := by
      rw [←Nat.succ_mul,show (131071-h-1).succ=131071-h by omega]
    have tail := Nat.mul_le_mul (show 128737 ≤ 131071-h-1 by omega) hdeg
    unfold Spec.weight
    rw [Nat.add_mul]
    omega
  have char : c.shape.U < K1.p :=
    (Nat.add_le_add ok.left ok.right).trans_lt (by decide : 5622+5621 < K1.p)
  apply HelperAvoidance.rect_contradiction (N := c.top h) (by omega) (by omega) crt w c.shape c.box
    (PadeNativeQuotient.axis (G*H)) (P.mul Q) nz d v wt (fun _ => le_rfl)
    (box_fit c) (by change 653 < K1.p; decide) (ok.top_pos hi) (ok.width lo hi) LightRows.rank_nodes.le LightRows.rank_poles _ _
  · apply (Nat.add_le_add_left (sum_le_sum (fun W _ => Nat.mul_le_mul_left _ (slot_cap c sd _))) _).trans_lt
      (surplus ok lo hi)
  · intro W hw R mem
    apply Lower6960.HelperPrefix.product_power cop
    · exact RectangularHelperShift.common_power (by omega) hw crt w c.shape c.box g.1 g.2.1 g.2.2.1
        char g.2.2.2 R mem
    · exact RectangularHelperShift.common_power (by omega) hw crt w c.shape c.box q.1 q.2.1 q.2.2.1
        char q.2.2.2 R mem

#print axioms Checked.no_second
end
end Checkpoint.NeckHead

end Merged_CP_NeckHead

-- merge9 module CP_NeckPrefix
section Merged_CP_NeckPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 2900000

namespace Checkpoint.NeckPrefix

noncomputable section
open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet jetAt)
open K1_14_1 (CRTLift PoleData MarkResidues evaluated evaluated_shape nodeL)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface)
open K1_14_4 (seedDegree_le_iff)
open P1_7_4 (Mass)
open Research6966
open LightPacket (Band Pricing freeCutoff headCutoff)
open LightPacketGeometry (Model Family word)
open Lower6960.PrefixRows (Common)
open Lower6960.Prefix6969Main (Plan)
open Research6975.AxisProjection (axisMap axis_injective axis_degree_le ambientPoint ambient_mem)
open DirectionalPrice (markAllowance ordinateCredit seedCredit)
open CombinedPacket (Cover)
open scoped Classical BigOperators

/-- Free-row suppliers share the geometry and pricing proof. Each bank
provides its own physical rectangle through the full height window. -/
structure FreeRows where
  bank : Fin 18 → P1_7.Bank
  reserve : Fin 18 → ℕ
  box : Fin 18 → Fin 2 → ℕ
  introIndices : List (Fin 18) := [1,2,3,4,5,6,7,8,9,10,11]
  width : ∀ i, 2*2333*reserve i < (bank i).shape.m*179720
  exists_row : ∀ {h : ℕ} {D : PoleData h} (crt : CRTLift D) (w : I → K1_14.L),
    2329≤h → h≤2333 → ∀ i, ∃ P ∈ KoalaRect.rectEvaluated crt w (bank i).shape
      ((bank i).shape.m*179720-2*h*reserve i-1) (box i), P≠0

def stock : FreeRows where
  bank i := ⟨(NeckFree.bank i).shape,(NeckFree.bank i).nodes,(NeckFree.bank i).moment⟩
  reserve i := (NeckFree.bank i).reserve
  box := NeckFree.box
  width := by intro i; fin_cases i <;> decide
  exists_row := NeckFree.free_exists

def plan (c : NeckHead.Spec) (history : List Mass) (rows : FreeRows := stock) : Plan where
  last := 17
  reserve := rows.reserve
  bank := rows.bank
  head := ⟨⟨c.shape, LightRows.nodes, LightRows.pole⟩, c.reserve, c.degree+1, 2, c.weight, c.seed+1⟩
  introIndices := rows.introIndices
  historyValues := history

private abbrev divisor (rows : FreeRows) (i : Fin 18) (r : ℕ) := (rows.reserve i+2-r)^2

/-- Directional cancellation bound at a chosen live free-row stage. -/
structure AxisCheck (c : NeckHead.Spec) (history : List Mass) (rows : FreeRows)
    (i : Fin 18) (r axisCap : ℕ) : Prop where
  stage_pos : 0 < i.val
  positive : 0 < r
  order : r ≤ rows.reserve i+1
  room : divisor rows i r ≤ r*((rows.bank i).shape.J+143*(plan c history rows).copies i)
  bound : rows.box i 1*(143*(plan c history rows).copies i) +
    (c.y*(plan c history rows).copies i)*(rows.bank i).shape.J < divisor rows i r*(axisCap+1)

structure Certificate (c : NeckHead.Spec) where
  head : NeckHead.Checked c
  history : List Mass
  rows : FreeRows := stock
  price : Pricing
  valid : (plan c history rows).Valid
  priced : price.Valid (plan c history rows) Band.early
  gradeCap : ℕ
  seedCap : ℕ
  axisCap : ℕ
  stage : Fin 18
  order : ℕ
  axis : AxisCheck c history rows stage order axisCap
  fee : ℕ
  grade : (plan c history rows).history 17 0 < ((gradeCap+1 : ℕ) : ℚ)
  seed : (plan c history rows).history 17 1 < ((seedCap+1 : ℕ) : ℚ)
  bill : price.fee + (ordinateCredit-price.retainedCredit 0)*gradeCap +
    (seedCredit-(price.retainedCredit 1+price.retainedCredit 2))*seedCap ≤ fee

private theorem source_width (c : NeckHead.Spec) (hist : List Mass) (rows : FreeRows)
    {h : ℕ} (hi : h≤2333) (i : Fin (plan c hist rows).count) :
    freeCutoff (plan c hist rows) h i+2*h*(plan c hist rows).reserve i <
      ((plan c hist rows).freeShape i).m*179720 := by
  have fit : 2*h*(plan c hist rows).reserve i < ((plan c hist rows).freeShape i).m*179720 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hi)).trans_lt (rows.width i)
  change ((plan c hist rows).freeShape i).m*179720-2*h*(plan c hist rows).reserve i-1+
    2*h*(plan c hist rows).reserve i < ((plan c hist rows).freeShape i).m*179720
  omega

private theorem helper_width {c : NeckHead.Spec} (checked : NeckHead.Checked c)
    (hist : List Mass) (rows : FreeRows) {h : ℕ} (hi : h≤2333) :
    headCutoff (plan c hist rows) h+2*h*(plan c hist rows).head.reserve <
      ((plan c hist rows).head.bank.shape).m*179720 := by
  have pos := checked.top_pos hi
  change 0 < 470*179720-2*h*c.reserve at pos
  change 470*179720-2*h*c.reserve-1+2*h*c.reserve < 470*179720
  omega

private theorem origin_eq (q : Surface) (J : Ideal Ambient)
    (origin : q.asIdeal = J.comap toJet) : (ambientPoint q).asIdeal = J := by
  ext x
  have surj : Function.Surjective toJet := by
    rw [K1_14_2_2_4_1.toJet_equiv]
    exact K1_14_2_2_4_1.ambientToJet.symm.surjective
  obtain ⟨P,rfl⟩ := surj x
  rw [ambient_mem, origin, Ideal.mem_comap]

private theorem compensate (target available n cap : ℕ) (fits : n ≤ cap) :
    target*n ≤ available*n+(target-available)*cap := by
  have bound : target ≤ available+(target-available) := by omega
  exact (Nat.mul_le_mul_right n bound).trans (by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ fits) _)

private abbrev plane := axisMap.comp toJet

private theorem plane_ne {P : Jet} (nz : P≠0) : plane P≠0 := by
  apply (map_ne_zero_iff plane _).mpr nz
  apply axis_injective.comp
  rw [K1_14_2_2_4_1.toJet_equiv]
  exact K1_14_2_2_4_1.ambientToJet.symm.injective

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D}

def regular (F : Family M Γ) (G : Jet) := Γ.filter fun z => jetAt G (M.label z) (F.scalar z)≠0
def exceptional (F : Family M Γ) (G : Jet) := Γ.filter fun z => jetAt G (M.label z) (F.scalar z)=0

private theorem project_axis {c : NeckHead.Spec} (C : Certificate c)
    (R : LightPacket.Rows (plan c C.history C.rows) F crt) (ini : LightPacket.Initial R)
    {S : Finset Surface} (P : Cover F crt (regular F R.out.exception))
    (same : P.parents = S) (origin : ∀ q∈S, ∃ J∈ini.final, q.asIdeal=J.comap toJet)
    (nz : R.source C.stage ≠ 0)
    (freeRow : Research6975.AxisProjection.RowAxisBound (R.source C.stage) (C.rows.box C.stage 1))
    (head : Research6975.AxisProjection.RowAxisBound R.out.helper c.y) :
    KoalaRect.axisDegree P.equation 1 ≤ C.axisCap := by
  rcases P.projected with project | ⟨_,unit⟩
  · let i : Fin 18 := C.stage
    let n := (plan c C.history C.rows).copies i
    obtain ⟨k,eq⟩ := R.out.stripped i
    have rawEq : R.source i = R.out.exception^k * R.out.free i := eq
    have wp : (axisMap (toJet (R.out.free i))).degreeOf 0 ≤ C.rows.box i 1 := by
      have w := axis_degree_le freeRow
      change (plane (R.source i)).degreeOf 0 ≤ C.rows.box i 1 at w
      have prod_ne := rawEq ▸ nz
      rw [rawEq,map_mul,MvPolynomial.degreeOf_mul_eq (plane_ne (left_ne_zero_of_mul prod_ne))
        (plane_ne (right_ne_zero_of_mul prod_ne))] at w
      exact (Nat.le_add_left _ _).trans w
    have wq : (axisMap (toJet (R.out.helper^n))).degreeOf 0 ≤ c.y*n := by
      change (plane (R.out.helper^n)).degreeOf 0 ≤ c.y*n
      rw [map_pow, MvPolynomial.degreeOf_pow_eq _ _ _ (plane_ne R.out.helper_ne), Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (axis_degree_le head)
    have j : ((plan c C.history C.rows).freeShape i).J = (C.rows.bank i).shape.J := rfl
    have j' : ((plan c C.history C.rows).movingShape i).J = 143*n := by
      change n*143=143*n
      exact Nat.mul_comm _ _
    have pay := SharedAxis.projected_bound (m:=C.rows.reserve i+1) (r:=C.order) project (R.out.free_ne i)
      (pow_ne_zero _ R.out.helper_ne) (R.out.free_caps i) (R.out.moving_caps i) (R.out.no_moving i)
      (R.fixedFree i) (R.fixedMoving i) (C.valid.free_seed_small i) (C.valid.free_ode_guard i).small
      wp wq C.axis.positive C.axis.order
      (fun q hq => by
        obtain ⟨J,hJ,eq⟩ := origin q (same ▸ hq)
        rw [origin_eq q J eq]
        have kept := (mem_filter.mp hJ).1
        have props := ini.kept_geom kept
        have clear := props.2.2.2 i
        have pass := (mem_filter.mp kept).2 i C.axis.stage_pos (Nat.le_of_lt_succ i.isLt)
        exact ⟨props.1,props.2.1,clear.1,clear.2,pass.1,pass.2.1⟩)
      (by
        change divisor C.rows i C.order ≤ C.order*((C.rows.bank i).shape.J+((plan c C.history C.rows).movingShape i).J)
        rw [j']
        exact C.axis.room)
    change divisor C.rows i C.order*KoalaRect.axisDegree P.equation 1 ≤
      C.rows.box i 1*((plan c C.history C.rows).movingShape i).J+c.y*n*(C.rows.bank i).shape.J at pay
    rw [j'] at pay
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (pay.trans_lt C.axis.bound))
  · rw [unit, KoalaRect.axisDegree, map_one, MvPolynomial.degreeOf_one]
    exact Nat.zero_le _

/-- Run the stock free rows on the complement of the actual pinned
slope-one helper, recording both projected degrees on the same CRT. -/
theorem Certificate.cover {c : NeckHead.Spec} (C : Certificate c) (F : Family M Γ)
    (crt : CRTLift D) (lo : 2329≤M.overhead.toNat) (hi : M.overhead.toNat≤2333)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (res : ∀ z∈Γ, MarkResidues D (M.label z) (F.scalar z))
    {G : Jet}
    (choice : (G=1 ∧ ∀ H,¬ Common (c.space crt (word M)) H) ∨
      (Common (LightRows.space crt (word M)) G ∧ G.natDegree=1 ∧ c.degree≤jetDegree G ∧ c.seed≤seedDegree G)) :
    ∃ P : Cover F crt (regular F G), P.Invoice ordinateCredit seedCredit C.fee ∧
      K1_14_4.seedDegree P.equation≤C.seedCap ∧ KoalaRect.axisDegree P.equation 1≤C.axisCap := by
  choose raw mem nz using C.rows.exists_row crt (word M) lo hi
  let sched := plan c C.history C.rows
  have inc (i : Fin sched.count) : raw i ∈ evaluated crt (word M) (sched.freeShape i)
      (freeCutoff sched M.overhead.toNat i) := KoalaRect.rectEvaluated_le crt (word M) _ _ _ (mem i)
  have caps (i : Fin sched.count) : RowCaps (raw i) (sched.freeShape i) := evaluated_shape crt (word M) (inc i)
  have headNZ := C.head.head_exists crt (word M) lo hi
  have hc : ∀ q∈c.space crt (word M),RowCaps q c.shape := fun q hq =>
    evaluated_shape crt (word M) (KoalaRect.rectEvaluated_le crt (word M) _ _ _ hq)
  have prep : ∃ out : Lower6960.PrefixRows.Prepared raw sched.freeShape sched.copies (c.space crt (word M)) c.shape,
      out.exception=G := by
    rcases choice with ⟨unit,none⟩ | ⟨known,slope,degree,seed⟩
    · obtain ⟨out⟩ := Lower6960.PrefixRows.prepare raw sched.freeShape sched.copies
        (c.space crt (word M)) c.shape nz caps headNZ hc (fun H _ h _ _=>(none H h).elim)
      exact ⟨out,(out.kind.resolve_right (none out.exception)).trans unit.symm⟩
    · have inner := Lower6960.Prefix6969KnownHelper.common_of_le (C.head.sub crt (word M)) known
      exact Lower6960.Prefix6969KnownHelper.prepare_known raw sched.freeShape sched.copies
        (c.space crt (word M)) c.shape inner nz caps headNZ hc
        (HelperKnownPrime.unique_from_known inner (fun H other cop =>
          C.head.no_second crt (word M) lo hi inner other slope degree seed cop))
  obtain ⟨out,eq⟩ := prep
  let R := LightPacket.rows_from_prepared F crt C.valid nodes res raw inc
    (source_width c C.history C.rows hi) (helper_width C.head C.history C.rows hi)
    (KoalaRect.rectEvaluated_le crt (word M) c.shape _ c.box) out
  obtain ⟨ini,B,S,paid,cap,geo,origins,covered⟩ := R.main_prefix C.priced (by change _≤2411; omega) nodes res
  have regEq : regular F R.out.exception = regular F G := congrArg (regular F) eq
  obtain ⟨P,payEq,parentEq⟩ := Cover.of_surfaces (F:=F) (crt:=crt) (labels:=regular F R.out.exception)
    (fun q hq => (geo q hq).1) (fun q hq => (geo q hq).2) covered
  have src (J : Ideal Ambient) (hJ : J∈ini.final) : Active J :=
    (ini.kept_geom (mem_filter.mp hJ).1).1
  have orig := fun q (hq : q∈P.parents) => origins q (parentEq ▸ hq)
  obtain ⟨gradeMeasure,seedMeasure⟩ := P.measure ini.final src orig
  have g : mass ini.final 0 ≤ C.gradeCap := by
    apply Nat.le_of_lt_succ
    have h : (mass ini.final 0 : ℚ) < ((C.gradeCap+1 : ℕ) : ℚ) := (cap 0).trans_lt C.grade
    exact_mod_cast h
  have v : mass ini.final 1 ≤ C.seedCap := by
    apply Nat.le_of_lt_succ
    have h : (mass ini.final 1 : ℚ) < ((C.seedCap+1 : ℕ) : ℚ) := (cap 1).trans_lt C.seed
    exact_mod_cast h
  have ledger : P.paid.card + (∑ k, C.price.retainedCredit k * mass ini.final k) ≤ C.price.fee := by
    simpa only [payEq, LightPacket.Pricing.charge] using paid
  have base := P.invoice_of_sources ini.final src orig C.price.retainedCredit le_rfl le_rfl ledger
  have d := compensate ordinateCredit (C.price.retainedCredit 0) P.equation.natDegree C.gradeCap
    (gradeMeasure.trans g)
  have s := compensate seedCredit (C.price.retainedCredit 1+C.price.retainedCredit 2)
    (K1_14_4.seedDegree P.equation) C.seedCap (seedMeasure.trans v)
  have invoice : P.Invoice ordinateCredit seedCredit C.fee := by
    have fee := C.bill
    unfold CombinedPacket.Cover.Invoice CombinedPacket.discount at base ⊢
    omega
  have ax := project_axis C R ini P parentEq origins (nz C.stage)
    (fun j k => KoalaRect.rectEvaluated_axis crt (word M) (mem C.stage) j k 1)
    (fun j k => KoalaRect.rectEvaluated_axis crt (word M) out.helper_mem j k 1)
  rw [← regEq]
  exact ⟨P,invoice,seedMeasure.trans v,ax⟩

#print axioms Certificate.cover
end
end Checkpoint.NeckPrefix

end Merged_CP_NeckPrefix

-- merge9 module CP_NeckRegularFull
section Merged_CP_NeckRegularFull

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 28000
namespace Checkpoint.NeckRegular.Full
open NeckPrefix (Certificate plan)
open LightPacket (Band Pricing)
open P1_7_4 (Mass)

def head : NeckHead.Spec := ⟨5622,5621,10,1,1⟩
def history : List Mass := [
  ![14456, 172973, 808767, 4429316],
  ![21447/2, 634209/4, 1442651/2, 8578409/2],
  ![45058/9, 685724/9, 608608, 2989441],
  ![6209/2, 742565/16, 3364378/9, 6790772/3],
  ![52122/25, 793222/25, 3605449/16, 22587187/16],
  ![54715/36, 845023/36, 3605449/16, 1225449],
  ![31757/32, 958705/64, 1180480/9, 6689585/9],
  ![73681/121, 1122240/121, 101024, 495616],
  ![73681/121, 1122240/121, 100856, 495616],
  ![198116/441, 1196102/147, 5411602/75, 495616],
  ![198116/441, 1196102/147, 5411602/75, 4092452/9],
  ![126599/300, 2316523/300, 10473602/147, 4092452/9],
  ![126599/300, 2316523/300, 32420433/484, 156333915/529],
  ![126599/300, 11608253/1600, 50583784/841, 156333915/529],
  ![126599/300, 11608253/1600, 50583784/841, 252607724/961],
  ![806735/2209, 11608253/1600, 50583784/841, 252607724/961],
  ![806735/2209, 2744968/441, 27866760/529, 252607724/961],
  ![137222/441, 2744968/441, 27866760/529, 252607724/961]]

private theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 1, 1, 7, 0, 0, 0, 0, 4, 1, 1, 10, 0, 0, 0, 9, 8, 0, 1, 12, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 3, 20, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing := ⟨1/2,9/10,[366398719, 366398719, 366398719, 366398719, 366398719, 366398719, 366398719, 124235970, 124235970, 124235970, 142047392, 142047392, 106535544, 106535544, 85228435, 98442983, 98442983, 233021834],[942580, 942580, 942580, 942580, 942580, 942580, 942580, 3145961, 3145961, 3145961, 2725804, 2725804, 3699306, 3699306, 4672806, 4021477, 4021477, 1588228],![123692649923880, 1608306889816, 209719650600, 3450427266],215414906331738057⟩
private theorem priced : price.Valid (plan head history) Band.early := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel

def certificate : Certificate head where
  head := ⟨by decide,by decide,by decide,by decide,⟨[2333],by decide,by decide,by decide +kernel,rfl⟩⟩
  history := history
  price := price
  valid := valid
  priced := priced
  gradeCap := 311
  seedCap := 6224
  axisCap := 3112
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 215796224333314617
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate
end Checkpoint.NeckRegular.Full

end Merged_CP_NeckRegularFull
