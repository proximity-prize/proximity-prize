import ProximityPrize.SubmissionLower.Fast051
import ProximityPrize.SubmissionLower.Fast065
import ProximityPrize.SubmissionLower.R6960RescueSourceReceipt2
import ProximityPrize.SubmissionLower.Z6969Pack0640_74
import ProximityPrize.SubmissionLower.Z6969Pack0641_74
import ProximityPrize.SubmissionLower.Z6969Pack0642_74
import ProximityPrize.SubmissionLower.Z6969PoleFast_74

namespace Band74M

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/-!
# `Band2283_BankRealAxis` - Oriented Rectangular CRT Avoidance & Rectangular Power Exclusion

Ports P2's verified `BankAxisSplit` / `BankNativeAxis` / `BankRealAxis` / `BankAdaptiveRow`
machinery into flat `SubmissionLower/`, and extends it with:
1. `RectSource.avoiding_of_cover`: window-covered rectangular avoidance directly from
   `PhysicalWindow.Cover (PhysicalWindow.Rectangle req short) last first ends`
   (certified via `PhysicalWindow.Compact.rectangleCover` / `PhysicalWindow.rectangle_of_fast`).
2. `RectPower`: oriented rectangular `PowerExclusion` (`excluded` and `prohibit_on`) for
   arbitrary `[firstHeight, lastHeight]` windows, arbitrary `P1_7.Bank`, and arbitrary
   `(long, short)` with `long + short ≤ b.shape.U`.
-/

namespace Koala6974.Band74M.BankNumbers

theorem choose_axis {R : Type*} [CommSemiring R] (S : MvPolynomial (Fin 2) R) {seed : ℕ}
    (lower : seed ≤ S.totalDegree) :
    (seed + 1) / 2 ≤ S.degreeOf 0 ∨ (seed + 1) / 2 ≤ S.degreeOf 1 := by
  have total : S.totalDegree ≤ S.degreeOf 0 + S.degreeOf 1 := by
    apply Finset.sup_le
    intro d hd
    change d.sum (fun _ n => n) ≤ _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    exact Nat.add_le_add ((MvPolynomial.degreeOf_le_iff.mp le_rfl) _ hd)
      ((MvPolynomial.degreeOf_le_iff.mp le_rfl) _ hd)
  omega

def side (x y : ℕ) (i : Fin 2) : ℕ := if i = 0 then x else y
def rectArea (u : Fin 2 → ℕ) : ℕ := (u 0 + 1) * (u 1 + 1)
def rectSlots (u w : Fin 2 → ℕ) (k : ℕ) : ℕ :=
  if ∀ i, k * w i ≤ u i then rectArea (fun i => u i - k * w i) else 0

theorem choose_rectangle {R : Type*} [CommSemiring R] (S : MvPolynomial (Fin 2) R)
    {seed : ℕ} (lower : seed ≤ S.totalDegree) (long short : ℕ) :
    ∃ u w : Fin 2 → ℕ, u 0 + u 1 = long + short ∧
      rectArea u = (long + 1) * (short + 1) ∧ (∀ i, w i ≤ S.degreeOf i) ∧
      rectSlots u w = rectSlots (side long short) (side 0 ((seed + 1) / 2)) := by
  have one : (1 : Fin 2) ≠ 0 := by decide
  rcases choose_axis S lower with left | right
  · refine ⟨side short long, side ((seed + 1) / 2) 0, ?_, ?_, ?_, ?_⟩
    · simp [side, one, Nat.add_comm]
    · simp [rectArea, side, one, Nat.mul_comm]
    · exact Fin.forall_fin_two.mpr ⟨by simpa [side] using left, by simp [side, one]⟩
    · funext k
      simp [rectSlots, rectArea, side, Fin.forall_fin_two, one, Nat.mul_comm]
  · refine ⟨side long short, side 0 ((seed + 1) / 2), ?_, ?_, ?_, rfl⟩
    · simp [side, one]
    · simp [rectArea, side, one]
    · exact Fin.forall_fin_two.mpr ⟨by simp [side], by simpa [side, one] using right⟩

theorem choose_native_rectangle (F : K1_14.Jet) {seed : ℕ}
    (lower : seed ≤ K1_14_2_2_2_1.seedDegree F) (long short : ℕ) :
    ∃ u w : Fin 2 → ℕ, u 0 + u 1 = long + short ∧ rectArea u = (long + 1) * (short + 1) ∧
      (∀ i, w i ≤ (K1_14_2_2_2_1.seedVariables F).degreeOf i) ∧
      rectSlots u w = rectSlots (side long short) (side 0 ((seed + 1) / 2)) :=
  choose_rectangle (K1_14_2_2_2_1.seedVariables F) lower long short

noncomputable section
open K1_14 (Shape Jet L)
open K1_14_1 (CRTLift PoleData evaluated)

theorem adaptive_row {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (word : K1.I → L) (s : Shape) (W : ℕ) (G : Jet)
    {seed long short nodes moment volume : ℕ}
    (lower : seed ≤ K1_14_2_2_2_1.seedDegree G) (fits : long + short ≤ s.U)
    (debit : (ℕ → ℕ) → ℕ)
    (margin : (long + 1) * (short + 1) * nodes + h * (long + short + 2) * moment +
      debit (rectSlots (side long short) (side 0 ((seed + 1) / 2))) <
      (long + 1) * (short + 1) * volume)
    (produce : ∀ (u w : Fin 2 → ℕ), u 0 + u 1 ≤ s.U →
      (∀ i, w i ≤ (K1_14_2_2_2_1.seedVariables G).degreeOf i) →
      rectArea u * nodes + h * (u 0 + u 1 + 2) * moment + debit (rectSlots u w) < rectArea u * volume →
      ∃ Q ∈ evaluated Crt word s W, ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word s W, ¬ G ∣ Q := by
  obtain ⟨u, w, usum, area, axes, slots⟩ := choose_native_rectangle G lower long short
  apply produce u w (usum.trans_le fits) axes
  simpa only [usum, area, slots] using margin

end
end Koala6974.Band74M.BankNumbers

namespace Koala6974.Band74M.BankRealAxis
open Finset
open Koala6974.Band74M.BankNumbers (side choose_native_rectangle)
open K1_14 (Shape L Jet shapeSum)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2_2_2_1 (seedDegree jetDegree)
open Research6966.HelperAvoidance (debitAt rect_avoiding)
open scoped Polynomial

noncomputable section

/-- Oriented rectangular avoidance in the full CRT row space (`evaluated Crt word s (N-1)`),
choosing the rectangle orientation after the prime jet factor `G` is known. -/
theorem avoiding {h N : ℕ} (hp : 0 < h) (hl : h ≤ 131070) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (s : Shape) (long short : ℕ) {G : Jet}
    (model : Research6966.HelperPhysicalModel.Model Crt G) (prime : Irreducible G)
    (slope : 0 < G.natDegree) (seeded : K1_14_2.UsesSeed G) (char : s.U < K1.p)
    {a b L0 nodes moment seed : ℕ} (aCap : a ≤ jetDegree G) (bCap : b ≤ G.natDegree)
    (physical : L0 ≤ Research6966.RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) model.raw)
    (lower : seed ≤ seedDegree G) (fits : long + short ≤ s.U) (small : s.B < K1.p)
    (nz : 0 < N) (wide : s.B * (131071 - h) ≤ N) (num : P1_7_1.nodeRows s ≤ nodes)
    (pole : P1_7_1.groupedPoleMoment s.B s.J ≤ moment)
    (positive : (long + 1) * (short + 1) * nodes + h * (long + short + 2) * moment +
      (∑ W ∈ range N, debitAt s h N W a b L0
        (Research6966.HelperAvoidance.rectSlots (side long short) (side 0 ((seed + 1) / 2)))) <
      (long + 1) * (short + 1) * shapeSum s (fun q j => N + j - q * (131071 - h))) :
    ∃ Q ∈ evaluated Crt word s (N - 1), ¬ G ∣ Q := by
  obtain ⟨u, w, usum, area, axis, slots⟩ := choose_native_rectangle G lower long short
  change KoalaRect.area u = (long + 1) * (short + 1) at area
  have slotEq : Research6966.HelperAvoidance.rectSlots u w =
      Research6966.HelperAvoidance.rectSlots (side long short) (side 0 ((seed + 1) / 2)) := slots
  have margin : KoalaRect.rectDebit h nodes moment u +
      (∑ W ∈ range N, debitAt s h N W a b L0 (Research6966.HelperAvoidance.rectSlots u w)) <
      KoalaRect.area u * shapeSum s (fun q j => N + j - q * (131071 - h)) := by
    simpa only [KoalaRect.rectDebit, area, usum, slotEq] using positive
  obtain ⟨Q, inside, avoid⟩ := rect_avoiding hp hl Crt word s u w model prime slope seeded char
    aCap bCap physical axis (usum.trans_le fits) small nz wide num pole margin
  exact ⟨Q, KoalaRect.rectEvaluated_le Crt word s (N - 1) u inside, avoid⟩

end
end Koala6974.Band74M.BankRealAxis

/-!
## `RectSource` - Fast Window-Covered Rectangular Avoidance for `OrdSource` / `MainHeads` / `Physical`
-/
namespace Koala6974.Band74M.RectSource
open Finset
open Koala6974.Band74M.BankNumbers (side choose_native_rectangle)
open K1_14 (Shape L Jet shapeSum)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2_2_2_1 (seedDegree jetDegree)
open Research6969.PhysicalWindow (Request Cover Rectangle covered rectangle_positive)
open Research6966.HelperWindowIntervals (box axis)
open Research6966.HelperAvoidance (debitAt rectSlots)
open scoped Polynomial

private theorem box_eq_side (U short : ℕ) : box U short = side (U - short) short := by
  funext i
  fin_cases i <;> rfl

private theorem axis_eq_side (seed : ℕ) : axis seed = side 0 seed := by
  funext i
  fin_cases i <;> rfl

private theorem rectSlots_mono_seed (long short s1 s2 : ℕ) (h : s1 ≤ s2) (k : ℕ) :
    rectSlots (side long short) (side 0 s2) k ≤ rectSlots (side long short) (side 0 s1) k := by
  have one : (1 : Fin 2) ≠ 0 := by decide
  unfold rectSlots
  split
  · rename_i h2
    have h1 : ∀ i, k * side 0 s1 i ≤ side long short i := by
      intro i
      exact (Nat.mul_le_mul_left k (by fin_cases i <;> simp [side, h])).trans (h2 i)
    rw [ite_eq_left h1]
    simp only [KoalaRect.area, side, one, ite_true, ite_false, Nat.mul_zero, Nat.sub_zero]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sub_le_sub_left (Nat.mul_le_mul_left k h) _) _)
  · exact Nat.zero_le _

noncomputable section

/-- Window-covered rectangular avoidance directly from `PhysicalWindow.Cover (Rectangle req short)`:
given a `PhysicalWindow.Compact.rectangleCover` proof, yields an avoiding row in
`evaluated Crt word req.shape (req.top h - 1)` for any prime `G` with `2 * req.seed - 1 ≤ seedDegree G`. -/
theorem avoiding_of_cover {req : Request} {short first last h : ℕ} {ends : List ℕ}
    (cover : Cover (Rectangle req short) last first ends)
    (lo : first ≤ h) (hi : h ≤ last)
    (hp : 0 < h) (hl : h ≤ 131070)
    (narrow : req.shape.J < 131071 - last)
    (width : req.shape.B * (131071 - first) ≤ req.top last)
    (nz : 0 < req.top last)
    (shortLe : short ≤ req.shape.U)
    (slopePos : 0 < req.slope)
    (rank : P3_7_1.BankOK req.bank)
    (char : req.shape.U < K1.p)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (model : Research6966.HelperPhysicalModel.Model Crt G)
    (prime : Irreducible G) (slope : 0 < G.natDegree) (seeded : K1_14_2.UsesSeed G)
    (aCap : req.jet ≤ jetDegree G) (bCap : req.slope ≤ G.natDegree)
    (physical : req.weight ≤ Research6966.RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) model.raw)
    (lower : 2 * req.seed - 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G ∣ Q := by
  obtain ⟨l, r, lh, hr, rlast, ok⟩ := covered cover lo hi
  have narrow_r : req.shape.J < 131071 - r := narrow.trans_le (Nat.sub_le_sub_left rlast _)
  have hpos := rectangle_positive req short hp lh hr narrow_r slopePos ok
  have top_mono : req.top last ≤ req.top h := by
    unfold Request.top Research6966.HelperWindowIntervals.cutoff
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hi)) _
  have wide_h : req.shape.B * (131071 - h) ≤ req.top h :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lo _)).trans (width.trans top_mono)
  have nz_h : 0 < req.top h := nz.trans_le top_mono
  have fits : req.shape.U - short + short ≤ req.shape.U := by omega
  have half : req.seed ≤ ((2 * req.seed - 1) + 1) / 2 := by omega
  have sum_mono :
      (∑ W ∈ range (req.top h), debitAt req.shape h (req.top h) W req.jet req.slope req.weight
        (rectSlots (side (req.shape.U - short) short) (side 0 (((2 * req.seed - 1) + 1) / 2)))) ≤
      (∑ W ∈ range (req.top h), debitAt req.shape h (req.top h) W req.jet req.slope req.weight
        (rectSlots (box req.shape.U short) (axis req.seed))) := by
    apply sum_le_sum
    intro W _
    rw [box_eq_side, axis_eq_side]
    unfold debitAt
    exact Nat.mul_le_mul_left _ (rectSlots_mono_seed (req.shape.U - short) short req.seed _ half _)
  have one : (1 : Fin 2) ≠ 0 := by decide
  have area_eq : KoalaRect.area (box req.shape.U short) = (req.shape.U - short + 1) * (short + 1) := by
    simp [KoalaRect.area, box_eq_side, side, one]
  have deb_eq : KoalaRect.rectDebit h req.bank.nodeRows req.bank.poleMoment (box req.shape.U short) =
      (req.shape.U - short + 1) * (short + 1) * req.bank.nodeRows +
      h * (req.shape.U - short + short + 2) * req.bank.poleMoment := by
    simp [KoalaRect.rectDebit, KoalaRect.area, box_eq_side, side, one]
  have margin :
      (req.shape.U - short + 1) * (short + 1) * req.bank.nodeRows +
      h * (req.shape.U - short + short + 2) * req.bank.poleMoment +
      (∑ W ∈ range (req.top h), debitAt req.shape h (req.top h) W req.jet req.slope req.weight
        (rectSlots (side (req.shape.U - short) short) (side 0 (((2 * req.seed - 1) + 1) / 2)))) <
      (req.shape.U - short + 1) * (short + 1) *
        shapeSum req.shape (fun q j => req.top h + j - q * (131071 - h)) := by
    rw [← deb_eq, ← area_eq]
    exact (Nat.add_le_add_left sum_mono _).trans_lt hpos
  exact Koala6974.Band74M.BankRealAxis.avoiding hp hl Crt word req.shape (req.shape.U - short) short
    model prime slope seeded char aCap bCap physical lower fits rank.moment.2 nz_h wide_h
    rank.nodes.le rank.moment.1 margin

end
end Koala6974.Band74M.RectSource

/-!
## `RectPower` - Oriented Rectangular `PowerExclusion` for Arbitrary `[lo, hi]` & `(long, short)`
-/
namespace Koala6974.Band74M.RectPower
open Finset Polynomial
open K1 (I p)
open K1_14 (Shape Equation FX L)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField SeedClosure)
open Research6966 _root_.Research6969
open KoalaRect (rectEvaluated rectCapacity rectDebit rectPower area)
open Research6969.PowerBox (boundGrade grade_le)
open Koala6974.Band74M.BankNumbers (side choose_native_rectangle)
open Module (finrank)
open scoped Classical

abbrev A : ℕ := 179691

/-- Rectangular `PowerExclusion` case with explicit `(long, short)` rectangle dimensions
(`long + short ≤ bank.shape.U`). -/
structure Case where
  bank : P1_7.Bank
  grade : ℕ
  graph : ℕ
  hits : ℕ
  weight : ℕ
  seed : ℕ
  long : ℕ
  short : ℕ

abbrev Case.shape (b : Case) : Shape := b.bank.shape
abbrev Case.N (b : Case) : ℕ := b.shape.m * A
abbrev Case.maxK (b : Case) : ℕ := b.shape.J + b.shape.B / b.grade + 1
abbrev Case.stepSeed (b : Case) : ℕ := (b.seed + 1) / 2
abbrev Case.rectArea (b : Case) : ℕ := (b.long + 1) * (b.short + 1)

def Case.rectDebitAt (b : Case) (h : ℕ) : ℕ :=
  b.rectArea * b.bank.nodeRows + h * (b.long + b.short + 2) * b.bank.poleMoment

def maxW (b : Case) (lo k : ℕ) : ℕ := b.N - 2 * lo * (k - 1) - 1

/-- Oriented rectangular residual cost at step `k`:
`lex(boundGrade (B - t*a) (J - t) (W - t*wt) step, J - t, e, k - t) * (long + 1) * (short + 1 - t * ⌈seed/2⌉)`. -/
def residual (step W B J e k t a wt long short stepSeed : ℕ) : ℕ :=
  if t * a ≤ B ∧ t ≤ J ∧ t * wt ≤ W ∧ t * stepSeed ≤ short then
    SpreadWindow.lex (boundGrade (B - t * a) (J - t) (W - t * wt) step) (J - t) e (k - t) *
      ((long + 1) * (short + 1 - t * stepSeed))
  else 0

private theorem residual_le {step W B J e k t a wt s H weight long short seed : ℕ}
    {u w axis : Fin 2 → ℕ}
    (pos : 0 < s) (hw : s ≤ step) (top : W ≤ H) (physical : weight ≤ wt)
    (w_le : ∀ i, w i ≤ axis i)
    (slots_eq : Koala6974.Band74M.BankNumbers.rectSlots u w =
      Koala6974.Band74M.BankNumbers.rectSlots (side long short) (side 0 ((seed + 1) / 2))) :
    PadeResidualBank.cost step W B J e k t a wt u axis ≤
      residual s H B J e k t a weight long short ((seed + 1) / 2) := by
  have one : (1 : Fin 2) ≠ 0 := by decide
  unfold PadeResidualBank.cost
  split
  · rename_i allowed
    obtain ⟨ba, jt, ww, axes⟩ := allowed
    have w_fit : ∀ i, t * w i ≤ u i := fun i => (Nat.mul_le_mul_left t (w_le i)).trans (axes i)
    have hslot := congrFun slots_eq t
    simp only [Koala6974.Band74M.BankNumbers.rectSlots, Koala6974.Band74M.BankNumbers.rectArea,
      ite_eq_left w_fit] at hslot
    have hshort : t * ((seed + 1) / 2) ≤ short := by
      by_contra hlt
      have hf : ¬ (∀ i, t * side 0 ((seed + 1) / 2) i ≤ side long short i) := by
        intro hall
        have := hall 1
        simp [side, one] at this
        exact hlt this
      rw [ite_eq_right hf] at hslot
      have hpos : 0 < (u 0 - t * w 0 + 1) * (u 1 - t * w 1 + 1) := by positivity
      omega
    have phys : t * weight ≤ W := (Nat.mul_le_mul_left t physical).trans ww
    rw [residual, ite_eq_left ⟨ba, jt, phys.trans top, hshort⟩]
    let b := boundGrade (B - t * a) (J - t) (H - t * weight) s
    rw [← sum_mul]
    apply Nat.mul_le_mul
    · refine (sum_le_sum (fun j hj => Nat.sub_le_sub_right (grade_le pos hw
        ((Nat.sub_le_sub_right top _).trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ physical) H))
        (Nat.lt_succ_iff.mp (mem_range.mp hj))) _)).trans ?_
      exact SpreadWindow.lex_ge b (J - t) e (k - t)
    · have hsub : ∀ i, u i - t * axis i + 1 ≤ u i - t * w i + 1 := fun i =>
        Nat.add_le_add_right (Nat.sub_le_sub_left (Nat.mul_le_mul_left t (w_le i)) _) 1
      have hprod : (u 0 - t * axis 0 + 1) * (u 1 - t * axis 1 + 1) ≤
          (u 0 - t * w 0 + 1) * (u 1 - t * w 1 + 1) :=
        Nat.mul_le_mul (hsub 0) (hsub 1)
      have hts : ∀ i, t * side 0 ((seed + 1) / 2) i ≤ side long short i := by
        intro i; fin_cases i <;> simp [side, one, hshort]
      rw [ite_eq_left hts] at hslot
      simp only [side, one, ite_true, ite_false, Nat.mul_zero, Nat.sub_zero] at hslot
      have hsub_eq : short - t * ((seed + 1) / 2) + 1 = short + 1 - t * ((seed + 1) / 2) := by omega
      rw [hsub_eq] at hslot
      exact hprod.trans_eq hslot
  · exact Nat.zero_le _

def caseCost (b : Case) (lo hi k : ℕ) : ℕ :=
  let W := maxW b lo k
  let cap := boundGrade b.shape.B b.shape.J W (131071 - hi)
  let t := Pade.layers b.graph b.hits cap b.shape.J k
  min (SpreadWindow.lex cap b.shape.J b.grade k * b.rectArea)
    (residual (131071 - hi) W b.shape.B b.shape.J b.grade k t b.graph b.weight b.long b.short b.stepSeed)

def total (b : Case) (lo hi : ℕ) : ℕ :=
  HelperWindowGrouping.sumCount (fun i => caseCost b lo hi (i + 1)) b.maxK

def due (b : Case) (h fee : ℕ) : ℕ :=
  b.rectDebitAt h + 2 * h * fee

def supply (b : Case) (h : ℕ) : ℕ :=
  b.rectArea * HelperWindowPrefix.volume b.N b.shape.B b.shape.J (131071 - h)

def Positive (b : Case) (lo hi : ℕ) : Prop :=
  due b lo (total b lo hi) < supply b lo ∧ due b hi (total b lo hi) < supply b hi

instance (b : Case) (lo hi : ℕ) : Decidable (Positive b lo hi) := by
  unfold Positive; infer_instance

/-- Standard entry using `Research6969.SpreadCatalogue` bank `(3000, 4184, 900, 530820)`. -/
def entry (e a off lower wt long short : ℕ) : Case :=
  ⟨⟨Research6969.SpreadCatalogue.shape, Research6969.SpreadCatalogue.nodes,
    Research6969.SpreadCatalogue.moment⟩, e, a, e - off, wt, lower, long, short⟩

/-- Compact terminal shape `(2978, 4145, 900, 340000)` for `Band2283`. -/
def shape391k : Shape := ⟨2978, 4145, 900, 340000⟩
def nodes391k : ℕ := 794969684312064
def moment391k : ℕ := 8121946626507

/-- Entry using the `Band2283` compact terminal bank `(2978, 4145, 900, 340000)`. -/
def entry391k (e a off lower wt long short : ℕ) : Case :=
  ⟨⟨shape391k, nodes391k, moment391k⟩, e, a, e - off, wt, lower, long, short⟩

private theorem supply_eq (b : Case) {h : ℕ} (narrow : b.shape.J < 131071 - h) :
    supply b h = b.rectArea * SpreadBucket.raw b.shape A h := by
  unfold supply SpreadBucket.raw
  rw [HelperWindowPrefix.volume_eq_shapeSum _ _ _ narrow]
  congr 2
  funext q j
  rw [Nat.mul_comm (131071 - h)]

theorem positive_height (b : Case) {lo hi h : ℕ} (left : lo ≤ h) (right : h ≤ hi)
    (hiD : hi ≤ 131071) (narrow : b.shape.J < 131071 - hi) (full : b.shape.B * (131071 - lo) ≤ b.N)
    (cert : Positive b lo hi) :
    due b h (total b lo hi) < b.rectArea * SpreadBucket.raw b.shape A h := by
  let fee := total b lo hi
  let B := (b.long + b.short + 2) * b.bank.poleMoment + 2 * fee
  have charge (t : ℕ) : due b t fee = b.rectArea * b.bank.nodeRows + t * B := by
    unfold due Case.rectDebitAt B; ring
  have source (t : ℕ) (l : lo ≤ t) (r : t ≤ hi) :
      b.rectArea * SpreadBucket.raw b.shape A t =
      b.rectArea * SpreadBucket.raw b.shape A lo + (t - lo) * (b.rectArea * SpreadBucket.slope b.shape) := by
    rw [SpreadBucket.raw_affine l (r.trans hiD) full]; ring
  obtain ⟨first, last⟩ := cert
  change due b lo fee < _ at first
  change due b hi fee < _ at last
  rw [charge, supply_eq b (narrow.trans_le (Nat.sub_le_sub_left (left.trans right) _))] at first
  rw [charge, supply_eq b narrow, source hi (left.trans right) le_rfl] at last
  rw [charge, source h left right]
  exact SpreadBucket.affine_pos left right first last

noncomputable section

/-- Oriented rectangular `PowerExclusion`: chooses the rectangle orientation `u` after `G` is
known (`choose_native_rectangle`), then runs `PadeResidualBank.concentration_rank` and
`KoalaRect.rectRankFloor` verbatim on `u`. -/
theorem excluded (b : Case) {lo hi h : ℕ} (hp : 0 < h) (left : lo ≤ h) (right : h ≤ hi)
    (hiD : hi < 131071) (narrow : b.shape.J < 131071 - hi)
    (full : b.shape.B * (131071 - lo) ≤ b.N) (size : b.N < p) (nonzero : 0 < b.N)
    (rank : P3_7_1.BankOK b.bank) (within : b.long + b.short ≤ b.shape.U) (ep : 0 < b.grade)
    (cert : Positive b lo hi) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {env : Shape} (fits : TerminalBanks.inside b.shape env) {parents : Finset Surface}
    (geo : ∀ q ∈ parents, Parent q) (pass : ∀ q ∈ parents, TerminalBanks.Pass Crt word A env q)
    {f : Equation} (pr : ProjectedProduct parents f) (grade : b.grade ≤ f.natDegree)
    {G : Pade.Row SeedField} (gp : G.primitive) (eq : G.graphDegree = b.graph)
    (native : PadeNativeQuotient.Native G)
    (physical : HelperPhysicalModel.Model Crt native.poly)
    (wt : b.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) physical.raw)
    (seed : b.seed ≤ K1_14_2_2_2_1.seedDegree native.poly)
    (ys : Finset SeedClosure) (v : SeedClosure → SeedClosure) (num : ys.card = b.hits)
    (many : 2 * b.graph - 1 < b.hits)
    (sheets : ∀ y ∈ ys, (∃ q ∈ parents, K1_14_3.OnSeedFibre q y (v y)) ∧
      (G.map (algebraMap SeedField SeedClosure)).err v y = 0) : False := by
  classical
  obtain ⟨u, w, usum, uarea, w_le, slots_eq⟩ := choose_native_rectangle native.poly seed b.long b.short
  have uwithin : u 0 + u 1 ≤ b.shape.U := usum.trans_le within
  have area_eq : area u = b.rectArea := uarea
  obtain ⟨M, same⟩ := SharedPhysicalModel.compatible Crt gp native physical
  let F := fun W => finrank FX (rectEvaluated Crt word b.shape W u)
  have hl : h ≤ 131070 := by omega
  have step : 0 < 131071 - hi := by omega
  have sw : 131071 - hi ≤ 131071 - h := Nat.sub_le_sub_left right _
  have wp : 0 < 131071 - h := step.trans_le sw
  have basis : K1_14_1.rawWidthCond h b.shape (b.N - 1) := by
    intro q hq j _
    rw [Nat.sub_add_cancel nonzero]
    exact (Nat.mul_le_mul hq (Nat.sub_le_sub_left left _)).trans (full.trans (Nat.le_add_right ..))
  have floor := KoalaRect.rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word b.shape (b.N - 1)
    u uwithin rank.moment.2 basis rank.nodes.le rank.moment.1
  rw [Nat.sub_add_cancel nonzero] at floor
  have lex (W : ℕ) (hw : W < b.N) : F W ≤ rectCapacity A h b.shape b.grade u (fun _ => 0) W := by
    apply KoalaRect.rectCutoff_finrank_le _ _ _ _ _ _ _ _ pr.primitive.ne_zero grade wp ep
    · intro P hP; exact K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word b.shape W u hP)
    · intro P hP; exact KoalaRect.rectEvaluated_axis Crt word hP
    · intro P hP hn; exact P0_10_1.leading_bound hp hl Crt word b.shape W P (KoalaRect.rectEvaluated_le Crt word b.shape W u hP) hn
    · intro P hP hn; exact KoalaRect.rectDivides hp Crt word A b.shape u size geo (fun q hq => pass q hq _ fits) pr hw hP hn
    · intro z; simpa [KoalaRect.rectSlots, area] using KoalaRect.rectSlots_antitone u (KoalaRect.axisDegree f) (Nat.zero_le z)
  have live (W : ℕ) (hw : W < b.N) : F W ≤ caseCost b lo hi (rectPower A h b.shape W) := by
    let k := rectPower A h b.shape W
    let r := (b.N - 1 - W) / (2 * h)
    have kr : k = r + 1 := Nat.add_comm ..
    have div : r * (2 * h) ≤ b.N - 1 - W := Nat.div_mul_le_self ..
    have issued : W + 2 * h * r < b.N := by rw [Nat.mul_comm (2 * h) r]; omega
    have rangeW : W ≤ maxW b lo k := by
      unfold maxW; rw [kr, Nat.add_sub_cancel]
      have lower := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 left)
      omega
    let cap := boundGrade b.shape.B b.shape.J (maxW b lo k) (131071 - hi)
    apply le_min
    · have hlx := (lex W hw).trans (SpreadWindow.rect_lex A h b.grade k W cap b.shape u wp ep rfl
        (fun j hj => grade_le step sw rangeW hj))
      simpa only [area_eq] using hlx
    · have upper : min b.shape.B ((W + b.shape.J) / (131071 - h)) ≤ cap := by
        let n := min b.shape.B ((W + b.shape.J) / (131071 - h))
        have l : n * (131071 - h) ≤ W + b.shape.J := (Nat.le_div_iff_mul_le wp).mp (min_le_right ..)
        exact le_min (min_le_left ..) ((Nat.le_div_iff_mul_le step).mpr
          (((Nat.mul_le_mul_left n sw).trans l).trans (Nat.add_le_add_right rangeW _)))
      have safe : r + 1 < p := by have le : r ≤ b.N - 1 - W := Nat.div_le_self ..; omega
      have ord : 2 * G.graphDegree - 1 < ys.card := by rwa [eq, num]
      have hraw := PadeResidualBank.concentration_rank hp hl Crt word u fits safe issued geo pass pr
        grade gp M native ys v sheets ord cap upper
      rw [eq, num, ← kr, same] at hraw
      exact hraw.trans (residual_le step sw rangeW wt w_le slots_eq)
  have cap := SpreadBucket.sum_by_order (scale := 1) (K := b.maxK) hp F (caseCost b lo hi)
    (fun W hw _ => by simpa only [one_mul] using live W hw)
    (fun W hw far => Nat.eq_zero_of_le_zero ((lex W hw).trans_eq (SpreadWindow.rect_zero A h b.grade W b.shape u wp ep far)))
  have sum_eq : (∑ k ∈ range b.maxK, caseCost b lo hi (k + 1)) = total b lo hi :=
    (HelperWindowGrouping.sumCount_eq ..).symm
  rw [one_mul, sum_eq] at cap
  have deb_eq : rectDebit h b.bank.nodeRows b.bank.poleMoment u = b.rectDebitAt h := by
    simp only [rectDebit, Case.rectDebitAt, area_eq, usum]
  change area u * SpreadBucket.raw b.shape A h ≤ rectDebit h b.bank.nodeRows b.bank.poleMoment u + ∑ W ∈ range b.N, F W at floor
  rw [area_eq, deb_eq] at floor
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left cap _)))
    (positive_height b left right hiD.le narrow full cert)

/-- Drop-in rectangular replacement for `Band2327.PowerSheets.prohibit_on` on any window
`[firstHeight, lastHeight] ⊆ [2277, 2290]` using `SpreadCatalogue.shape` (`(2978, 4145, 900, 530820)`). -/
theorem prohibit_on {firstHeight lastHeight e a off lower wt long short : ℕ} {ends : List ℕ}
    (checked : Research6969.PhysicalWindow.Cover (Positive (entry e a off lower wt long short))
      lastHeight firstHeight ends)
    (start : 2277 ≤ firstHeight) (finish : lastHeight ≤ 2290)
    (within : long + short ≤ 530820)
    (ep : 0 < e) (many : 2 * a - 1 < e - off) {h} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) (S : Finset Surface) (has : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word A Research6969.SpreadCatalogue.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (degree : e ≤ f.natDegree)
    {G : Pade.Row SeedField} (native : PadeNativeQuotient.Native G) (gp : G.primitive)
    (grade : G.graphDegree = a)
    (physical : HelperPhysicalModel.Model Crt native.poly)
    (weight : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) physical.raw)
    (seed : lower ≤ K1_14_2_2_2_1.seedDegree native.poly)
    (control : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (off + a)) :
    False := by
  classical
  obtain ⟨f', T, v, pr, size, sheets⟩ := Pade.Native.projected_sheets S has geo
  let on := T.filter (fun y => (G.map (algebraMap SeedField Pade.Native.Sep)).err v y = 0)
  let away := T \ on
  have miss := control away v (by
    intro y hy
    obtain ⟨mem, bad⟩ := mem_sdiff.mp hy
    exact ⟨sheets y mem, fun zero => bad (mem_filter.mpr ⟨mem, zero⟩)⟩)
  rw [Pade.Row.degree_map, grade] at miss
  have total : on.card + away.card = T.card := by
    rw [Nat.add_comm]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have sz : e ≤ T.card := degree.trans_eq ((NearTerminal.same_degree whole pr).trans size.symm)
  obtain ⟨kept, sub, keepSize⟩ := exists_subset_card_eq (show e - off ≤ on.card by omega)
  let emb : Pade.Native.Sep →+* SeedClosure := (separableClosure SeedField SeedClosure).val.toRingHom
  let pts := kept.image emb
  let velocity (z : SeedClosure) := if H : ∃ y ∈ kept, emb y = z then emb (v H.choose) else 0
  have atPoint y (hy : y ∈ kept) : velocity (emb y) = emb (v y) := by
    have H : ∃ z ∈ kept, emb z = emb y := ⟨y, hy, rfl⟩
    simp only [velocity, dite_eq_left H, emb.injective H.choose_spec.2]
  have n : pts.card = e - off := (card_image_of_injective _ emb.injective).trans keepSize
  let b := entry e a off lower wt long short
  have rank : P3_7_1.BankOK b.bank :=
    ⟨Research6969.SpreadCatalogue.node_eq, Research6969.SpreadCatalogue.pole_cap,
      by change 4184 < K1.p; decide⟩
  obtain ⟨l, r, first, lh, hr, rhi, pos⟩ := Research6969.PhysicalWindow.covered_from checked lo hi
  have wide : b.shape.B * (131071 - l) ≤ b.N := by
    change 4184 * (131071 - l) ≤ 3000 * 179691
    exact (Nat.mul_le_mul_left 4184 (Nat.sub_le_sub_left (start.trans first) _)).trans (by decide)
  have narrow : b.shape.J < 131071 - r := by change 900 < 131071 - r; omega
  have fits : TerminalBanks.inside b.shape Research6969.SpreadCatalogue.shape := by
    change 0 < 3000 ∧ 4184 ≤ 4184 ∧ 900 ≤ 900 ∧ 530820 ≤ 530820
    decide
  refine excluded b (by omega) lh hr (by omega) narrow wide
    (by change 3000 * 179691 < K1.p; decide) (by change 0 < 3000 * 179691; decide)
    rank within ep pos Crt word fits geo pass whole degree gp grade native
    physical weight seed pts velocity n many ?_
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  obtain ⟨tz, ok⟩ := mem_filter.mp (sub hz)
  rw [atPoint z hz]
  refine ⟨(Pade.Native.sheets_iff S z (v z)).mp (sheets z tz), ?_⟩
  change (G.a.map (algebraMap SeedField SeedClosure)).eval (emb z) * velocity (emb z) -
    (G.b.map (algebraMap SeedField SeedClosure)).eval (emb z) = 0
  rw [atPoint z hz]
  have lifted (Q : Polynomial SeedField) :
      emb ((Q.map (algebraMap SeedField Pade.Native.Sep)).eval z) =
        (Q.map (algebraMap SeedField SeedClosure)).eval (emb z) := by
    rw [eval_map, eval_map]
    exact (Polynomial.aeval_algHom_apply (separableClosure SeedField SeedClosure).val z Q).symm
  have law := congrArg emb ok
  simp only [Pade.Row.err, Pade.Row.map, map_sub, map_mul, map_zero] at law
  rwa [lifted, lifted] at law

private theorem node_cap_391k : P1_7_1.nodeRows shape391k = nodes391k := by
  have rank := P1_7_1_2.six_nodeRows shape391k (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (shape391k.m - 2 * shape391k.J) shape391k.J = 6 * nodes391k := by decide
  rw [closed] at rank
  omega

private theorem pole_cap_391k : P1_7_1.groupedPoleMoment shape391k.B shape391k.J ≤ moment391k :=
  _root_.ZPoleFast.certified_of_fast 4145 900 8121946626507 (by decide) (by decide +kernel)

/-- Oriented rectangular `PowerExclusion` on `shape391k = (2978, 4145, 900, 340000)`. -/
theorem prohibit_on_391k {firstHeight lastHeight e a off lower wt long short : ℕ} {ends : List ℕ}
    (checked : Research6969.PhysicalWindow.Cover (Positive (entry391k e a off lower wt long short))
      lastHeight firstHeight ends)
    (start : 2277 ≤ firstHeight) (finish : lastHeight ≤ 2290)
    (within : long + short ≤ 340000)
    (ep : 0 < e) (many : 2 * a - 1 < e - off) {h} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) (S : Finset Surface) (has : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word A shape391k q)
    {f : Equation} (whole : ProjectedProduct S f) (degree : e ≤ f.natDegree)
    {G : Pade.Row SeedField} (native : PadeNativeQuotient.Native G) (gp : G.primitive)
    (grade : G.graphDegree = a)
    (physical : HelperPhysicalModel.Model Crt native.poly)
    (weight : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) physical.raw)
    (seed : lower ≤ K1_14_2_2_2_1.seedDegree native.poly)
    (control : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (off + a)) :
    False := by
  classical
  obtain ⟨f', T, v, pr, size, sheets⟩ := Pade.Native.projected_sheets S has geo
  let on := T.filter (fun y => (G.map (algebraMap SeedField Pade.Native.Sep)).err v y = 0)
  let away := T \ on
  have miss := control away v (by
    intro y hy
    obtain ⟨mem, bad⟩ := mem_sdiff.mp hy
    exact ⟨sheets y mem, fun zero => bad (mem_filter.mpr ⟨mem, zero⟩)⟩)
  rw [Pade.Row.degree_map, grade] at miss
  have total : on.card + away.card = T.card := by
    rw [Nat.add_comm]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have sz : e ≤ T.card := degree.trans_eq ((NearTerminal.same_degree whole pr).trans size.symm)
  obtain ⟨kept, sub, keepSize⟩ := exists_subset_card_eq (show e - off ≤ on.card by omega)
  let emb : Pade.Native.Sep →+* SeedClosure := (separableClosure SeedField SeedClosure).val.toRingHom
  let pts := kept.image emb
  let velocity (z : SeedClosure) := if H : ∃ y ∈ kept, emb y = z then emb (v H.choose) else 0
  have atPoint y (hy : y ∈ kept) : velocity (emb y) = emb (v y) := by
    have H : ∃ z ∈ kept, emb z = emb y := ⟨y, hy, rfl⟩
    simp only [velocity, dite_eq_left H, emb.injective H.choose_spec.2]
  have n : pts.card = e - off := (card_image_of_injective _ emb.injective).trans keepSize
  let b := entry391k e a off lower wt long short
  have rank : P3_7_1.BankOK b.bank :=
    ⟨node_cap_391k, pole_cap_391k, by change 4145 < K1.p; decide⟩
  obtain ⟨l, r, first, lh, hr, rhi, pos⟩ := Research6969.PhysicalWindow.covered_from checked lo hi
  have wide : b.shape.B * (131071 - l) ≤ b.N := by
    change 4145 * (131071 - l) ≤ 2978 * 179691
    exact (Nat.mul_le_mul_left 4145 (Nat.sub_le_sub_left (start.trans first) _)).trans (by decide)
  have narrow : b.shape.J < 131071 - r := by change 900 < 131071 - r; omega
  have fits : TerminalBanks.inside b.shape shape391k := by
    change 0 < 2978 ∧ 4145 ≤ 4145 ∧ 900 ≤ 900 ∧ 340000 ≤ 340000
    decide
  refine excluded b (by omega) lh hr (by omega) narrow wide
    (by change 2978 * 179691 < K1.p; decide) (by change 0 < 2978 * 179691; decide)
    rank within ep pos Crt word fits geo pass whole degree gp grade native
    physical weight seed pts velocity n many ?_
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  obtain ⟨tz, ok⟩ := mem_filter.mp (sub hz)
  rw [atPoint z hz]
  refine ⟨(Pade.Native.sheets_iff S z (v z)).mp (sheets z tz), ?_⟩
  change (G.a.map (algebraMap SeedField SeedClosure)).eval (emb z) * velocity (emb z) -
    (G.b.map (algebraMap SeedField SeedClosure)).eval (emb z) = 0
  rw [atPoint z hz]
  have lifted (Q : Polynomial SeedField) :
      emb ((Q.map (algebraMap SeedField Pade.Native.Sep)).eval z) =
        (Q.map (algebraMap SeedField SeedClosure)).eval (emb z) := by
    rw [eval_map, eval_map]
    exact (Polynomial.aeval_algHom_apply (separableClosure SeedField SeedClosure).val z Q).symm
  have law := congrArg emb ok
  simp only [Pade.Row.err, Pade.Row.map, map_sub, map_mul, map_zero] at law
  rwa [lifted, lifted] at law


/-- Parametric entry for any inner bank `bk` inside `shape391k` (`⟨2978, 4145, 900, 340000⟩`). -/
def entryOfBank (bk : P1_7.Bank) (e a off lower wt long short : ℕ) : Case :=
  ⟨bk, e, a, e - off, wt, lower, long, short⟩

theorem prohibit_on_bank {bk : P1_7.Bank} (rank : P3_7_1.BankOK bk)
    (fits : TerminalBanks.inside bk.shape shape391k)
    {first last e a off lower wt long short : ℕ} {ends : List ℕ}
    (checked : Research6969.PhysicalWindow.Cover
      (Positive (entryOfBank bk e a off lower wt long short)) last first ends)
    (start : 2277 ≤ first) (stop : last ≤ 2290)
    (within : long + short ≤ bk.shape.U)
    (ep : 0 < e) (many : 2 * a - 1 < e - off)
    (hwide0 : bk.shape.B * (131071 - 2277) ≤ bk.shape.m * 179691)
    (hJsmall : bk.shape.J < 131071 - 2290)
    (hNsmall : bk.shape.m * 179691 < K1.p)
    (hNpos : 0 < bk.shape.m * 179691)
    {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : first ≤ h) (hi : h ≤ last)
    (S : Finset Surface) (has : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179691 shape391k q)
    {f : Equation} (whole : ProjectedProduct S f) (degree : e ≤ f.natDegree)
    {G : Pade.Row SeedField} (native : PadeNativeQuotient.Native G) (gp : G.primitive)
    (grade : G.graphDegree = a)
    (physical : HelperPhysicalModel.Model Crt native.poly)
    (weight : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) physical.raw)
    (seed : lower ≤ K1_14_2_2_2_1.seedDegree native.poly)
    (control : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (off + a)) :
    False := by
  classical
  obtain ⟨f', T, v, pr, size, sheets⟩ := Pade.Native.projected_sheets S has geo
  let on := T.filter (fun y => (G.map (algebraMap SeedField Pade.Native.Sep)).err v y = 0)
  let away := T \ on
  have miss := control away v (by
    intro y hy
    obtain ⟨mem, bad⟩ := mem_sdiff.mp hy
    exact ⟨sheets y mem, fun zero => bad (mem_filter.mpr ⟨mem, zero⟩)⟩)
  rw [Pade.Row.degree_map, grade] at miss
  have total : on.card + away.card = T.card := by
    rw [Nat.add_comm]; exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have sz : e ≤ T.card := degree.trans_eq ((NearTerminal.same_degree whole pr).trans size.symm)
  obtain ⟨kept, sub, keepSize⟩ := exists_subset_card_eq (show e - off ≤ on.card by omega)
  let emb : Pade.Native.Sep →+* SeedClosure := (separableClosure SeedField SeedClosure).val.toRingHom
  let pts := kept.image emb
  let velocity (z : SeedClosure) := if H : ∃ y ∈ kept, emb y = z then emb (v H.choose) else 0
  have atPoint y (hy : y ∈ kept) : velocity (emb y) = emb (v y) := by
    have H : ∃ z ∈ kept, emb z = emb y := ⟨y, hy, rfl⟩
    simp only [velocity, dite_eq_left H, emb.injective H.choose_spec.2]
  have n : pts.card = e - off := (card_image_of_injective _ emb.injective).trans keepSize
  let b := entryOfBank bk e a off lower wt long short
  obtain ⟨l, r, first', lh, hr, rhi, pos⟩ := Research6969.PhysicalWindow.covered_from checked lo hi
  have wide : b.shape.B * (131071 - l) ≤ b.N :=
    (Nat.mul_le_mul_left bk.shape.B (Nat.sub_le_sub_left (start.trans first') _)).trans hwide0
  have narrow : b.shape.J < 131071 - r := by
    change bk.shape.J < 131071 - r; omega
  refine excluded b (by omega) lh hr (by omega) narrow wide hNsmall hNpos
    rank within ep pos Crt word fits geo pass whole degree gp grade native
    physical weight seed pts velocity n many ?_
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  obtain ⟨tz, ok⟩ := mem_filter.mp (sub hz)
  rw [atPoint z hz]
  refine ⟨(Pade.Native.sheets_iff S z (v z)).mp (sheets z tz), ?_⟩
  change (G.a.map (algebraMap SeedField SeedClosure)).eval (emb z) * velocity (emb z) -
    (G.b.map (algebraMap SeedField SeedClosure)).eval (emb z) = 0
  rw [atPoint z hz]
  have lifted (Q : Polynomial SeedField) :
      emb ((Q.map (algebraMap SeedField Pade.Native.Sep)).eval z) =
        (Q.map (algebraMap SeedField SeedClosure)).eval (emb z) := by
    rw [eval_map, eval_map]
    exact (Polynomial.aeval_algHom_apply (separableClosure SeedField SeedClosure).val z Q).symm
  have law := congrArg emb ok
  simp only [Pade.Row.err, Pade.Row.map, map_sub, map_mul, map_zero] at law
  rwa [lifted, lifted] at law

end
end Koala6974.Band74M.RectPower

end Band74M
