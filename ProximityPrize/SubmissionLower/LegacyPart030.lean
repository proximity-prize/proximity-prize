import ProximityPrize.SubmissionLower.LegacyPart005
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Symbolic.CurveCertificate
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Local.Coordinates
import ArkLib.ToMathlib.LinearAlgebra.ShiftedPolynomialKernelHeight
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Symbolic.LocalRank
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import ArkLib.ToMathlib.RingTheory.Nullstellensatz.FiniteZeroLocus
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertAlgHom
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Ring.Equiv

set_option Elab.async true

section GroupLegacyPart006
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Koala73
open Finset
noncomputable section
abbrev Jet (d : ℕ) := Fin (d+1) → ℕ
def deg {d : ℕ} (e : Jet d) := ∑ i, e i
def wt {d : ℕ} (e : Jet d) := ∑ i, e i * i.val
def grade (d q : ℕ) : Finset (Jet d) :=
  (Fintype.piFinset (fun _ => range (q+1))).filter (fun e => deg e = q)
variable {d q r : ℕ}
@[simp] theorem mem_grade {e : Jet d} : e ∈ grade d q ↔ deg e = q := by
  rw [grade, mem_filter]
  refine ⟨And.right, fun h => ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_,h⟩⟩
  have hh : e i ≤ deg e := single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega
theorem grade_zero (d : ℕ) : grade d 0 = {0} := by
  ext e
  rw [mem_grade, mem_singleton]
  refine ⟨fun h => funext fun i => ?_, fun h => by simp [h,deg]⟩
  have hh : e i ≤ deg e := single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact Nat.eq_zero_of_le_zero (hh.trans h.le)
def mass (d q v : ℕ) : ℕ := ∑ e ∈ grade d q, (v - wt e)
@[simp] theorem mass_qzero (d v : ℕ) : mass d 0 v = v := by
  simp [mass,grade_zero,wt]
@[simp] theorem mass_dzero (q v : ℕ) : mass 0 q v = v := by
  have hh : grade 0 q = {fun _ => q} := by
    ext e
    rw [mem_grade, mem_singleton]
    change (∑ i : Fin 1, e i) = q ↔ (e : Fin 1 → ℕ) = _
    rw [Fin.sum_univ_one]
    refine ⟨fun h => funext fun i => ?_, fun h => by rw [h]⟩
    have h0 : i = 0 := by omega
    exact (congrArg e h0).trans h
  simp [mass,hh,wt]
private def appendJet (e : Jet d) (k : ℕ) : Jet (d+1) := Fin.snoc e k
private def dropJet (e : Jet (d+1)) : Jet d := fun i => e i.castSucc
@[simp] private lemma drop_append (e : Jet d) (k : ℕ) : dropJet (appendJet e k) = e := by
  ext i
  simp [dropJet,appendJet]
@[simp] private lemma last_append (e : Jet d) (k : ℕ) :
    appendJet e k (Fin.last (d+1)) = k := by simp [appendJet]
@[simp] private lemma append_drop (e : Jet (d+1)) :
    appendJet (dropJet e) (e (Fin.last (d+1))) = e := by
  ext i
  induction i using Fin.lastCases <;> simp [appendJet,dropJet]
@[simp] private lemma deg_append (e : Jet d) (k : ℕ) :
    deg (appendJet e k) = deg e + k := by
  simp [deg,Fin.sum_univ_castSucc,appendJet]
@[simp] private lemma wt_append (e : Jet d) (k : ℕ) :
    wt (appendJet e k) = wt e + k * (d+1) := by
  unfold wt
  rw [Fin.sum_univ_castSucc]
  simp [appendJet]
private lemma deg_drop_add (e : Jet (d+1)) :
    deg (dropJet e) + e (Fin.last (d+1)) = deg e := by
  rw [← deg_append,append_drop]
theorem mass_step (d q v : ℕ) :
    mass (d+1) (q+1) v = mass d (q+1) v + mass (d+1) q (v-(d+1)) := by
  let last := Fin.last (d+1)
  unfold mass
  rw [← sum_filter_add_sum_filter_not _ (fun e => e last = 0)]
  congr 1
  · refine sum_bij' (fun e _ => dropJet e) (fun e _ => appendJet e 0) ?_ ?_ ?_ ?_ ?_
    · intro e h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      simp [mem_grade,←mem_grade.mp h1,←deg_drop_add e,show e (Fin.last (d+1)) = 0 from h2]
    · intro e h
      simp [mem_filter,mem_grade.mp h,last]
    · intro e h
      rw [← (mem_filter.mp h).2]
      exact append_drop e
    · intro e _
      simp
    · intro e h
      have hw := wt_append (dropJet e) (e last)
      rw [show appendJet (dropJet e) (e last) = e from append_drop e, (mem_filter.mp h).2] at hw
      simp [hw]
  · let dec : Jet (d+1) → Jet (d+1) := fun e => appendJet (dropJet e) (e last - 1)
    let inc : Jet (d+1) → Jet (d+1) := fun e => appendJet (dropJet e) (e last + 1)
    have deq (e : Jet (d+1)) : deg (dropJet e) + e last = deg e := deg_drop_add e
    refine sum_bij' (fun e _ => dec e) (fun e _ => inc e) ?_ ?_ ?_ ?_ ?_
    · intro e h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      have a := mem_grade.mp h1
      have := deq e
      simp only [mem_grade,dec,deg_append]
      omega
    · intro e h
      have a := mem_grade.mp h
      have := deq e
      refine mem_filter.mpr ⟨?_,by simp [inc,last]⟩
      simp only [mem_grade,inc,deg_append]
      omega
    · intro e h
      have hn : 0 < e (Fin.last (d+1)) := Nat.pos_of_ne_zero (mem_filter.mp h).2
      simp only [dec,inc,last,drop_append,last_append,Nat.sub_add_cancel hn,append_drop]
    · intro e _
      simp [dec,inc,last]
    · intro e h
      have hn : 0 < e last := Nat.pos_of_ne_zero (mem_filter.mp h).2
      have hw := wt_append (dropJet e) (e last)
      rw [show appendJet (dropJet e) (e last) = e from append_drop e] at hw
      have hv : wt e = wt (dec e) + (d+1) := by
        simp only [dec,wt_append,hw,Nat.sub_mul,one_mul]
        have := Nat.mul_le_mul_right (d+1) hn
        omega
      rw [hv,add_comm (wt (dec e)),Nat.sub_sub]
end
end Koala73
end

section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Koala73
open Finset
def boxDiff : ℕ → ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, _, U, v => U v
  | d+1, q, U, v => boxDiff d q U v - boxDiff d q U (v - (q+d+1))
private lemma box_low (d q : ℕ) (U : ℕ → ℤ) (v : ℕ) :
    boxDiff (d+1) q U v =
      boxDiff d (q+1) U v - boxDiff d (q+1) U (v-(q+1)) := by
  induction d generalizing v with
  | zero => simp [boxDiff]
  | succ d ih =>
    rw [boxDiff, ih, ih]
    conv_rhs => rw [boxDiff,boxDiff]
    rw [show q+(d+1)+1 = q+1+d+1 by omega,
        show v-(q+1+d+1)-(q+1) = v-(q+1)-(q+1+d+1) by omega]
    ring
private lemma box_shift (d q r V : ℕ) (U W : ℕ → ℤ)
    (step : ∀ v ≤ V, U v - U (v - r) = W v) (v : ℕ) (hv : v ≤ V) :
    boxDiff d q U v - boxDiff d q U (v-r) = boxDiff d q W v := by
  induction d generalizing v with
  | zero => exact step v hv
  | succ d ih =>
    rw [boxDiff,boxDiff,boxDiff,← ih v hv,← ih _ (Nat.le_trans (Nat.sub_le v _) hv)]
    rw [show v - r - (q+d+1) = v - (q+d+1) - r by omega]
    ring
structure TableOK (U : ℕ → ℕ → ℕ) (D V : ℕ) : Prop where
  base : ∀ v ≤ V, U 0 v = v
  step : ∀ d < D, ∀ v ≤ V, U (d+1) v = U d v + U (d+1) (v-(d+1))
def readBox (U : ℕ → ℕ → ℕ) (d q v : ℕ) : ℕ :=
  (boxDiff d q (fun r => (U d r : ℤ)) v).toNat
theorem TableOK.correct {U : ℕ → ℕ → ℕ} {D V : ℕ} (hu : TableOK U D V)
    (d q v : ℕ) (hd : d ≤ D) (hv : v ≤ V) :
    boxDiff d q (fun r => (U d r : ℤ)) v = (mass d q v : ℤ) := by
  induction d generalizing q v with
  | zero => simp [boxDiff,hu.base v hv]
  | succ d ih =>
    let A := fun r => (U (d+1) r : ℤ)
    let B := fun r => (U d r : ℤ)
    have st (r : ℕ) (hr : r ≤ V) : A r - A (r-(d+1)) = B r := by
      dsimp [A,B]
      have := hu.step d hd r hr
      omega
    change boxDiff (d+1) q A v = _
    induction q generalizing v with
    | zero =>
      rw [boxDiff,zero_add,box_shift d 0 (d+1) V A B st v hv,ih 0 v (by omega) hv]
      simp
    | succ q hq =>
      rw [mass_step, Nat.cast_add,← hq (v - (d+1)) (by omega),← ih (q+1) v (by omega) hv]
      rw [boxDiff,box_low d q,← box_shift d (q+1) (d+1) V A B st v hv]
      rw [show v - (d+1) - (q+1) = v - (q+1+d+1) by omega]
      ring
theorem TableOK.read {U : ℕ → ℕ → ℕ} {D V : ℕ} (hu : TableOK U D V)
    (d q v : ℕ) (hd : d ≤ D) (hv : v ≤ V) : readBox U d q v = mass d q v := by
  unfold readBox
  rw [hu.correct d q v hd hv, Int.toNat_natCast]
def slice (d q W : ℕ) := (grade d q).filter (fun e => wt e ≤ W)
@[simp] lemma mem_slice {d q W : ℕ} {e : Jet d} :
    e ∈ slice d q W ↔ deg e = q ∧ wt e ≤ W := by simp [slice]
theorem mass_succ (d q W : ℕ) :
    mass d q (W+1) = mass d q W + (slice d q W).card := by
  unfold mass slice
  rw [Finset.card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split <;> omega
theorem source_bill (d q W J : ℕ) :
    (∑ e ∈ slice d q W, (J + wt e - W)) =
    J * (slice d q W).card + mass d q (W-J) - mass d q W := by
  have on (r : ℕ) (hr : r ≤ W) :
      mass d q r = ∑ e ∈ slice d q W, (r - wt e) := by
    unfold mass slice
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro i hi hn
    have h : ¬wt i ≤ W := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    omega
  rw [on (W-J) (Nat.sub_le _ _),on W le_rfl]
  have h : (∑ e ∈ slice d q W, (J + wt e - W)) + (∑ e ∈ slice d q W, (W-wt e)) =
      J * (slice d q W).card + ∑ e ∈ slice d q W, (W-J-wt e) := by
    rw [Nat.mul_comm J,←smul_eq_mul,←Finset.sum_const,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro e he
    have := (mem_slice.mp he).2
    omega
  omega
end Koala73
end

section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Koala73
open Finset
noncomputable section
def srcCost (d W B L K : ℕ) :=
  ∑ q ∈ range (B+1), (slice d q W).card * (L-K*q)
end
def sumNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumNat f n + f n
lemma sumNat_eq (f : ℕ → ℕ) (n : ℕ) : sumNat f n = ∑ q ∈ range n, f q := by
  induction n with
  | zero => simp [sumNat]
  | succ _ ih => rw [sumNat,ih,sum_range_succ]
def allNat (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allNat f n
theorem allNat_get {f : ℕ → Bool} {n : ℕ} (h : allNat f n) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allNat,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h'
    · exact h.1
    · exact ih h.2 h'
def tableCheck (U : ℕ → ℕ → ℕ) (D V : ℕ) :=
  allNat (fun v => U 0 v == v) (V+1) &&
  allNat (fun d => allNat (fun v =>
    U (d+1) v == U d v + U (d+1) (v-(d+1))) (V+1)) D
theorem tableOK_of_check {U : ℕ → ℕ → ℕ} {D V : ℕ} (h : tableCheck U D V) :
    TableOK U D V := by
  rw [tableCheck,Bool.and_eq_true] at h
  constructor
  · intro v hv
    exact beq_iff_eq.mp (allNat_get h.1 v (by omega))
  · intro d hd v hv
    exact beq_iff_eq.mp (allNat_get (allNat_get h.2 d hd) v (by omega))
def fastCard (U : ℕ → ℕ → ℕ) (d q W : ℕ) :=
  readBox U d q (W+1) - readBox U d q W
def fastSource (U : ℕ → ℕ → ℕ) (d W B L K : ℕ) :=
  sumNat (fun q => fastCard U d q W * (L-K*q)) (B+1)
variable {U : ℕ → ℕ → ℕ} {d W V B m : ℕ}
lemma fastCard_eq (hu : TableOK U d V) (hW : W < V) (q : ℕ) :
    fastCard U d q W = (slice d q W).card := by
  rw [fastCard,hu.read _ _ _ le_rfl hW,hu.read _ _ _ le_rfl hW.le,mass_succ]
  omega
lemma fastSource_eq (hu : TableOK U d V) (hW : W < V) (B L K : ℕ) :
    fastSource U d W B L K = srcCost d W B L K := by
  simp only [fastSource,sumNat_eq,fastCard_eq hu hW,srcCost]
end Koala73
end

section
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Koala73
open Finset PolynomialDifferential ReedSolomon.HiddenDerivative
abbrev InExp (d : ℕ) := JetVariable d →₀ ℕ
abbrev OutExp (d : ℕ) := LocalVariable d →₀ ℕ
abbrev Ix (d : ℕ) := Σ _q : ℕ, Σ _e : Jet d, ℕ
variable {d B W : ℕ}
def expOf (i : Ix d) : InExp d := Finsupp.equivFunOnFinite.symm
  (fun x => x.elim i.2.2 i.2.1)
def inJet (u : InExp d) : Jet d := fun j => u (some j)
@[simp] theorem inJet_exp (i : Ix d) : inJet (expOf i) = i.2.1 := by rfl
@[simp] theorem exp_x (i : Ix d) : expOf i none = i.2.2 := by rfl
theorem degree_in (u : InExp d) : deg (inJet u) = totalJetDegree u := by
  simp [deg, inJet, totalJetDegree, Finsupp.weight_eq_sum, Fintype.sum_option]
theorem weight_in (u : InExp d) : wt (inJet u) = fullDerivativeJetWeight u := by
  simp [wt, inJet, fullDerivativeJetWeight, Finsupp.weight_eq_sum, Fintype.sum_option,
    jetDerivativeWeight]
theorem eval_weight_le (K : ℕ) (u : InExp d) :
    u.weight (differentialWeight K) ≤ u none + K * totalJetDegree u := by
  rw [←degree_in,deg,Finsupp.weight_eq_sum,Fintype.sum_option,
    differentialWeight_none,smul_eq_mul,mul_one,Finset.mul_sum]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  rw [smul_eq_mul,mul_comm,differentialWeight_some]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
def inSet (d W B : ℕ) (h : ℕ → Jet d → ℕ) : Finset (Ix d) :=
  (range (B+1)).sigma fun q => (slice d q W).sigma fun e => range (h q e)
theorem mem_inSet {h : ℕ → Jet d → ℕ} {i : Ix d} :
    i ∈ inSet d W B h ↔ i.1 ≤ B ∧ (deg i.2.1 = i.1 ∧ wt i.2.1 ≤ W) ∧ i.2.2 < h i.1 i.2.1 := by
  simp [inSet]
theorem expOf_injOn (d W B : ℕ) (h : ℕ → Jet d → ℕ) :
    Set.InjOn expOf (↑(inSet d W B h) : Set (Ix d)) := by
  rintro ⟨q,e,x⟩ h1 ⟨r,f,y⟩ h2 he
  have hq : deg e = q := (mem_inSet.mp h1).2.1.1
  have hr : deg f = r := (mem_inSet.mp h2).2.1.1
  have hef : e = f := congrArg inJet he
  have hxy : x = y := congrArg (fun u : InExp d => u none) he
  subst f y
  rw [←hq,←hr]
def source (d W B L K : ℕ) := (inSet d W B (fun q _ => L-K*q)).image expOf
theorem source_card (d W B L K : ℕ) :
    (source d W B L K).card = srcCost d W B L K := by
  rw [source,card_image_iff.mpr (expOf_injOn _ _ _ _)]
  simp [srcCost,inSet,card_sigma]
theorem source_bounds {L K : ℕ} {u : InExp d} (h : u ∈ source d W B L K) :
    totalJetDegree u ≤ B ∧ fullDerivativeJetWeight u ≤ W ∧
      u.weight (differentialWeight K) < L := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨hb,⟨hq,hw⟩,hx⟩ := mem_inSet.mp hi
  rw [← degree_in,← weight_in,inJet_exp,hq]
  refine ⟨hb,hw,(eval_weight_le _ _).trans_lt ?_⟩
  rw [exp_x,← degree_in,inJet_exp,hq]
  omega
def early (d W B : ℕ) (cut : ℕ → ℕ) :=
  (inSet d W B (fun q e => cut q + wt e - W)).image expOf
theorem early_mem {u : InExp d} (cut : ℕ → ℕ) (hb : totalJetDegree u ≤ B)
    (hw : fullDerivativeJetWeight u ≤ W)
    (hx : u none + W < cut (totalJetDegree u) + fullDerivativeJetWeight u) :
    u ∈ early d W B cut := by
  let i : Ix d := ⟨totalJetDegree u,inJet u,u none⟩
  refine mem_image.mpr ⟨i,mem_inSet.mpr ?_,?_⟩
  · simp only [i,degree_in,weight_in]
    exact ⟨hb,⟨trivial,hw⟩,by omega⟩
  · ext j
    cases j <;> rfl
def outJet (e : OutExp d) : Jet d :=
  Fin.snoc (fun i : Fin d => e (localY i)) (e (localE d))
theorem degree_out (e : OutExp d) :
    deg (outJet e) = e.weight (localJetDegreeWeight d) := by
  rw [deg,Fin.sum_univ_castSucc]
  simp [outJet,Finsupp.weight_eq_sum,Fintype.sum_option,localJetDegreeWeight,
    localY,localE,localAux,add_comm]
theorem weight_out (e : OutExp d) :
    wt (outJet e) = (∑ i : Fin d, e (localY i) * i.val) + d * e (localE d) := by
  rw [wt,Fin.sum_univ_castSucc]
  simp [outJet,mul_comm]
def lateIx (d W B m : ℕ) (cut : ℕ → ℕ) : Finset (Ix d) :=
  (range (B+1)).sigma fun q =>
    (grade d q).sigma fun e => range (m+W-q-cut q-wt e)
def toLocal (W : ℕ) (cut : ℕ → ℕ) (i : Ix d) : OutExp d :=
  Finsupp.equivFunOnFinite.symm fun
    | none => i.2.2 + i.1 + wt i.2.1 + cut i.1 - W - d * i.2.1 (Fin.last d)
    | some none => i.2.1 (Fin.last d)
    | some (some j) => i.2.1 j.castSucc
def late (d W B m : ℕ) (cut : ℕ → ℕ) := (lateIx d W B m cut).image (toLocal W cut)
theorem late_mem {m : ℕ} {e : OutExp d} {q : ℕ} (cut : ℕ → ℕ)
    (hq : deg (outJet e) = q) (hb : q ≤ B) (hlow : localContactOrder d e < m)
    (h : q + wt (outJet e) + cut q ≤ localContactOrder d e + W) :
    e ∈ late d W B m cut := by
  let r := localContactOrder d e + W - (q + wt (outJet e) + cut q)
  let i : Ix d := ⟨q,outJet e,r⟩
  refine mem_image.mpr ⟨i,?_,?_⟩
  · simp only [i,lateIx,mem_sigma,mem_range,mem_grade,r]
    omega
  · ext j
    rcases j with _ | _ | j
    · change r + q + wt (outJet e) + cut q - W - d * outJet e (Fin.last d) = e (localT d)
      have hh : outJet e (Fin.last d) = e (localE d) := Fin.snoc_last _ _
      rw [hh]
      unfold r
      have hv := localContactOrder_eq e
      omega
    · change outJet e (Fin.last d) = e (localE d)
      simp [outJet]
    · change outJet e j.castSucc = e (localY j)
      simp [outJet]
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Koala73
open Finset MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable {d m B W : ℕ} {R : Type*} [CommRing R]
def leftWt : JetVariable d → ℤ
  | none => -1
  | some i => i.val
def rightWt : LocalVariable d → ℤ
  | none => -1
  | some none => 1
  | some (some i) => (i.val : ℤ) + 1
theorem shift_weight (d : ℕ) :
    (localCorrection (R := R) d).IsWeightedHomogeneous rightWt 0 := by
  rw [← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mem_weightedHomogeneousSubmodule]
  have hX := isWeightedHomogeneous_X R (rightWt (d := d))
  have h := ((isWeightedHomogeneous_C rightWt ((-1:R)^j.val)).mul
    ((hX (localT d)).pow (j.val+1))).mul (hX (localY j))
  simpa [rightWt,localT,localY,nsmul_eq_mul] using h
theorem image_weight (v : JetVariable d) :
    (unscaledLocalImage d (0:R) 0 v).IsWeightedHomogeneous rightWt (leftWt v) := by
  have hX := isWeightedHomogeneous_X R (rightWt (d := d))
  rcases v with _ | j
  · simpa [unscaledLocalImage,leftWt,rightWt,localT] using hX (localT d)
  · refine Fin.cases ?_ (fun i => ?_) j
    · have h : (X (localT d) * X (localE d) : LocalPolynomial R d).IsWeightedHomogeneous
          rightWt 0 := by
        simpa [rightWt,localT,localE,localAux] using (hX (localT d)).mul (hX (localE d))
      simpa [unscaledLocalImage,leftWt] using (shift_weight d).add h
    · simpa [unscaledLocalImage,leftWt,rightWt,localY] using hX (localY i)
theorem weight_left (u : InExp d) :
    u.weight leftWt = (fullDerivativeJetWeight u : ℤ) - (u none : ℤ) := by
  rw [←weight_in]
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, leftWt, wt, inJet, nsmul_eq_mul]
  ring
theorem weight_right (e : OutExp d) :
    e.weight rightWt = (deg (outJet e) : ℤ) + wt (outJet e) - localContactOrder d e := by
  rw [degree_out,weight_out,localContactOrder_eq]
  simp [Finsupp.weight_eq_sum,Fintype.sum_option,localJetDegreeWeight,localT,localY,localE,localAux,
    rightWt,nsmul_eq_mul,mul_add,sum_add_distrib]
  ring
theorem row_support {u : InExp d} (c : R) (cut : ℕ → ℕ) (hb : totalJetDegree u ≤ B)
    (hw : fullDerivativeJetWeight u ≤ W) (hl : u ∉ early d W B cut) :
    ∀ e ∈ (localConstraintAt m 0 0 (monomial u c)).support, e ∈ late d W B m cut := by
  intro e he
  have hne := mem_support_iff.mp he
  have hlow : localContactOrder d e < m := by
    change (projectLowContact m (unscaledLocalSubstitution d 0 0 (monomial u c))).coeff e ≠ 0 at hne
    rw [coeff_projectLowContact] at hne
    exact of_not_not fun nh => hne (if_neg nh)
  have hq : deg (outJet e) = totalJetDegree u := by
    rw [degree_out]
    exact of_not_not fun hn => hne (coeff_localConstraintAt_eq_zero_of_weight_ne 0
      (isWeightedHomogeneous_monomial jetDegreeWeight u c rfl) e hn)
  have hsub : (unscaledLocalSubstitution d 0 0 (monomial u c)).IsWeightedHomogeneous
      rightWt (u.weight leftWt) :=
    (isWeightedHomogeneous_monomial leftWt u c rfl).bind₁ image_weight
  have hs : e.weight rightWt = u.weight leftWt :=
    of_not_not fun hn => hne ((hsub.weightedTruncation _ m).coeff_eq_zero e hn)
  rw [weight_left,weight_right,hq] at hs
  have hx := mt (early_mem cut hb hw) hl
  exact late_mem cut hq hb hlow (by omega)
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace Koala73
open Polynomial Finset
open scoped Matrix
variable {F E ι κ R : Type*} [Field F] [Field E] [Zero R]
def part (M : Matrix ι κ R) (wr : ι → ℕ) (q : ℕ) : Matrix ι κ R :=
  fun i j => if wr i = q then M i j else 0
theorem layered_kernel [Finite ι] [Fintype κ] (M : Matrix ι κ F[X])
    (wr : ι → ℕ) (wc : κ → ℕ) (b h : ℕ)
    (hcol : ∀ j, wc j ≤ b)
    (hdegree : ∀ i j, wr i ≤ wc j → (M i j).natDegree ≤ wc j - wr i)
    (hzero : ∀ i j, wc j < wr i → M i j = 0)
    (φ : F[X] →+* E) (hinj : Function.Injective φ) (charge : ℕ → ℕ)
    (hr : ∀ q ≤ b, ((part M wr q).map φ).rank ≤ charge q)
    (hs : ∑ q ∈ range (b+1), charge q * (h+1-q) < ∑ j, (h+1-wc j)) :
    ∃ v : κ → F[X], v ≠ 0 ∧ M *ᵥ v = 0 ∧
      (∀ j, v j ∈ degreeLT F (h+1-wc j)) ∧ Ideal.span (Set.range v) = ⊤ := by
  classical
  let r (q : Fin (b+1)) := ((part M wr q).map φ).rank
  choose sel hsel using fun q : Fin (b+1) =>
    (part M wr q).exists_rows_submatrix_mulVec_eq_zero_iff φ hinj
  let I := Σ q : Fin (b+1), Fin (r q)
  let A : Matrix I κ F[X] := fun i j => part M wr i.1 (sel i.1 i.2) j
  let wt : I → ℕ := fun i => i.1
  have hsum : ∑ i : I, (h+1-wt i) < ∑ j, (h+1-wc j) := by
    refine lt_of_le_of_lt ?_ hs
    rw [← Fin.sum_univ_eq_sum_range]
    unfold I wt
    rw [Fintype.sum_sigma]
    apply sum_le_sum
    intro q _
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hr _ (Nat.le_of_lt_succ q.isLt))
  obtain ⟨v,hv,hAv,hdeg,hprim⟩ :=
    A.exists_primitive_ne_zero_mulVec_eq_zero_shifted_degreeLT_of_natDegree_le
      wt wc h (by
        intro i j hi
        unfold A part
        split
        next hh => rw [← show wr (sel i.1 i.2) = wt i from hh] at hi ⊢; exact hdegree _ _ hi
        next => simp)
      (by
        intro i j hi
        unfold A part
        split
        next hh => exact hzero _ _ (by rw [hh]; exact hi)
        next => rfl) hsum
  refine ⟨v,hv,?_,hdeg,hprim⟩
  have he (q : Fin (b+1)) : part M wr q *ᵥ v = 0 := by
    apply (hsel q v).mp
    funext k
    exact congrFun hAv (⟨q,k⟩ : I)
  funext i
  by_cases hi : wr i ≤ b
  · have hm := congrFun (he ⟨wr i,Nat.lt_succ_of_le hi⟩) i
    simpa only [part, Matrix.mulVec, dotProduct, ite_true] using hm
  · change ∑ j, M i j * v j = 0
    exact sum_eq_zero fun j _ => by rw [hzero i j ((hcol j).trans_lt (by omega)),zero_mul]
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Koala73
open Finset MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable {d W B m q : ℕ}
def inPart (d W q : ℕ) (cut : ℕ → ℕ) :=
  ((slice d q W).sigma fun e => range (cut q + wt e - W)).image
    (fun i => expOf (d := d) ⟨q,i⟩)
def outPart (d W m q : ℕ) (cut : ℕ → ℕ) :=
  ((grade d q).sigma fun e => range (m+W-q-cut q-wt e)).image
    (fun i => toLocal (d := d) W cut ⟨q,i⟩)
def inPrice (d W q : ℕ) (cut : ℕ → ℕ) :=
  ∑ e ∈ slice d q W, (cut q + wt e - W)
def outPrice (d W m q : ℕ) (cut : ℕ → ℕ) := mass d q (m + W - q - cut q)
def price (d W m : ℕ) (cut : ℕ → ℕ) (q : ℕ) :=
  inPrice d W q cut + outPrice d W m q cut
theorem in_part_card (cut : ℕ → ℕ) : (inPart d W q cut).card ≤ inPrice d W q cut := by
  refine card_image_le.trans_eq ?_
  simp [card_sigma,inPrice]
theorem out_part_card (cut : ℕ → ℕ) :
    (outPart d W m q cut).card ≤ outPrice d W m q cut := by
  refine card_image_le.trans_eq ?_
  simp [card_sigma,outPrice,mass]
theorem in_of_early {u : InExp d} {cut : ℕ → ℕ}
    (hu : u ∈ early d W B cut) (hq : totalJetDegree u = q) :
    u ∈ inPart d W q cut := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  rw [← degree_in,inJet_exp] at hq
  obtain ⟨_,he⟩ := mem_sigma.mp hi
  have heq : i.1 = q := (mem_slice.mp (mem_sigma.mp he).1).1.symm.trans hq
  rcases i with ⟨j,t⟩
  change j = q at heq
  subst j
  exact mem_image.mpr ⟨t,he,rfl⟩
theorem outJet_toLocal (cut : ℕ → ℕ) (W : ℕ) (i : Ix d) :
    outJet (toLocal W cut i) = i.2.1 := by
  ext j
  refine Fin.lastCases ?_ (fun l => ?_) j
  · simp [outJet,toLocal,localY,localE,localAux]
  · simp [outJet,toLocal,localY,localE,localAux]
theorem out_of_late {e : OutExp d} {cut : ℕ → ℕ}
    (he : e ∈ late d W B m cut) (hq : deg (outJet e) = q) :
    e ∈ outPart d W m q cut := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  rw [outJet_toLocal] at hq
  obtain ⟨_,ht⟩ := mem_sigma.mp hi
  have heq : i.1 = q := (mem_grade.mp (mem_sigma.mp ht).1).symm.trans hq
  rcases i with ⟨j,t⟩
  change j = q at heq
  subst j
  exact mem_image.mpr ⟨t,ht,rfl⟩
theorem local_part_degree {F : Type*} [Field F] (u : InExp d) (c : F) (e : OutExp d)
    (he : e ∈ (localConstraintAt m 0 0 (monomial u c)).support) :
    deg (outJet e) = totalJetDegree u := by
  rw [degree_out]
  exact of_not_not fun hn => (mem_support_iff.mp he) (coeff_localConstraintAt_eq_zero_of_weight_ne 0
    (isWeightedHomogeneous_monomial jetDegreeWeight u c rfl) e hn)
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Koala73
open Finset PolynomialDifferential ReedSolomon.HiddenDerivative
noncomputable section
def srcShift (d W B L K H : ℕ) :=
  ∑ q ∈ range (B+1), (slice d q W).card * (L-K*q) * (H+1-q)
def billShift (d W B m H : ℕ) (cut : ℕ → ℕ) :=
  ∑ q ∈ range (B+1), price d W m cut q * (H+1-q)
theorem source_shifts (d W B L K H : ℕ) :
    ∑ j, (H+1-totalJetDegree (SourceColumn.enumerate (source d W B L K) j).exponent) =
      srcShift d W B L K H := by
  let s := source d W B L K
  have h : ∑ j, (H+1-totalJetDegree (SourceColumn.enumerate s j).exponent) =
      ∑ u ∈ s, (H+1-totalJetDegree u) := by
    simp only [SourceColumn.exponent_enumerate]
    rw [Equiv.sum_comp (Fintype.equivFin (↑s)).symm (fun i => H+1-totalJetDegree i.val)]
    exact sum_attach s (fun u => H+1-totalJetDegree u)
  rw [h]
  unfold s source
  rw [sum_image (expOf_injOn _ _ _ _), inSet, sum_sigma, srcShift]
  apply sum_congr rfl
  intro q hq
  rw [sum_sigma,Nat.mul_assoc,← Nat.nsmul_eq_mul (slice d q W).card,← sum_const]
  apply sum_congr rfl
  intro e he
  simp only [← degree_in,inJet_exp,(mem_slice.mp he).1,sum_const,card_range,smul_eq_mul]
end
def fastShiftSource (U : ℕ → ℕ → ℕ) (d W B L K H : ℕ) :=
  sumNat (fun q => fastCard U d q W * (L-K*q) * (H+1-q)) (B+1)
def fastShiftBill (U : ℕ → ℕ → ℕ) (d W B m H : ℕ) (cut : ℕ → ℕ) :=
  sumNat (fun q =>
    ((cut q * fastCard U d q W + readBox U d q (W-cut q) - readBox U d q W) +
    readBox U d q (m + W - q - cut q)) * (H+1-q)) (B+1)
variable {U : ℕ → ℕ → ℕ} {d W V B m : ℕ}
lemma fastShiftSource_eq (hu : TableOK U d V) (hW : W < V) (B L K H : ℕ) :
    fastShiftSource U d W B L K H = srcShift d W B L K H := by
  simp only [fastShiftSource,sumNat_eq,fastCard_eq hu hW,srcShift]
lemma fastShiftBill_eq (hu : TableOK U d V) (hW : W < V) {cut : ℕ → ℕ}
    (hv : allNat (fun q => decide (m + W - q - cut q ≤ V)) (B+1)) (H : ℕ) :
    fastShiftBill U d W B m H cut = billShift d W B m H cut := by
  rw [fastShiftBill,sumNat_eq,billShift]
  apply sum_congr rfl
  intro q hq
  have h : m + W - q - cut q ≤ V := of_decide_eq_true (allNat_get hv q (mem_range.mp hq))
  rw [fastCard_eq hu hW,hu.read _ _ _ le_rfl (show W-cut q ≤ V by omega),
    hu.read _ _ _ le_rfl hW.le,hu.read _ _ _ le_rfl h,price,inPrice,outPrice,source_bill]
end Koala73
end
end GroupLegacyPart006

section GroupLegacyPart007
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Koala73
open Finset MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable {d m B W : ℕ} {F : Type*} [Field F] {ι κ : Type*} [Fintype ι] [Fintype κ]
def rwgt (r : LowContactIndex d m) := r.1.weight (localJetDegreeWeight d)
def pwgt (r : ι × LowContactIndex d m) := rwgt r.2
theorem local_layer_bound (q : ℕ) (cut : ℕ → ℕ) (a y : F) (P : κ → DifferentialPolynomial F d)
    (hb : ∀ j u, u ∈ (P j).support → totalJetDegree u ≤ B)
    (hw : ∀ j u, u ∈ (P j).support → fullDerivativeJetWeight u ≤ W) :
    Matrix.rank (part (fun r j => localConstraintCoordinatesAt m a y (P j) r :
      Matrix (LowContactIndex d m) κ F) rwgt q) ≤ price d W m cut q := by
  classical
  let M : Matrix (LowContactIndex d m) κ F := part (fun r j =>
    localConstraintCoordinatesAt m a y (P j) r) rwgt q
  let U := restrictSupport F (↑(inPart d W q cut) : Set (InExp d))
  let V := restrictSupport F (↑(outPart d W m q cut) : Set (OutExp d))
  let bU := basisRestrictSupport F (↑(inPart d W q cut) : Set (InExp d))
  let bV := basisRestrictSupport F (↑(outPart d W m q cut) : Set (OutExp d))
  let _ : Module.Finite F U := Module.Finite.of_basis bU
  let _ : Module.Finite F V := Module.Finite.of_basis bV
  let g : LocalPolynomial F d →ₗ[F] (LowContactIndex d m → F) :=
    LinearMap.pi fun r => if rwgt r = q then lcoeff F r.1 else 0
  have hg (p : LocalPolynomial F d) (r : LowContactIndex d m) :
      g p r = if rwgt r = q then p.coeff r.1 else 0 := by
    by_cases hr : rwgt r = q <;> simp [g,hr]
  let f := g.comp (localConstraintAt m 0 0)
  have dimU : Module.finrank F U ≤ inPrice d W q cut := by
    refine le_trans ?_ (in_part_card cut)
    rw [←Fintype.card_coe]
    exact (Module.finrank_eq_card_basis bU).le
  have dimV : Module.finrank F V ≤ outPrice d W m q cut := by
    refine le_trans ?_ (out_part_card cut)
    rw [←Fintype.card_coe]
    exact (Module.finrank_eq_card_basis bV).le
  have hspan : Submodule.span F (Set.range M.col) ≤ U.map f ⊔ V.map g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hc : M.col j = f (globalPointTranslation a y (P j)) := by
      rw [show f (globalPointTranslation a y (P j)) =
          g (localConstraintAt m a y (P j)) from
        congrArg g (localConstraintAt_eq_zero_globalPointTranslation a y (P j)).symm]
      ext r
      rw [hg]
      change (if rwgt r = q then (unscaledLocalSubstitution d a y (P j)).coeff r.1 else 0) =
        if rwgt r = q then (projectLowContact m (unscaledLocalSubstitution d a y (P j))).coeff r.1 else 0
      simp [coeff_projectLowContact,r.2]
    rw [hc,as_sum (globalPointTranslation a y (P j)),map_sum]
    apply Submodule.sum_mem
    intro u hu
    by_cases he : totalJetDegree u = q
    case neg =>
      suffices f (monomial u ((globalPointTranslation a y (P j)).coeff u)) = 0 by
        rw [this]
        exact Submodule.zero_mem _
      ext r
      rw [LinearMap.comp_apply,hg]
      split
      next hr =>
        exact coeff_localConstraintAt_eq_zero_of_weight_ne 0
          (isWeightedHomogeneous_monomial jetDegreeWeight u _ rfl) r.1
          (fun hh => he (hh.symm.trans hr))
      next => rfl
    by_cases hu' : u ∈ early d W B cut
    · apply Submodule.mem_sup_left
      exact ⟨_,(monomial_mem_restrictSupport F).mpr (.inl (in_of_early hu' he)),rfl⟩
    · have hb' := totalJetDegree_le_of_mem_globalPointTranslation_support a y (hb j) hu
      have hw' : fullDerivativeJetWeight u ≤ W := mem_restrictWeightAtMost.mp
        (globalPointTranslation_mem_restrictWeightAtMost (w := jetDerivativeWeight)
          (by simp) (by simp) a y (mem_restrictWeightAtMost.mpr (hw j))) u hu
      apply Submodule.mem_sup_right
      refine ⟨localConstraintAt m 0 0 (monomial u ((globalPointTranslation a y (P j)).coeff u)),?_,rfl⟩
      change localConstraintAt m 0 0 (monomial u ((globalPointTranslation a y (P j)).coeff u)) ∈
        restrictSupport F (↑(outPart d W m q cut) : Set (OutExp d))
      rw [mem_restrictSupport_iff]
      intro e he'
      exact out_of_late (row_support _ cut hb' hw' hu' e he') ((local_part_degree _ _ _ he').trans he)
  change M.rank ≤ _
  rw [Matrix.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono hspan).trans ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (U.map f) (V.map g)
  have h2 := Submodule.finrank_map_le f U
  have h3 := Submodule.finrank_map_le g V
  exact (Nat.le_add_right _ _).trans (h1.le.trans
    (Nat.add_le_add (h2.trans dimU) (h3.trans dimV)))
open Polynomial
theorem all_layer_bound (q : ℕ) {K : Type*} [Field K] (φ : (Polynomial F) →+* K)
    (cut : ℕ → ℕ) (centers : ι → F) (w : ι → (Polynomial F)) (cols : κ → SourceColumn d)
    (hb : ∀ j, totalJetDegree (cols j).exponent ≤ B)
    (hw : ∀ j, fullDerivativeJetWeight (cols j).exponent ≤ W) :
    ((part (supportedLocalConstraintMatrix m (fun i => Polynomial.C (centers i)) w cols)
      (fun r => pwgt r.val) q).map φ).rank ≤ Fintype.card ι * price d W m cut q := by
  let A := localConstraintMatrix m (fun i => Polynomial.C (centers i)) w cols
  have hm : (part A pwgt q).map φ = part (A.map φ) pwgt q := by
    ext i j
    simp [part,apply_ite φ]
  refine le_trans (Matrix.rank_submatrix_le ((part A pwgt q).map φ)
    (Subtype.val : localConstraintSupportedRows m (fun i => Polynomial.C (centers i)) w cols → _)
    id) ?_
  rw [hm]
  unfold A
  have he : (localConstraintMatrix m (fun i => Polynomial.C (centers i)) w cols).map φ =
      localConstraintMatrix m (fun i => φ (Polynomial.C (centers i))) (fun i => φ (w i)) cols := by
    ext r j
    simp only [Matrix.map_apply, localConstraintMatrix_apply]
    rw [← MvPolynomial.coeff_map, map_unscaledLocalSubstitution]
    simp [SourceColumn.polynomial]
  rw [he]
  refine (Matrix.rank_prod_rows_le_sum _).trans ?_
  rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  apply sum_le_sum
  intro i _
  have hi : ∀ j u, u ∈ ((cols j).polynomial (R := K)).support → u = (cols j).exponent := by
    intro j u hu
    simpa using MvPolynomial.support_monomial_subset hu
  exact local_layer_bound (m := m) (d := d) q cut (φ (Polynomial.C (centers i))) (φ (w i))
    (fun j => (cols j).polynomial)
    (fun j u hu => (hi j u hu).symm ▸ hb j) (fun j u hu => (hi j u hu).symm ▸ hw j)
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open Polynomial.Bivariate
variable {F : Type*} [Field F] {g D E d : ℕ}
def band (g D : ℕ) (P : F[X][X]) : Prop :=
  ∀ i, (P.coeff i).natDegree ≤ D + g*i
theorem band.mono {P : F[X][X]} (h : band g D P) (hle : D ≤ E) : band g E P :=
  fun i => (h i).trans (Nat.add_le_add_right hle _)
theorem band.const {p : F[X]} (hp : p.natDegree ≤ D) : band g D (C p) := by
  intro i
  rw [coeff_C]
  split
  · exact hp.trans (Nat.le_add_right _ _)
  · simp
theorem band.scalar (g : ℕ) (p : F[X]) : band g 0 (p.map C) := by
  intro i
  simp
theorem band.linear {p q : F[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D+g) :
    band g D (C p + X * C q) := by
  intro i
  rw [coeff_add,mul_comm,coeff_C_mul,coeff_X,coeff_C]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · split <;> simp_all
  · split
    · subst i
      simpa using hq
    · simp
theorem band.mul {p q : F[X][X]} (hp : band g D p) (hq : band g E q) :
    band g (D+E) (p*q) := by
  intro i
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hm := mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hp ij.1) (hq ij.2)).trans ?_)
  rw [←hm,Nat.mul_add]
  omega
theorem band.pow {p : F[X][X]} (hp : band g D p) (k : ℕ) :
    band g (k*D) (p^k) := by
  induction k with
  | zero => simpa using band.const (g := g) (show (1 : F[X]).natDegree ≤ 0 by simp)
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul hp
theorem band.prod {ι : Type*} (s : Finset ι) (a : ι → ℕ) (f : ι → F[X][X])
    (h : ∀ i, band g (a i) (f i)) : band g (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using band.const (g := g) (show (1 : F[X]).natDegree ≤ 0 by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (h i).mul ih
theorem band.sum {ι : Type*} (s : Finset ι) (f : ι → F[X][X])
    (h : ∀ i ∈ s, band g D (f i)) : band g D (∑ i ∈ s, f i) := by
  intro j
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi j
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open Polynomial.Bivariate
universe u v
variable {F : Type u} [Field F] {ι : Type v} {g D E d m t W B A : ℕ}
theorem zero_by_contacts {P : F[X]} (x : ι ↪ F) (s : Finset ι)
    (hc : ∀ i ∈ s, (X-C (x i))^m ∣ P) (hd : P.natDegree < m*s.card) : P = 0 := by
  have hh : (∏ i ∈ s, (X-C (x i))^m) ∣ P := by
    apply Finset.prod_dvd_of_coprime _ hc
    intro i _ j _ hn
    exact (pairwise_coprime_X_sub_C x.injective hn).pow
  rw [prod_pow] at hh
  by_contra hne
  have he := natDegree_le_of_dvd hh hne
  rw [natDegree_pow, natDegree_prod_of_monic s (fun i => X - C (x i)) (fun i _ => monic_X_sub_C (x i))] at he
  simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one] at he
  exact (not_le.mpr hd) he
structure Raw (d W B D m E H : ℕ) (x : ι ↪ F) (w : ι → F[X]) where
  Q : DifferentialPolynomial F[X] d
  height : ∀ u, (Q.coeff u).natDegree ≤ H
  unit : ∀ z : F, MvPolynomial.map (evalRingHom z) Q ≠ 0
  support : ∀ u ∈ Q.support, u ∈ source d W B E D
  localEq : ∀ i, SatisfiesLocalConstraints m (C (x i)) (w i) Q
theorem source_eval {u : InExp d} (h : u ∈ source d W B E D) :
    u none + D * totalJetDegree u < E := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨_,⟨hq,_⟩,hx⟩ := mem_inSet.mp hi
  rw [exp_x,←degree_in,inJet_exp,hq]
  omega
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
universe u v
variable {F : Type u} [Field F] {ι : Type v} {D E d m W B H : ℕ}
def Joint {x : ι ↪ F} {w : ι → F[X]} (P : Raw d W B D m E H x w) :=
  ∀ u ∈ P.Q.support, (P.Q.coeff u).natDegree + totalJetDegree u ≤ H
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped Matrix
universe u v w
variable {F : Type u} [Field F] {ι : Type v} {D E d m W B H : ℕ}
theorem sum_block_ranks {κ : Type*} [Fintype κ] [Fintype ι]
    {ρ : ι → Type w} [∀ i, Finite (ρ i)] (M : Matrix (Σ i, ρ i) κ F) :
    M.rank ≤ ∑ i, (M.submatrix (Sigma.mk i) id).rank := by
  classical
  let A := fun i => M.submatrix (Sigma.mk i) id
  let S := fun i => Submodule.span F (Set.range (A i).row)
  have hspan : Submodule.span F (Set.range M.row) ≤ ⨆ i, S i := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,r⟩,rfl⟩
    exact (le_iSup S i) (Submodule.subset_span ⟨r,rfl⟩)
  have sub (J : Finset ι) : Module.finrank F ((⨆ i ∈ J, S i) : Submodule F (κ → F)) ≤ ∑ i ∈ J, Module.finrank F (S i) := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih =>
      rw [Finset.iSup_insert,sum_insert hi]
      have hh := Submodule.finrank_sup_add_finrank_inf_eq (S i) ((⨆ j ∈ J, S j) : Submodule F (κ → F))
      omega
  rw [Matrix.rank_eq_finrank_span_row]
  refine (Submodule.finrank_mono hspan).trans ?_
  have hu : (⨆ i, S i) ≤ ⨆ i ∈ univ, S i := by
    refine iSup_le fun i => le_iSup_of_le i ?_
    exact le_iSup (fun _ : i ∈ univ => S i) (mem_univ _)
  exact (Submodule.finrank_mono hu).trans ((sub univ).trans
    (sum_le_sum fun i _ => (Matrix.rank_eq_finrank_span_row (A i)).ge))
variable [Fintype ι] {κ : Type*} [Fintype κ] {ρ : ι → Type w} [∀ i, Finite (ρ i)]
theorem join_layers (M : ∀ i, Matrix (ρ i) κ F[X]) (wr : ∀ i, ρ i → ℕ) (wc : κ → ℕ)
    (hcol : ∀ j, wc j ≤ B)
    (hdegree : ∀ i r j, wr i r ≤ wc j → (M i r j).natDegree ≤ wc j - wr i r)
    (hzero : ∀ i r j, wc j < wr i r → M i r j = 0)
    (φ : F[X] →+* RatFunc F) (hinj : Function.Injective φ) (charge : ι → ℕ → ℕ)
    (hr : ∀ i q, q ≤ B → ((part (M i) (wr i) q).map φ).rank ≤ charge i q)
    (hs : ∑ i, ∑ q ∈ range (B+1), charge i q * (H+1-q) < ∑ j, (H+1-wc j)) :
    ∃ v : κ → F[X], (∀ i, M i *ᵥ v = 0) ∧
      (∀ j, v j ∈ degreeLT F (H+1-wc j)) ∧ Ideal.span (Set.range v) = ⊤ := by
  let N : Matrix (Σ i, ρ i) κ F[X] := fun r j => M r.1 r.2 j
  let rwt : (Σ i, ρ i) → ℕ := fun r => wr r.1 r.2
  let bill := fun q => ∑ i, charge i q
  have bound (q : ℕ) (hq : q ≤ B) : ((part N rwt q).map φ).rank ≤ bill q := by
    exact (sum_block_ranks _).trans (sum_le_sum fun i _ => hr i q hq)
  have fee : ∑ q ∈ range (B+1), bill q * (H+1-q) < ∑ j, (H+1-wc j) := by
    simp only [bill,sum_mul]
    rw [sum_comm]
    exact hs
  obtain ⟨v,_,hv,ha,hg⟩ := layered_kernel N rwt wc B H hcol
    (fun r => hdegree r.1 r.2) (fun r => hzero r.1 r.2) φ hinj bill bound fee
  refine ⟨v,fun i => ?_,ha,hg⟩
  exact funext fun r => congrFun hv ⟨i,r⟩
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped Matrix
universe u v w
variable {F : Type u} [Field F] {ι : Type v} {D E d m W B H : ℕ}
def noPoints (F : Type u) : Fin 0 ↪ F := ⟨Fin.elim0,fun i => i.elim0⟩
abbrev FreeRule (F : Type u) [Field F] (d W B D E H : ℕ) :=
  Raw d W B D 0 E H (noPoints F) (fun i => i.elim0)
theorem nonuniform [Fintype ι] (x : ι ↪ F) (w : ι → F[X])
    (hw : ∀ i, (w i).natDegree ≤ 1)
    (m : ι → ℕ) (cut : ι → ℕ → ℕ)
    (hs : ∑ i, billShift d W B (m i) H (cut i) < srcShift d W B E D H) :
    ∃ R : FreeRule F d W B D E H, Joint R ∧
      ∀ i, SatisfiesLocalConstraints (m i) (C (x i)) (w i) R.Q := by
  classical
  let S := source d W B E D
  let cols := SourceColumn.enumerate S
  let a := fun (i : ι) (_ : Unit) => C (x i)
  let b := fun (i : ι) (_ : Unit) => w i
  let ρ := fun i => localConstraintSupportedRows (m i) (a i) (b i) cols
  let M := fun i => supportedLocalConstraintMatrix (m i) (a i) (b i) cols
  let wr := fun i (r : ρ i) => pwgt r.val
  let wc := fun j => totalJetDegree (cols j).exponent
  have hb := fun j => source_bounds (d := d) (W := W) (B := B) (L := E) (K := D)
    (SourceColumn.exponent_enumerate_mem S j)
  have hd : ∀ i r j, wr i r ≤ wc j → (M i r j).natDegree ≤ wc j - wr i r := by
    intro i r j _
    have h := natDegree_localConstraintMatrix_le_sub (m i) 1 (fun _ : Unit => x i) (b i)
      (fun _ => hw i) cols r.val j
    rw [one_mul,← SourceColumn.totalJetDegree_exponent] at h
    exact h
  have hz : ∀ i r j, wc j < wr i r → M i r j = 0 := by
    intro i r j hj
    apply localConstraintMatrix_eq_zero_of_lt (m i) (a i) (b i) cols r.val j
    rw [← SourceColumn.totalJetDegree_exponent]
    exact hj
  let φ := algebraMap F[X] (RatFunc F)
  let charge := fun i q => price d W (m i) (cut i) q
  have hr : ∀ i q, q ≤ B → ((part (M i) (wr i) q).map φ).rank ≤ charge i q := by
    intro i q _
    have he := all_layer_bound (m := m i) q φ (cut i) (fun _ : Unit => x i) (b i)
      cols (fun j => (hb j).1) (fun j => (hb j).2.1)
    rw [Fintype.card_unit,one_mul] at he
    exact he
  have hsum : ∑ i, ∑ q ∈ range (B+1), charge i q * (H+1-q) < ∑ j, (H+1-wc j) := by
    unfold wc cols S charge
    rw [source_shifts]
    exact hs
  obtain ⟨v,hv,ha,hprim⟩ := join_layers M wr wc (B := B) (H := H)
    (fun j => (hb j).1) hd hz φ (IsFractionRing.injective _ _) charge hr hsum
  have hvh : ∀ j, (v j).natDegree ≤ H := fun j => natDegree_le_of_mem_degreeLT_succ
    (degreeLT_mono (Nat.sub_le _ _) (ha j))
  have hc (i : ι) := (localConstraintMatrix_mulVec_eq_zero_iff (m i) (a i) (b i) cols v).mp
    ((supportedLocalConstraintMatrix_mulVec_eq_zero_iff (m i) (a i) (b i) cols v).mp (hv i)) ()
  have mem : ∀ u ∈ (SourceColumn.interpolant cols v).support, ∃ j, u = (cols j).exponent := by
    intro u hu
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (MvPolynomial.support_sum hu)
    exact ⟨j,by simpa using MvPolynomial.support_monomial_subset hj⟩
  have hsupp : ∀ u ∈ (SourceColumn.interpolant cols v).support, u ∈ S := by
    intro u hu
    obtain ⟨j,rfl⟩ := mem u hu
    exact SourceColumn.exponent_enumerate_mem S j
  have hunit := fun z : F => SourceColumn.map_interpolant_ne_zero (SourceColumn.enumerate_injective S)
    (evalRingHom z) (Ideal.comp_ne_zero_of_span_range_eq_top hprim _)
  refine ⟨⟨SourceColumn.interpolant cols v,SourceColumn.coeff_interpolant_natDegree_le cols v hvh,
    hunit,hsupp,fun i => i.elim0⟩,?_,hc⟩
  intro u hu
  obtain ⟨j,rfl⟩ := mem u hu
  change ((SourceColumn.interpolant cols v).coeff (cols j).exponent).natDegree + wc j ≤ H
  have hn := MvPolynomial.mem_support_iff.mp hu
  change (SourceColumn.interpolant cols v).coeff (cols j).exponent ≠ 0 at hn
  rw [SourceColumn.coeff_interpolant (SourceColumn.enumerate_injective S)] at hn ⊢
  have hlt := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp (ha j))
  omega
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped Matrix
universe u v w
variable {F : Type u} [Field F] {ι : Type v} {D E d m W B H : ℕ}
theorem zero_by_orders {P : F[X]} (x : ι ↪ F) (s : Finset ι) (m : ι → ℕ)
    (hc : ∀ i ∈ s, (X-C (x i))^(m i) ∣ P) (hd : P.natDegree < ∑ i ∈ s, m i) : P = 0 := by
  have hh : (∏ i ∈ s, (X-C (x i))^(m i)) ∣ P := by
    apply Finset.prod_dvd_of_coprime _ hc
    intro i _ j _ hn
    exact (pairwise_coprime_X_sub_C x.injective hn).pow
  by_contra hne
  have he := natDegree_le_of_dvd hh hne
  rw [natDegree_prod_of_monic s (fun i => (X-C (x i))^(m i))
    (fun i _ => (monic_X_sub_C (x i)).pow _)] at he
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at he
  exact (not_le.mpr hd) he
theorem apply_orders (x : ι ↪ F) (w : ι → F[X]) (R : FreeRule F d W B D E H) (m : ι → ℕ)
    (hc : ∀ i, SatisfiesLocalConstraints (m i) (C (x i)) (w i) R.Q)
    (hl : 0 < E) (z : F) (p : F[X]) (hp : p.natDegree ≤ D)
    (t : Finset ι) (ht : E ≤ ∑ i ∈ t, m i)
    (he : ∀ i ∈ t, p.eval (x i) = (w i).eval z) :
    differentialSpecialization (MvPolynomial.map (evalRingHom z) R.Q) p = 0 := by
  have hw : differentialWeightedDegree D (MvPolynomial.map (evalRingHom z) R.Q) < E := by
    rw [differentialWeightedDegree,MvPolynomial.weightedTotalDegree,Finset.sup_lt_iff hl]
    intro a ha
    have hm := MvPolynomial.support_map_subset (evalRingHom z) R.Q ha
    exact (source_bounds (R.support a hm)).2.2
  refine zero_by_orders x t m ?_ ((natDegree_differentialSpecialization_le _ _ hp).trans_lt
    (hw.trans_le ht))
  intro i hi
  apply X_sub_C_pow_dvd_differentialSpecialization_of_contact _ _ _ _ (he i hi)
  have hg := SatisfiesLocalConstraints.map (evalRingHom z) (m i) (C (x i)) (w i) R.Q (hc i)
  simpa using hg
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Koala73.Geometry
open Finset Polynomial
open scoped Classical
variable {σ E : Type*} [Field E] [IsAlgClosed E] [Fintype σ]
variable {w : σ → ℕ} {b : ℕ} {x y c : σ → E} {T : Finset (σ → E)}
def project (w : σ → ℕ) (c x : σ → E) := fun i => c i + x i ^ w i
def fibre (w : σ → ℕ) (c y : σ → E) :=
  Fintype.piFinset fun i => nthRootsFinset (w i) (y i - c i)
theorem mem_fibre (hw : ∀ i, 0 < w i) :
    x ∈ fibre w c y ↔ project w c x = y := by
  rw [fibre,Fintype.mem_piFinset,funext_iff]
  exact forall_congr' fun i => (mem_nthRootsFinset (hw i) _).trans
    (by unfold project; rw [eq_sub_iff_add_eq'])
theorem card_fibre (hw : ∀ i, (w i : E) ≠ 0) (hc : ∀ i, y i ≠ c i) :
    (fibre w c y).card = ∏ i, w i := by
  rw [fibre,Fintype.card_piFinset]
  apply prod_congr rfl
  intro i _
  have hsep := separable_X_pow_sub_C (y i - c i) (hw i) (sub_ne_zero.mpr (hc i))
  rw [nthRootsFinset_def, nthRoots,Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    IsAlgClosed.card_roots_eq_natDegree,natDegree_X_pow_sub_C]
theorem full_fibres (hw : ∀ i, 0 < w i) (hchar : ∀ i, (w i : E) ≠ 0)
    (T : Finset (σ → E)) :
    ∃ (c : σ → E) (U : Finset (σ → E)),
      U.card = T.card * ∏ i, w i ∧ ∀ x ∈ U, project w c x ∈ T := by
  choose c hc using fun i : σ => exists_notMem (T.image fun y => y i)
  refine ⟨c,T.biUnion (fibre w c),?_,?_⟩
  · have hd : (↑T : Set (σ → E)).PairwiseDisjoint (fibre w c) := by
      intro x _ y _ hne
      apply disjoint_left.mpr
      intro z hx hy
      exact hne (((mem_fibre hw).mp hx).symm.trans ((mem_fibre hw).mp hy))
    rw [card_biUnion hd]
    refine sum_const_nat fun y hy => card_fibre hchar (fun i he => ?_)
    exact hc i (mem_image.mpr ⟨y,hy,he⟩)
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
    rwa [(mem_fibre hw).mp hxy]
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Koala73.Geometry
open MvPolynomial PolynomialDifferential
open scoped Polynomial
variable {F E : Type*} [Field F] [Field E] {d : ℕ}
variable {σ : Type*}
def pull (w : σ → ℕ) (c : σ → E) : RingN σ E →ₐ[E] RingN σ E :=
  aeval fun i => C (c i) + X i ^ w i
theorem eval_pull (w : σ → ℕ) (c x : σ → E) (Q : RingN σ E) :
    eval x (pull w c Q) = eval (project w c x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [pull]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,eval_X]
    simp [pull, project]
theorem pull_injective [IsAlgClosed E] (w : σ → ℕ) (hw : ∀ i, 0 < w i) (c : σ → E) :
    Function.Injective (pull w c) := by
  intro P Q he
  apply MvPolynomial.funext
  intro y
  choose x hx using fun i => IsAlgClosed.exists_pow_nat_eq (y i - c i) (hw i)
  have hproj : project w c x = y := by
    funext i
    simp [project,hx]
  rw [←hproj,←eval_pull,←eval_pull,he]
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial
def rayHom (x b : σ → k) : R →+* (Polynomial k) :=
  eval₂Hom Polynomial.C fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (b i)
def axisHom (b : σ → k) : R →+* (Polynomial k) :=
  eval₂Hom Polynomial.C fun i => Polynomial.X * Polynomial.C (b i)
theorem ray_comp (x b : σ → k) (p : R) : rayHom x b p = axisHom b (around x p) := by
  have he : rayHom x b = (axisHom b).comp (around x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [rayHom,axisHom,around]
    · intro i; simp [rayHom,axisHom,around]
  exact DFunLike.congr_fun he p
theorem axis_monomial [Finite σ] (b : σ → k) (a : σ →₀ ℕ) (u : k) :
    axisHom b (monomial a u) =
      Polynomial.C (eval b (monomial a u)) * Polynomial.X ^ Finsupp.degree a := by
  let _ := Fintype.ofFinite σ
  rw [axisHom,eval₂Hom_monomial,eval_monomial,Finsupp.prod_pow,Finsupp.prod_pow,
    Finsupp.degree_eq_sum,map_mul,map_prod]
  simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,map_pow]
  ring
theorem axis_coeff [Finite σ] (b : σ → k) (p : R) (j : ℕ) :
    (axisHom b p).coeff j = eval b (homogeneousComponent j p) := by
  rw [homogeneousComponent_apply,map_sum,sum_filter]
  conv_lhs => arg 1; arg 1; rw [as_sum p]
  rw [map_sum,Polynomial.finsetSum_coeff]
  exact sum_congr rfl fun a _ => by
    rw [axis_monomial,Polynomial.coeff_C_mul_X_pow]
    simp [eq_comm]
theorem thick_of_rays [Infinite k] [Finite σ] (x : σ → k) {p : R} {t : ℕ}
    (h : ∀ b : σ → k, Polynomial.X ^ t ∣ rayHom x b p) : p ∈ thick x t := by
  rw [in_thick]
  intro a ha
  have he : homogeneousComponent (Finsupp.degree a) (around x p) = 0 := by
    apply MvPolynomial.funext
    intro b
    rw [map_zero,←axis_coeff,←ray_comp]
    exact Polynomial.X_pow_dvd_iff.mp (h b) _ ha
  have hc := coeff_homogeneousComponent (Finsupp.degree a) (around x p) a
  rw [he] at hc
  simpa using hc.symm
theorem thick_eq_pow (x : σ → k) (t : ℕ) : thick x t = thick x 1 ^ t := by
  have hb : Function.Bijective (around x) := by
    have hl : Function.LeftInverse (around (-x)) (around x) := fun f => by
      simpa only [neg_neg] using around_around (-x) f
    exact ⟨hl.injective,fun f => ⟨_,around_around x f⟩⟩
  conv_rhs => rw [← Ideal.comap_map_of_bijective (around x) hb (I := thick x 1 ^ t),Ideal.map_pow,thick,
    Ideal.map_comap_of_surjective _ hb.2,pow_one]
  rfl
theorem thick_pull (w : σ → ℕ) (c x : σ → k) {p : R} {t : ℕ}
    (hp : p ∈ thick (project w c x) t) : pull w c p ∈ thick x t := by
  have h1 : (thick (project w c x) 1).map (pull w c) ≤ thick x 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    change pull w c g ∈ thick x 1
    rw [thick_one,aeval_eq_eval,eval_pull,←aeval_eq_eval]
    exact thick_one.mp hg
  have ht : (thick (project w c x) t).map (pull w c) ≤ thick x t := by
    rw [thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
    exact Ideal.pow_right_mono (n := t) h1
  apply ht
  exact Ideal.mem_map_of_mem _ hp
end Koala73.Geometry
end
end
end GroupLegacyPart007

section GroupLegacyPart008
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {p q : MvPolynomial σ k} {x c : σ → k} {w : σ → ℕ} {n : ℕ}
theorem partial_around (i : σ) (p : R) (x : σ → k) :
    pderiv i (around x p) = around x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [around]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [map_mul,pderiv_mul,hp,pderiv_mul,map_add,map_mul,map_mul]
    by_cases h : j = i
    · subst j; simp [around]
    · simp [around,pderiv_X_of_ne h]
theorem partial_thick (i : σ) (hp : p ∈ thick x (n+1)) :
    pderiv i p ∈ thick x n := by
  rw [in_thick]
  intro a ha
  rw [←partial_around,coeff_pderiv,in_thick.mp hp _ (by
    rw [map_add,Finsupp.degree_single]; omega),zero_mul]
theorem partial_degree (i : σ) (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  obtain ⟨a,ha⟩ := support_nonempty.mpr hp
  have hb (a) (ha : a ∈ (pderiv i p).support) : Finsupp.degree a + 1 ≤ p.totalDegree := by
    have he : a + Finsupp.single i 1 ∈ p.support := by
      rw [mem_support_iff]
      exact left_ne_zero_of_mul (by rw [←coeff_pderiv]; exact mem_support_iff.mp ha)
    have he' : Finsupp.degree (a + Finsupp.single i 1) ≤ p.totalDegree := le_totalDegree he
    rwa [map_add,Finsupp.degree_single] at he'
  have hh : (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
    rw [totalDegree,Finset.sup_le_iff]
    intro u hu
    change Finsupp.degree u ≤ _
    have := hb u hu
    omega
  have := hb a ha
  omega
theorem pow_degree (hp : p ≠ 0) (n : ℕ) : (p^n).totalDegree = n * p.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero _ hp) hp,ih,Nat.succ_mul]
end Koala73.Geometry
end
end
end GroupLegacyPart008

section GroupLegacyPart009
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {p q : MvPolynomial σ k} {w : σ → ℕ} {i : σ} {a : σ →₀ ℕ} {l : ℕ}
theorem coord_term {i : σ} (hi : i ∈ p.vars) : ∃ a ∈ p.support, 0 < a i := by
  by_contra! hh
  exact mem_vars_iff_degreeOf_ne_zero.mp hi
    (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr hh))
theorem lower_term {a : σ →₀ ℕ} (hi : 0 < a i) :
    ∃ u, a = u + Finsupp.single i 1 := by
  have hm : Finsupp.single i 1 ≤ a := Finsupp.single_le_iff.mpr hi
  exact ⟨_,(tsub_add_cancel_of_le hm).symm⟩
theorem term_step [CharP k l] (hp : p.totalDegree < l)
    (ha : a + Finsupp.single i 1 ∈ p.support) :
    a ∈ (pderiv i p).support := by
  rw [mem_support_iff,coeff_pderiv,←Nat.cast_add_one]
  refine mul_ne_zero (mem_support_iff.mp ha) ?_
  have h : a i + 1 < l := by
    simpa using (le_degreeOf_of_mem_support i ha).trans_lt
      ((degreeOf_le_totalDegree p i).trans_lt hp)
  exact fun he => Nat.not_dvd_of_pos_of_lt (by omega) h ((CharP.cast_eq_zero_iff k l _).mp he)
theorem active_partial [CharP k l] (hp : p.totalDegree < l) (hi : i ∈ p.vars) :
    pderiv i p ≠ 0 := by
  obtain ⟨e,he,hi⟩ := coord_term hi
  obtain ⟨a,rfl⟩ := lower_term hi
  exact support_nonempty.mp ⟨a,term_step hp he⟩
theorem fee_term [Fintype σ] (w : σ → ℕ) (c : σ → k) (a : σ →₀ ℕ) (u : k) :
    (pull w c (monomial a u)).totalDegree ≤ Finsupp.weight w a := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod,Finsupp.weight_eq_sum]
  refine (totalDegree_mul _ _).trans ?_
  have he : pull w c (C u) = C u := by simp [pull]
  rw [he,totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => ?_)
  rw [map_pow,smul_eq_mul]
  refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
  rw [pull,aeval_X]
  exact (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_pow _ _).trans (by simp)))
end Koala73.Geometry
end
end
end GroupLegacyPart009

section GroupLegacyPart010
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial nonZeroDivisors
variable {A L E : Type*} [CommRing A] [IsDomain A] [Field L] [Field E]
  [Algebra A L] [IsFractionRing A L] [Algebra L E]
theorem select_coord (L : Type*) [Field L] {V : Type*} [AddCommGroup V] [Module L V]
    {v : V} (hv : v ≠ 0) : ∃ θ : V →ₗ[L] L, θ v ≠ 0 := by
  let b := Module.Free.chooseBasis L V
  have hn : b.repr v ≠ 0 := (map_ne_zero_iff _ b.repr.injective).mpr hv
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  exact ⟨b.coord i,Finsupp.mem_support_iff.mp hi⟩
theorem descend_coeffs (A L : Type*) [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    [IsFractionRing A L] [Algebra L E] {ι : Type*}
    (s : Finset ι) (u : ι → E) (e : ι) (he : e ∈ s) (hu : u e ≠ 0) :
    ∃ p : ι → A, p e ≠ 0 ∧ ∀ a : ι → A,
      (∑ i ∈ s, u i * algebraMap L E (algebraMap A L (a i))) = 0 →
      ∑ i ∈ s, p i * a i = 0 := by
  obtain ⟨θ,hθ⟩ := select_coord L hu
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples A⁰ s (fun i => θ (u i))
  have h (i : ι) : ∃ v : A, i ∈ s → algebraMap A L v =
      (algebraMap A L b) * θ (u i) := by
    by_cases hi : i ∈ s
    · obtain ⟨v,hv⟩ := hb i hi
      exact ⟨v,fun _ => hv.trans (Algebra.smul_def _ _)⟩
    exact ⟨0,fun hm => (hi hm).elim⟩
  choose p hp using h
  have hi := IsFractionRing.injective A L
  refine ⟨p,?_,?_⟩
  · apply (map_ne_zero_iff _ hi).mp
    rw [hp e he]
    exact mul_ne_zero ((map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero b.prop)) hθ
  · intro a ha
    have hz := congrArg θ ha
    rw [map_sum,map_zero] at hz
    apply hi
    rw [map_sum,map_zero,←mul_zero (algebraMap A L b),←hz,mul_sum]
    apply sum_congr rfl
    intro i hm
    rw [map_mul,hp i hm,mul_comm (u i),← Algebra.smul_def (algebraMap A L (a i)) (u i),θ.map_smul,smul_eq_mul]
    ring
variable [Fintype σ]
def mix (s : Finset (σ →₀ ℕ)) (p : (σ →₀ ℕ) → A) : MvPolynomial σ A :=
  ∑ a ∈ s, monomial a (p a)
omit [Fintype σ] [IsDomain A] in
theorem mix_support (s : Finset (σ →₀ ℕ)) (p : (σ →₀ ℕ) → A) {a : σ →₀ ℕ} :
    a ∈ (mix s p).support ↔ a ∈ s ∧ p a ≠ 0 := by
  rw [mem_support_iff,mix,coeff_sum]
  by_cases h : a ∈ s <;> simp [coeff_monomial,h]
theorem descend_jet (A L : Type*) [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    [IsFractionRing A L] [Algebra L E] (h : MvPolynomial σ E) (hh : h ≠ 0) :
    ∃ p : MvPolynomial σ A, p ≠ 0 ∧ p.support ⊆ h.support ∧ ∀ x : σ → A,
      eval (fun i => algebraMap L E (algebraMap A L (x i))) h = 0 → eval x p = 0 := by
  obtain ⟨e,he⟩ := support_nonempty.mpr hh
  obtain ⟨u,he',hu⟩ := descend_coeffs A L h.support h.coeff e he (mem_support_iff.mp he)
  refine ⟨mix h.support u,support_nonempty.mp ⟨e,(mix_support _ _).mpr ⟨he,he'⟩⟩,
    fun a ha => ((mix_support _ _).mp ha).1,?_⟩
  intro x hx
  let a : (σ →₀ ℕ) → A := fun v => ∏ i, x i ^ v i
  rw [mix,map_sum]
  simp_rw [eval_monomial,Finsupp.prod_pow]
  apply hu a
  rw [as_sum h,map_sum] at hx
  simpa only [eval_monomial,Finsupp.prod_pow,a,map_prod,map_pow] using hx
end Koala73.Geometry
end
end
end GroupLegacyPart010

section GroupLegacyPart011
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial
local notation "Poly" => MvPolynomial σ (Polynomial k)
def dotC (p : Poly) : Poly := mix p.support fun a => Polynomial.derivative (p.coeff a)
theorem coeff_dotC (p : Poly) (a : σ →₀ ℕ) :
    (dotC p).coeff a = Polynomial.derivative (p.coeff a) := by
  rw [dotC,mix,coeff_sum]
  by_cases ha : a ∈ p.support
  · simp [coeff_monomial,ha]
  · have h := notMem_support_iff.mp ha
    simp [coeff_monomial,ha,h]
theorem dotC_support (p : Poly) : (dotC p).support ⊆ p.support :=
  fun _ ha => ((mix_support _ _).mp ha).1
theorem dotC_C (u : (Polynomial k)) : dotC (C u : Poly) = C (Polynomial.derivative u) := by
  ext1 a
  rw [coeff_dotC,coeff_C,coeff_C]
  split <;> simp
theorem dotC_add (p q : Poly) : dotC (p+q) = dotC p + dotC q := by
  ext1 a
  simp only [coeff_dotC,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add]
theorem dotC_mul_X (p : Poly) (i : σ) : dotC (p*X i) = dotC p*X i := by
  ext1 a
  rw [coeff_dotC,coeff_mul_X',coeff_mul_X',coeff_dotC]
  split <;> simp
theorem support_var {A : Type*} [CommSemiring A] {B : Type*} [CommSemiring B]
    {p : MvPolynomial σ A} {q : MvPolynomial σ B} (hs : p.support ⊆ q.support) :
    p.vars ⊆ q.vars := by
  intro i hi
  rw [mem_vars_iff_degreeOf_ne_zero] at hi ⊢
  intro hz
  exact hi (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun a ha =>
    (le_degreeOf_of_mem_support i (hs ha)).trans hz.le))
variable [Fintype σ]
def along (v : σ → Poly) (p : Poly) : Poly := dotC p + ∑ i, pderiv i p * v i
theorem along_add (v : σ → Poly) (p q : Poly) : along v (p+q) = along v p + along v q := by
  simp only [along,dotC_add,map_add,add_mul,sum_add_distrib]
  abel
theorem along_mul_X (v : σ → Poly) (p : Poly) (j : σ) :
    along v (p * X j) = along v p * X j + p * v j := by
  have he : ∑ i, p * pderiv i (X j) * v i = p * v j := by
    rw [sum_eq_single j]
    · simp
    · intro i _ hi; rw [pderiv_X_of_ne hi.symm]; simp
    · simp
  rw [along,along,dotC_mul_X]
  simp only [pderiv_mul,add_mul,sum_add_distrib,he,sum_mul]
  rw [← add_assoc]
  exact congrArg (· + p * v j) (congrArg (dotC p * X j + ·)
    (sum_congr rfl fun _ _ => by ring))
theorem along_eval (v : σ → Poly) (x : σ → (Polynomial k))
    (hv : ∀ j, eval x (v j) = Polynomial.derivative (x j)) (p : Poly) :
    eval x (along v p) = Polynomial.derivative (eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [along,dotC_C]
  | add p q hp hq => rw [along_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    rw [along_mul_X,map_add,map_mul,map_mul,hp,hv,eval_X,map_mul,eval_X,Polynomial.derivative_mul]
theorem partial_along {v : σ → Poly} {p : Poly} {i j : σ} (hj : j ∉ p.vars)
    (hv : ∀ t, t ≠ i → pderiv j (v t) = 0) :
    pderiv j (along v p) = pderiv i p * pderiv j (v i) := by
  have h : j ∉ (dotC p).vars := fun he => hj (support_var (dotC_support p) he)
  rw [along,map_add,pderiv_eq_zero_of_notMem_vars h,zero_add,map_sum,sum_eq_single i]
  · rw [pderiv_mul,pderiv_comm j i,pderiv_eq_zero_of_notMem_vars hj]
    simp
  · intro t _ ht
    rw [pderiv_mul,pderiv_comm j t,pderiv_eq_zero_of_notMem_vars hj,hv t ht]
    simp
  · simp
end Koala73.Geometry
end
end
end GroupLegacyPart011

section GroupLegacyPart012
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {f g h : MvPolynomial σ k} {i : σ} {l r : ℕ}
theorem prime_degree (hh : Prime h) : 0 < h.totalDegree := by
  by_contra! hn
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
  have hu : h.coeff 0 ≠ 0 := fun hz => hh.ne_zero (by rw [he,hz,map_zero])
  exact hh.not_isUnit (he.symm ▸ (isUnit_iff_ne_zero.mpr hu).map C)
theorem prime_var (hh : Prime h) : ∃ i, i ∈ h.vars := by
  by_contra! hn
  have he := vars_eq_empty_iff_eq_C.mp (Finset.eq_empty_iff_forall_notMem.mpr hn)
  have hu := totalDegree_C (σ := σ) (h.coeff 0)
  exact (prime_degree hh).ne' ((congrArg totalDegree he).trans hu)
theorem raise_power [CharP k l] (hh : Prime h) (hi : pderiv i h ≠ 0)
    (hr : r+1 < l) (hf : h^(r+1) ∣ f) (hd : h^(r+1) ∣ pderiv i f) :
    h^(r+2) ∣ f := by
  obtain ⟨a,rfl⟩ := hf
  rw [pderiv_mul,dvd_add_left (dvd_mul_right _ _),pderiv_pow,Nat.add_sub_cancel] at hd
  have hp : h ∣ C ((r+1 : ℕ) : k) * pderiv i h * a := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero r hh.ne_zero)).mp
    rw [←pow_succ]
    simp only [map_natCast]
    convert hd using 1
    ring
  have hn : ¬ h ∣ pderiv i h := by
    intro he
    have ha := totalDegree_le_of_dvd_of_isDomain he hi
    have hb := partial_degree i hi
    omega
  have hc : ¬ h ∣ C ((r+1 : ℕ) : k) := by
    have hz : ((r+1 : ℕ) : k) ≠ 0 := fun he => Nat.not_dvd_of_pos_of_lt
      (Nat.succ_pos _) hr ((CharP.cast_eq_zero_iff k l _).mp he)
    exact fun he => hh.not_isUnit (isUnit_of_dvd_unit he ((isUnit_iff_ne_zero.mpr hz).map C))
  have ha := (hh.dvd_or_dvd hp).resolve_left fun he => hn ((hh.dvd_or_dvd he).resolve_left hc)
  rw [pow_succ h (r+1)]
  exact mul_dvd_mul_left _ ha
end Koala73.Geometry
end
end
end GroupLegacyPart012

section GroupLegacyPart013
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial
variable [Fintype σ] {F : Type*} [Field F] {p h : MvPolynomial σ k} {w : σ → ℕ}
  {l n : ℕ}
local notation "Poly" => MvPolynomial σ (Polynomial F)
omit [Fintype σ] in
theorem absence {i : σ} (hf : p ≠ 0) (hd : h ∣ p) (hi : i ∉ p.vars) : i ∉ h.vars := by
  obtain ⟨v,rfl⟩ := hd
  have he := mt mem_vars_iff_degreeOf_ne_zero.mpr hi
  rw [not_not,degreeOf_mul_eq (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf)] at he
  exact fun hh => mem_vars_iff_degreeOf_ne_zero.mp hh (Nat.eq_zero_of_add_eq_zero_right he)
omit [Fintype σ] in
theorem support_degree {A : Type*} [CommSemiring A] {u : MvPolynomial σ A}
    (hs : u.support ⊆ h.support) : u.totalDegree ≤ h.totalDegree := by
  rw [totalDegree,Finset.sup_le_iff]
  exact fun a ha => le_totalDegree (hs ha)
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open Polynomial.Bivariate
variable {F : Type*} [Field F] {ι : Type*} {g D E d m t W B H : ℕ}
theorem prescribe (x : ι ↪ F) (s : Finset ι) (hs : 0 < s.card)
    (a : F) (ha : ∀ i ∈ s, x i ≠ a) (b : Fin (d+1) → F) (v : ι → F) :
    ∃ h : F[X], h.natDegree ≤ s.card + d ∧ (∀ i ∈ s, h.eval (x i) = v i) ∧
      (∀ j : Fin (d+1), (hasseDeriv j.val h).eval a = b j) := by
  classical
  let T : F[X] := ∑ j : Fin (d+1), monomial j.val (b j)
  let U := taylor (-a) T
  have hU : U.natDegree ≤ d := by
    rw [show U = taylor (-a) T from rfl,natDegree_taylor]
    apply natDegree_sum_le_of_forall_le
    exact fun i _ => (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)
  have hc (j : Fin (d+1)) : (taylor a U).coeff j.val = b j := by
    unfold U T
    rw [taylor_taylor,add_neg_cancel,taylor_zero,finsetSum_coeff]
    simp [coeff_monomial,Finsupp.single_apply,Fin.val_inj]
  let L := (X-C a)^(d+1)
  let r (i : ι) := (v i - U.eval (x i)) / L.eval (x i)
  let R := Lagrange.interpolate s (x : ι → F) r
  have hr : R.natDegree < s.card := by
    by_cases h : R = 0
    · simpa [h] using hs
    exact (natDegree_lt_iff_degree_lt h).mpr (Lagrange.degree_interpolate_lt r x.injective.injOn)
  refine ⟨U+L*R, ?_, ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le (hU.trans (Nat.le_add_left _ _))
      (natDegree_mul_le.trans ?_))
    unfold L
    rw [natDegree_pow,natDegree_X_sub_C, mul_one]
    omega
  · intro i hi
    have hn : L.eval (x i) ≠ 0 := by
      rw [show L = (X-C a)^(d+1) from rfl,eval_pow,eval_sub,eval_X,eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr (ha i hi))
    rw [eval_add,eval_mul,Lagrange.eval_interpolate_at_node r x.injective.injOn hi]
    unfold r
    rw [mul_div_cancel₀ _ hn, add_sub_cancel]
  · intro j
    have hdv : X^(d+1) ∣ taylor a (L*R) := by
      rw [X_pow_dvd_taylor_iff_X_sub_C_pow_dvd]
      exact dvd_mul_right _ _
    rw [←taylor_coeff,map_add,coeff_add,hc,X_pow_dvd_iff.mp hdv _ j.isLt,add_zero]
def pencilSeed (z β : F) : F[X] →+* F[X] :=
  eval₂RingHom C (C z + X * C β)
@[simp] theorem seed_C (z β u : F) : pencilSeed z β (C u) = C u :=
  eval₂_C _ _
@[simp] theorem seed_X (z β : F) : pencilSeed z β X = C z + X * C β :=
  eval₂_X _ _
def ray (Q : DifferentialPolynomial F[X] d) (a z β : F) (f : F[X]) (b : Fin (d+1) → F) :=
  MvPolynomial.eval₂Hom (pencilSeed z β) (fun v : JetVariable d =>
    v.elim (C a) (fun j => C ((hasseDeriv j.val f).eval a) + X * C (b j))) Q
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset
open scoped Classical
variable {σ E : Type*} [Field E] {w : σ → ℕ} {c : σ → E}
  {P : Ideal (RingN σ E)}
def downstairs (w : σ → ℕ) (c : σ → E) (P : Ideal (RingN σ E)) :=
  P.comap (pull w c).toRingHom
theorem prime_down (hp : P.IsPrime) :
    (downstairs w c P).IsPrime := hp.comap _
theorem point_down {x : σ → E} (hx : x ∈ zeroLocus E P) :
    project w c x ∈ zeroLocus E (downstairs w c P) := by
  intro g hg
  have he := hx _ (show pull w c g ∈ P from hg)
  rwa [aeval_eq_eval,eval_pull,←aeval_eq_eval] at he
theorem positive_down [Fintype σ] [IsAlgClosed E] (hp : 0 < dim P) (hw : ∀ i, 0 < w i) :
    0 < dim (downstairs w c P) := by
  by_contra! h
  have hf := (finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero
    (downstairs w c P)).mpr (Nat.eq_zero_of_le_zero h)
  have hx : zeroLocus E P ⊆
      (↑(hf.toFinset.biUnion (fibre w c)) : Set (σ → E)) := by
    intro x hx
    exact mem_biUnion.mpr ⟨project w c x, hf.mem_toFinset.mpr (point_down hx),
      (mem_fibre hw).mpr rfl⟩
  have hfin := (hf.toFinset.biUnion (fibre w c)).finite_toSet.subset hx
  exact hp.ne' ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero P).mp hfin)
end Koala73.Geometry
end
end
end GroupLegacyPart013

section GroupLegacyPart014
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable [Finite σ] {T S : Finset (σ → k)} {I J P : Ideal (MvPolynomial σ k)} {d : ℕ} {b : ℕ → ℚ}
def rate (b : ℕ → ℚ) (I : Ideal R) : ℚ :=
  b (dim I) * (affineHilbertPolynomial I).leadingCoeff
def Low (b : ℕ → ℚ) (T : Finset (σ → k)) (I : Ideal R) : Prop :=
  Cap (volume I T) (dim I) (rate b I)
theorem Low.zero (hz : b 0 = 1) (h : dim I = 0) : Low b T I := by
  rw [Low,rate,Polynomial.leadingCoeff,show (affineHilbertPolynomial I).natDegree = 0 from h,
    h,hz,one_mul]
  exact ⟨Polynomial.C ((affineHilbertPolynomial I).coeff 0),by simp,by simp,
    Eventually.of_forall fun N => by rw [Polynomial.eval_C]; exact volume_dim_zero _ h _ _⟩
theorem Low.top (hz : b 0 = 1) : Low b T (⊤ : Ideal R) :=
  Low.zero hz (by simp [dim])
theorem Low.sub (hl : Low b T I) (hs : S ⊆ T) : Low b S I := by
  obtain ⟨Q,hq,hc,he⟩ := hl
  refine ⟨Q,hq,hc,?_⟩
  filter_upwards [he] with n hn
  exact le_trans (by exact_mod_cast (sum_le_sum_of_subset hs :
    volume I S n ≤ volume I T n)) hn
theorem Low.at_degree (hl : Low b T I) (hd : dim I ≤ d) :
    Cap (volume I T) d (b d * (affineHilbertPolynomial I).coeff d) := by
  rcases hd.eq_or_lt with he|he
  · subst d; exact hl
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt he,mul_zero]
  exact cap_raise hl he le_rfl
theorem Low.combine (hb : ∀ n, 0 < b n) (g : R)
    (ha : Low b T (I ⊔ Ideal.span {g})) (hc : Low b T (I.colon {g})) : Low b T I := by
  have h₁ : dim (I ⊔ Ideal.span {g}) ≤ dim I :=
    natDegree_affineHilbertPolynomial_le_of_le le_sup_left
  have h₂ : dim (I.colon {g}) ≤ dim I := natDegree_affineHilbertPolynomial_le_of_le Ideal.le_colon
  refine Cap.plus (volume_subadd I g T) (ha.at_degree h₁) (hc.at_degree h₂) ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hp_step (dim I) I g le_rfl) (hb _ |>.le)
theorem large_bot (ht : b (Nat.card σ) < (T.card : ℚ)) : ¬ Low b T (⊥ : Ideal R) := by
  rintro ⟨Q,hq,hc,he⟩
  let H := affineHilbertPolynomial (⊥ : Ideal R)
  let M := Polynomial.C (T.card : ℚ) * H
  have hd : dim (⊥ : Ideal R) = Nat.card σ := natDegree_affineHilbertPolynomial_bot
  have hm : M.natDegree ≤ dim (⊥ : Ideal R) := Polynomial.natDegree_C_mul_le _ _
  have hh : Q.coeff (dim (⊥ : Ideal R)) < M.coeff (dim (⊥ : Ideal R)) := by
    refine hc.trans_lt ?_
    rw [rate,Polynomial.coeff_C_mul]
    exact mul_lt_mul_of_pos_right (by rwa [hd])
      (leadingCoeff_affineHilbertPolynomial_pos bot_ne_top)
  obtain ⟨n,h₁,h₂,h₃⟩ := (he.and ((cap_lower hq hm hh).and
    (eventually_eval_affineHilbertPolynomial (⊥ : Ideal R)))).exists
  apply (not_lt_of_ge h₁)
  rw [volume_bot,Nat.cast_mul,←h₃]
  simpa only [M,H,Polynomial.eval_mul,Polynomial.eval_C] using h₂
theorem prime_of_large (hz : b 0 = 1) (hb : ∀ n, 0 < b n) (hi : ¬ Low b T I) :
    ∃ P : Ideal R, P.IsPrime ∧ ¬ Low b T P ∧ dim P ≤ dim I := by
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal R)) with
  | h I ih =>
    by_cases hp : I.IsPrime
    · exact ⟨I,hp,hi,le_rfl⟩
    have hn : I ≠ ⊤ := fun he => hi (he.symm ▸ Low.top hz)
    have he : ∃ f g : R, f*g ∈ I ∧ f ∉ I ∧ g ∉ I := by
      by_contra! h
      exact hp ⟨hn,fun {f g} hm => or_iff_not_imp_left.mpr (h f g hm)⟩
    obtain ⟨f,g,hfg,hf,hg⟩ := he
    have ha : I < I ⊔ Ideal.span {g} := lt_of_le_not_ge le_sup_left
      (fun h => hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
    have hc : I < I.colon {g} := lt_of_le_not_ge Ideal.le_colon
      (fun h => hf (h (Submodule.mem_colon_singleton.mpr hfg)))
    by_cases hm : Low b T (I ⊔ Ideal.span {g})
    · obtain ⟨P,hp,he,hd⟩ := ih _ hc (fun h => hi (Low.combine hb g hm h))
      exact ⟨P,hp,he,hd.trans (natDegree_affineHilbertPolynomial_le_of_le hc.le)⟩
    · obtain ⟨P,hp,he,hd⟩ := ih _ ha hm
      exact ⟨P,hp,he,hd.trans (natDegree_affineHilbertPolynomial_le_of_le ha.le)⟩
structure Selected (b : ℕ → ℚ) (T : Finset (σ → k)) (P : Ideal R) : Prop where
  prime : P.IsPrime
  positive : 0 < dim P
  upper : dim P ≤ Nat.card σ
  heavy : ¬ Low b T P
  below : ∀ J : Ideal R, dim J < dim P → Low b T J
theorem select_profile (hz : b 0 = 1) (hb : ∀ n, 0 < b n) (ht : b (Nat.card σ) < (T.card : ℚ)) :
    ∃ P, Selected b T P := by
  let F := fun d => ∃ I : Ideal R, ¬ Low b T I ∧ dim I = d
  have he : ∃ d, F d := ⟨_,⊥,large_bot ht,rfl⟩
  obtain ⟨I,hi,hd⟩ := Nat.find_spec he
  obtain ⟨P,hp,hp',hpi⟩ := prime_of_large hz hb hi
  refine ⟨P,hp,Nat.pos_of_ne_zero (fun h => hp' (Low.zero hz h)),?_,hp',?_⟩
  · exact hpi.trans (hd.le.trans (Nat.find_min' he
      ⟨⊥,large_bot ht,natDegree_affineHilbertPolynomial_bot⟩))
  · intro J hJ
    exact of_not_not fun h => Nat.find_min he ((hJ.trans_le hpi).trans_eq hd) ⟨J,h,rfl⟩
structure Concentrated (b : ℚ) (T : Finset (σ → k)) (P : Ideal R) where
  p : ℕ → ℚ
  pos : ∀ n, 0 < p n
  gap : p (dim P - 1) * b ≤ p (dim P)
  chosen : Selected p T P
theorem Concentrated.prime {B : ℚ} (h : Concentrated B T P) : P.IsPrime := h.chosen.prime
theorem Concentrated.positive {B : ℚ} (h : Concentrated B T P) : 0 < dim P := h.chosen.positive
end Koala73.Geometry
end
end
end GroupLegacyPart014

section GroupLegacyPart015
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable [Finite σ] {T S : Finset (σ → k)} {P : Ideal (MvPolynomial σ k)} {b : ℚ}
  {t : ℕ} {g : MvPolynomial σ k}
theorem rate_pos {b : ℕ → ℚ} (hb : ∀ n, 0 < b n) (hp : P.IsPrime) : 0 < rate b P :=
  mul_pos (hb _) (leadingCoeff_affineHilbertPolynomial_pos hp.ne_top)
theorem Concentrated.cut_cap (h : Concentrated b T P) (hb : 0 < b)
    (hs : S ⊆ T) (hg : g ∉ P) (ht : 0 < t) (hv : ∀ x ∈ S, g ∈ thick x t)
    {q : ℚ} (hq : g.totalDegree < q * b * t) :
    Cap (volume P S) (dim P) (q * rate h.p P) := by
  let J := P ⊔ Ideal.span {g}
  obtain ⟨hd,hc⟩ :=
    principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime h.prime hg le_rfl
  have hp := h.positive
  have hj : dim J < dim P := hd.trans_lt (Nat.sub_lt hp (by decide))
  have hi := ((h.chosen.below J hj).sub hs).at_degree hd
  have hpos : 0 < q := by
    by_contra! hq'
    have hm := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hq' hb.le) (Nat.cast_nonneg t)
    exact (Nat.cast_nonneg _).not_gt (hq.trans_le hm)
  refine Cap.accumulate (volume_step P P g S · t Ideal.le_colon hv)
    hi ht hp (mul_pos hpos (rate_pos h.pos h.prime)) ?_
  have hcoef : 0 < (affineHilbertPolynomial P).leadingCoeff :=
    leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hh : 0 < (dim P : ℚ) := by exact_mod_cast hp
  have hh' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hq hh) hcoef
  have hv' : 0 < q * t * (dim P : ℚ) * (affineHilbertPolynomial P).leadingCoeff :=
    mul_pos (mul_pos (mul_pos hpos (by positivity)) hh) hcoef
  calc
    _ ≤ h.p (dim P - 1) * (g.totalDegree * (dim P : ℚ) *
        (affineHilbertPolynomial P).leadingCoeff) := mul_le_mul_of_nonneg_left hc (h.pos _).le
    _ < _ := mul_lt_mul_of_pos_left hh' (h.pos (dim P-1))
    _ = h.p (dim P - 1) * b *
        (q * t * (dim P : ℚ) * (affineHilbertPolynomial P).leadingCoeff) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.gap hv'.le
    _ = _ := by rw [rate]; ring
theorem Concentrated.impose (h : Concentrated b T P) (hb : 0 < b)
    (ht : 0 < t) (hv : ∀ x ∈ sites T P, g ∈ thick x t)
    (hdeg : g.totalDegree < b * (t : ℚ)) : g ∈ P := by
  by_contra hn
  have he := h.cut_cap hb (show sites T P ⊆ T from filter_subset _ _) hn ht hv
    (q := 1) (by rwa [one_mul])
  rw [one_mul,show volume P (sites T P) = volume P T from funext (volume_sites P T)] at he
  exact h.chosen.heavy he
theorem Concentrated.samples (h : Concentrated b T P) (hb : 0 < b) :
    (sites T P).Nonempty := by
  by_contra hn
  have he : (1 : R) ∈ P := h.impose hb (t := 1) (by decide) (fun x hx => (hn ⟨x,hx⟩).elim)
    (by simp [hb])
  exact h.prime.ne_top ((Ideal.eq_top_iff_one _).mpr he)
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73
open Geometry Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative Finset
open Polynomial.Bivariate
variable {F E : Type*} [Field F] [Field E] {ι : Type*} {g D L d m t W B H : ℕ}
theorem centre_eval (φ : F[X] →+* E) (p : F[X]) :
    (p.map (φ.comp C)).eval (φ X) = φ p := by
  have he : (evalRingHom (φ X)).comp (mapRingHom (φ.comp C)) = φ := by
    ext <;> simp
  exact DFunLike.congr_fun he p
end Koala73
end
end
end GroupLegacyPart015

section GroupLegacyPart016
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable [Finite σ] {b : ℚ} {P : Ideal (MvPolynomial σ k)} {T S : Finset (σ → k)}
  {r t N : ℕ}
theorem Concentrated.often (h : Concentrated b T P) :
    ∃ᶠ n : ℕ in atTop, rate h.p P * (n : ℚ)^dim P < (volume P (sites T P) n : ℚ) := by
  by_contra hn
  have he := not_frequently.mp hn
  apply h.chosen.heavy
  refine ⟨Polynomial.monomial (dim P) (rate h.p P),?_,?_,?_⟩
  · rw [Polynomial.natDegree_monomial]; split <;> omega
  · simp [Polynomial.coeff_monomial]
  · filter_upwards [he] with n hh
    rw [Polynomial.eval_monomial,←volume_sites]
    exact le_of_not_gt hh
end Koala73.Geometry
end
end
end GroupLegacyPart016

section GroupLegacyPart017
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable [Finite σ] {w : σ → ℕ}
theorem finite_pull (hw : ∀ i, 0 < w i) (c : σ → k) : (pull w c).toRingHom.Finite := by
  let φ := (pull w c).toRingHom
  have hC (a : k) : φ (C a) = C a := (pull w c).commutes a
  have hX (i : σ) : φ (X i) = C (c i) + X i ^ w i := by simp [φ,pull]
  have ht : φ.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap k R) ?_
    rw [show φ.comp (algebraMap k R) = (algebraMap k R) from RingHom.ext hC]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  apply RingHom.Finite.of_isIntegral_of_finiteType _ ht
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact hC a ▸ φ.isIntegralElem_map
  | add a b ha hb => exact RingHom.IsIntegralElem.add φ ha hb
  | mul_X a i ha =>
    refine RingHom.IsIntegralElem.mul φ ha ?_
    refine ⟨_,Polynomial.monic_X_pow_sub_C (X i - C (c i)) (hw i).ne',?_⟩
    change Polynomial.eval₂RingHom φ (X i) _ = _
    rw [map_sub,map_pow,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,Polynomial.eval₂_C,
      map_sub,hX,hC]
    abel
theorem down_dim (P : Ideal R) (hw : ∀ i, 0 < w i) (c : σ → k) :
    dim (downstairs w c P) = dim P := by
  let J := downstairs w c P
  let g : R ⧸ J →ₐ[k] R ⧸ P := Ideal.quotientMapₐ P (pull w c) le_rfl
  have hg (p : R) : g (Ideal.Quotient.mk J p) = Ideal.Quotient.mk P (pull w c p) := rfl
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · change g.toRingHom.Finite
    apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk J)
    exact (RingHom.Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := P))).comp (finite_pull hw c)
  · intro a b hab
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hg,hg,Ideal.Quotient.eq] at hab
    rw [Ideal.Quotient.eq]
    change (pull w c) (u-v) ∈ P
    rwa [map_sub]
end Koala73.Geometry
end
end
end GroupLegacyPart017

section GroupLegacyPart018
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {A B : Type*} [CommRing A] [CommRing B] {w : σ → ℕ}
  {m n r : ℕ} {p q : MvPolynomial σ A}
def WeightCap (w : σ → ℕ) (m : ℕ) (p : MvPolynomial σ A) : Prop :=
  ∀ a ∈ p.support, Finsupp.weight w a ≤ m
namespace WeightCap
theorem mono (h : WeightCap w m p) (hm : m ≤ n) : WeightCap w n p :=
  fun a ha => (h a ha).trans hm
theorem via (h : WeightCap w m p) {q : MvPolynomial σ B} (hq : q.support ⊆ p.support) :
    WeightCap w m q := fun a ha => h a (hq ha)
theorem mapped (h : WeightCap w m p) (φ : A →+* B) :
    WeightCap w m (map φ p) := h.via (support_map_subset _ _)
theorem var [Nontrivial A] (i : σ) : WeightCap w (w i) (X i : MvPolynomial σ A) := by
  intro a ha
  rw [support_X,mem_singleton] at ha
  simp [ha,Finsupp.weight_single]
theorem const (c : A) : WeightCap w 0 (C c : MvPolynomial σ A) := by
  intro a ha
  by_cases hz : a = 0
  · rw [hz,map_zero]
  rw [mem_support_iff,coeff_C] at ha
  simp [Ne.symm hz] at ha
theorem zero : WeightCap w m (0 : MvPolynomial σ A) := by
  intro a ha; simp at ha
theorem one : WeightCap w 0 (1 : MvPolynomial σ A) := by
  simpa only [map_one] using (const (w := w) (1 : A))
theorem add (h : WeightCap w m p) (hq : WeightCap w m q) : WeightCap w m (p+q) := by
  intro a ha
  exact (mem_union.mp (support_add ha)).elim (h a) (hq a)
theorem sub (h : WeightCap w m p) (hq : WeightCap w m q) : WeightCap w m (p-q) := by
  intro a ha
  exact (mem_union.mp (support_sub _ _ _ ha)).elim (h a) (hq a)
theorem neg (h : WeightCap w m p) : WeightCap w m (-p) := h.via (support_neg σ).le
theorem sum {ι : Type*} {S : Finset ι} {f : ι → MvPolynomial σ A}
    (h : ∀ i ∈ S, WeightCap w m (f i)) : WeightCap w m (∑ i ∈ S, f i) := by
  intro a ha
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp (support_sum ha)
  exact h i hi a he
theorem mul (h : WeightCap w m p) (hq : WeightCap w n q) : WeightCap w (m+n) (p*q) := by
  intro a ha
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp (MvPolynomial.support_mul _ _ ha)
  rw [map_add]; exact Nat.add_le_add (h _ hu) (hq _ hv)
theorem scal (h : WeightCap w m p) (c : A) : WeightCap w m (C c*p) := by
  simpa only [zero_add] using (const c).mul h
theorem pow (h : WeightCap w m p) (j : ℕ) : WeightCap w (j*m) (p^j) := by
  induction j with
  | zero => rw [pow_zero,zero_mul]; exact one
  | succ j ih => rw [pow_succ,Nat.succ_mul j]; exact ih.mul h
theorem pd (h : WeightCap w m p) (i : σ) : WeightCap w (m-w i) (pderiv i p) := by
  intro a ha
  have hx : a + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff]
    exact left_ne_zero_of_mul (by rw [←coeff_pderiv]; exact mem_support_iff.mp ha)
  have he := h _ hx
  rw [map_add,Finsupp.weight_single,one_smul] at he
  omega
theorem pd_mul (h : WeightCap w m p) (i : σ) (hq : WeightCap w (w i+n) q) :
    WeightCap w (m+n) (pderiv i p * q) := by
  by_cases he : w i ≤ m
  · exact ((h.pd i).mul hq).mono (by omega)
  have hh : pderiv i p = 0 := by
    by_contra! hn
    obtain ⟨a,ha⟩ := support_nonempty.mpr hn
    have hx : a + Finsupp.single i 1 ∈ p.support := by
      rw [mem_support_iff]
      exact left_ne_zero_of_mul (by rw [←coeff_pderiv]; exact mem_support_iff.mp ha)
    have hu := h _ hx
    rw [map_add,Finsupp.weight_single,one_smul] at hu
    omega
  rw [hh,zero_mul]
  exact zero
theorem fee [Fintype σ] {p : R} (h : WeightCap w m p) (c : σ → k) :
    (pull w c p).totalDegree ≤ m := by
  rw [as_sum p,map_sum]
  exact totalDegree_finsetSum_le fun a ha => (fee_term _ _ _ _).trans (h _ ha)
end WeightCap
end Koala73.Geometry
end
end
end GroupLegacyPart018

section GroupLegacyPart019
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {ι : Type*} [Fintype σ] [Fintype ι] {b : σ → ι} {m n : ℕ}
def colour (b : σ → ι) (i : ι) : σ → ℕ := fun j => if b j = i then 1 else 0
abbrev Block (b : σ → ι) (i : ι) := {j : σ // b j = i}
def restrictExp (b : σ → ι) (a : σ →₀ ℕ) (i : ι) : Block b i →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => a j.val)
def combineExp (b : σ → ι) (A : ∀ i, Block b i →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => A (b j) ⟨j,rfl⟩)
omit [Fintype ι] in
theorem restrict_combine (A : ∀ i, Block b i →₀ ℕ) (i : ι) :
    restrictExp b (combineExp b A) i = A i := by
  ext ⟨j,hj⟩
  subst i
  rfl
omit [Fintype ι] in
theorem restrict_weight (a : σ →₀ ℕ) (i : ι) :
    Finsupp.weight (colour b i) a = Finsupp.degree (restrictExp b a i) := by
  rw [Finsupp.weight_eq_sum,Finsupp.degree_eq_sum]
  simp only [colour,smul_eq_mul,mul_ite,mul_one,mul_zero,←sum_filter]
  exact sum_subtype _ (fun j => mem_filter.trans (and_iff_right (mem_univ j))) (fun j => a j)
def InBox (b : σ → ι) (n : ℕ) (a : σ →₀ ℕ) : Prop :=
  ∀ i, Finsupp.weight (colour b i) a ≤ n
theorem exp_card (b : σ → ι) (n : ℕ) :
    Finite {a : σ →₀ ℕ // InBox b n a} ∧
    Nat.card {a : σ →₀ ℕ // InBox b n a} ≤
      ∏ i, (n + Fintype.card (Block b i)).choose (Fintype.card (Block b i)) := by
  let f : {a : σ →₀ ℕ // InBox b n a} →
      (∀ i, ↥(Finsupp.degreeLEFinset (Block b i) n)) := fun a i =>
    ⟨restrictExp b a.val i,Finsupp.mem_degreeLEFinset.mpr
      ((restrict_weight _ i).symm.le.trans (a.property i))⟩
  have hi : Function.Injective f := by
    intro a c h
    apply Subtype.ext
    ext j
    exact congrArg (fun u => (u : Block b (b j) →₀ ℕ) ⟨j,rfl⟩)
      (congrArg Subtype.val (congrFun h (b j)))
  refine ⟨Finite.of_injective f hi,?_⟩
  have hh := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α := (∀ i, ↥(Finsupp.degreeLEFinset (Block b i) n))),
    Fintype.card_pi] at hh
  simpa only [Fintype.card_coe,Finsupp.card_degreeLEFinset] using hh
abbrev BoxExps (b : σ → ι) (n : ℕ) := {a : σ →₀ ℕ // InBox b n a}
instance finite_box (b : σ → ι) (n : ℕ) : Fintype (BoxExps b n) :=
  let _ := (exp_card b n).1
  Fintype.ofFinite _
theorem split_exp {τ : Type*} (v : τ →₀ ℕ) (hv : Finsupp.degree v ≤ n+1) :
    ∃ x y : τ →₀ ℕ, x+y=v ∧ Finsupp.degree x ≤ n ∧ Finsupp.degree y ≤ 1 := by
  by_cases he : v = 0
  · exact ⟨0,0,by simp [he],by simp,by simp⟩
  obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr he
  obtain ⟨u,rfl⟩ := lower_term (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
  rw [map_add,Finsupp.degree_single] at hv
  exact ⟨u,_,rfl,by omega,by simp⟩
theorem InBox.split {a : σ →₀ ℕ} (ha : InBox b (n+1) a) :
    ∃ x y : σ →₀ ℕ, x+y=a ∧ InBox b n x ∧ InBox b 1 y := by
  have hd (i : ι) : Finsupp.degree (restrictExp b a i) ≤ n+1 := by
    rw [←restrict_weight]; exact ha i
  choose x y hx using fun i => split_exp _ (hd i)
  refine ⟨combineExp b x,combineExp b y,?_,?_,?_⟩
  · ext j
    exact congrArg (fun g : Block b (b j) →₀ ℕ => g ⟨j,rfl⟩) (hx (b j)).1
  · intro i; rw [restrict_weight,restrict_combine]; exact (hx i).2.1
  · intro i; rw [restrict_weight,restrict_combine]; exact (hx i).2.2
end Koala73.Geometry
end
end
end GroupLegacyPart019

section GroupLegacyPart020
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {ι : Type*} [Fintype σ] [Fintype ι] {b : σ → ι} {m n : ℕ}
abbrev Blocks (b : σ → ι) := BoxExps b 1
def unitExp (b : σ → ι) (j : σ) : Blocks b := ⟨Finsupp.single j 1,
  fun i => by rw [Finsupp.weight_single,one_smul]; unfold colour; split <;> decide⟩
def seg (b : σ → ι) : MvPolynomial (Blocks b) k →ₐ[k] R :=
  aeval (fun a => monomial a.val 1)
def segPoint (b : σ → ι) (x : σ → k) : Blocks b → k :=
  fun i => eval x (monomial i.val 1)
omit [Fintype σ] [Fintype ι] in
theorem seg_X (i : Blocks b) :
    seg b (X i : MvPolynomial (Blocks b) k) = monomial i.val 1 := by simp [seg]
omit [Fintype σ] [Fintype ι] in
theorem seg_unit (j : σ) : seg b (X (unitExp b j) : MvPolynomial (Blocks b) k) = X j := by
  rw [seg_X]; rfl
omit [Fintype σ] [Fintype ι] in
@[simp] theorem seg_coord (x : σ → k) (j : σ) : segPoint b x (unitExp b j) = x j :=
  by change eval x (X j) = _; rw [eval_X]
omit [Fintype σ] [Fintype ι] in
theorem segPoint_inj (b : σ → ι) : Function.Injective (segPoint (k := k) b) := by
  intro x y h
  exact funext fun j => by simpa using congrFun h (unitExp b j)
omit [Fintype σ] [Fintype ι] in
theorem seg_eval (x : σ → k) (Q : MvPolynomial (Blocks b) k) :
    eval (segPoint b x) Q = eval x (seg b Q) := by
  have he : (aeval (segPoint b x) : MvPolynomial (Blocks b) k →ₐ[k] k) = (aeval x).comp (seg (k := k) b) := by
    ext i; rw [aeval_X,AlgHom.comp_apply,seg_X,aeval_eq_eval]; rfl
  simpa only [aeval_eq_eval, AlgHom.comp_apply] using DFunLike.congr_fun he Q
omit [Fintype σ] [Fintype ι] in
theorem seg_surj (b : σ → ι) : Function.Surjective (seg (k := k) b) := by
  have he : (seg (k := k) b).comp (rename (unitExp b)) = AlgHom.id k R := by
    ext i
    rw [AlgHom.comp_apply,rename_X,seg_unit,AlgHom.id_apply]
  exact fun g => ⟨_,DFunLike.congr_fun he g⟩
theorem seg_monomial {a : σ →₀ ℕ} (ha : InBox b n a) (c : k) :
    ∃ Q : MvPolynomial (Blocks b) k, Q.totalDegree ≤ n ∧ seg b Q = monomial a c := by
  induction n generalizing a with
  | zero =>
    have he : a = 0 := by
      ext j
      have h₀ := ha (b j)
      rw [restrict_weight] at h₀
      have hh := (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h₀)
      exact congrArg (fun g : Block b (b j) →₀ ℕ => g ⟨j,rfl⟩) hh
    subst a
    exact ⟨C c,by simp, by simp [monomial_zero']⟩
  | succ n ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := ha.split
    obtain ⟨Q,hq,he⟩ := ih hu
    refine ⟨Q * X ⟨v,hv⟩, (totalDegree_mul _ _).trans
      (Nat.add_le_add hq (totalDegree_X _).le),?_⟩
    rw [map_mul,seg_X,he,monomial_mul_monomial,mul_one]
theorem seg_lift {p : R} (hp : ∀ i, WeightCap (colour b i) n p) :
    ∃ Q : MvPolynomial (Blocks b) k, Q.totalDegree ≤ n ∧ seg b Q = p := by
  choose f hf he using fun a : ↥p.support => seg_monomial (b := b) (n := n) (a := a.val)
    (fun i => hp i _ a.property) (p.coeff a.val)
  refine ⟨∑ a, f a,totalDegree_finsetSum_le (fun i _ => hf i),?_⟩
  rw [map_sum]
  simp_rw [he]
  exact (sum_attach p.support (fun a => monomial a (p.coeff a))).trans (as_sum p).symm
theorem seg_weight {Q : MvPolynomial (Blocks b) k} (hq : Q.totalDegree ≤ n) (i : ι) :
    WeightCap (colour b i) n (seg b Q) := by
  rw [as_sum Q,map_sum]
  refine WeightCap.sum fun a ha => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod,show seg b (C (Q.coeff a)) = C (Q.coeff a) from (seg b).commutes _]
  apply WeightCap.scal
  have hb : Finsupp.degree a ≤ n := (le_totalDegree ha).trans hq
  rw [Finsupp.degree_eq_sum] at hb
  suffices hw : ∀ S : Finset (Blocks b),
      WeightCap (colour b i) (∑ j ∈ S, a j) (∏ j ∈ S, seg b (X j ^ a j : MvPolynomial (Blocks b) k)) from
    (hw _).mono hb
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact WeightCap.one
  | @insert j S hj ih =>
    rw [sum_insert hj,prod_insert hj,map_pow,seg_X]
    have hw : WeightCap (colour b i) 1 (monomial j.val (1:k)) := by
      intro e he
      rw [mem_singleton.mp (support_monomial_subset he)]
      exact j.property i
    exact ((hw.pow _).mono (by simp)).mul ih
end Koala73.Geometry
end
end
end GroupLegacyPart020

section GroupLegacyPart021
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {ι : Type*} [Fintype σ] [Fintype ι] {b : σ → ι} {m n : ℕ}
def graph (b : σ → ι) (k : Type*) [Field k] := RingHom.ker (seg (k := k) b)
theorem graph_dim (b : σ → ι) : dim (graph b k) = Nat.card σ := by
  let g : MvPolynomial (Blocks b) k ⧸ graph b k →ₐ[k] R ⧸ (⊥ : Ideal R) :=
    Ideal.quotientMapₐ ⊥ (seg b) (by
      intro p hp; exact RingHom.mem_ker.mp hp)
  have he (p) : g (Ideal.Quotient.mk (graph b k) p) = Ideal.Quotient.mk ⊥ (seg b p) := rfl
  rw [← natDegree_affineHilbertPolynomial_bot (k := k)]
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := seg_surj b x
    exact ⟨_, he y⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [he,he,Ideal.Quotient.eq] at h
    rw [Ideal.Quotient.eq,graph,RingHom.mem_ker,map_sub]
    exact h
theorem graph_hf (b : σ → ι) (N : ℕ) :
    affineHilbertFunction (graph b k) N ≤
      ∏ i, (N + Fintype.card (Block b i)).choose (Fintype.card (Block b i)) := by
  let V := quotientDegreeLE (graph b k) N
  let e := Ideal.quotientKerAlgEquivOfSurjective (seg_surj (k := k) b)
  let h : V →ₗ[k] R := e.toAlgHom.toLinearMap.comp V.subtype
  let f : V →ₗ[k] (BoxExps b N → k) :=
    LinearMap.pi fun i => (lcoeff k i.val).comp h
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨p,hp,he⟩ := mem_quotientDegreeLE.mp x.property
    have hv : h x = seg b p := by
      change e x.val = seg b p
      rw [← he]
      exact Ideal.quotientKerAlgEquivOfSurjective_mk _ _
    have hz : h x = 0 := by
      by_contra! hn
      obtain ⟨a,ha⟩ := support_nonempty.mpr hn
      have ht : InBox b N a := by
        rw [hv] at ha
        exact fun i => seg_weight hp i a ha
      exact mem_support_iff.mp ha (congrFun hx (⟨a,ht⟩ : BoxExps b N))
    apply Subtype.ext
    exact e.injective (hz.trans (map_zero e).symm)
  have hc := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,←Nat.card_eq_fintype_card] at hc
  exact hc.trans (exp_card b N).2
omit [Fintype σ] [Fintype ι] in
theorem graph_thick (x : σ → k) (N : ℕ) :
    thick (segPoint b x) N ≤ (thick x N).comap (seg b) := by
  have hm : (thick (segPoint b x) 1).map (seg b) ≤ thick x 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change seg b p ∈ thick x 1
    rw [thick_one,aeval_eq_eval,←seg_eval,←aeval_eq_eval]
    exact thick_one.mp hp
  rw [← Ideal.map_le_iff_le_comap,thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
  exact Ideal.pow_right_mono hm _
theorem graph_local (b : σ → ι) (x : σ → k) (N : ℕ) :
    affineHilbertFunction (⊥ : Ideal R) N ≤ localSize (graph b k) (segPoint b x) N := by
  let J := graph b k ⊔ thick (segPoint b x) (N+1)
  let g : MvPolynomial (Blocks b) k ⧸ J →ₐ[k] R ⧸ thick x (N+1) :=
    Ideal.quotientMapₐ _ (seg b) (sup_le (by
      intro p hp
      rw [Ideal.mem_comap]
      rw [RingHom.mem_ker.mp hp]
      exact Ideal.zero_mem _) (graph_thick _ _))
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q,rfl⟩ := seg_surj b p
    exact ⟨Ideal.Quotient.mk J q,rfl⟩
  exact (thick_equiv x N).some.finrank_eq.le.trans
    (LinearMap.finrank_le_finrank_of_surjective (f := g.toLinearMap) hg)
theorem graph_volume (b : σ → ι) (T : Finset (σ → k)) (N : ℕ) :
    T.card * affineHilbertFunction (⊥ : Ideal R) N ≤
      volume (graph b k) (T.image (segPoint b)) N := by
  rw [volume,sum_image (segPoint_inj b).injOn]
  simpa using sum_le_sum (s := T) fun x _ => graph_local b x N
end Koala73.Geometry
end
end
end GroupLegacyPart021

section GroupLegacyPart022
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {ι : Type*} [Fintype σ] [Fintype ι] {b : σ → ι} {m n : ℕ}
variable {p : ℕ → ℚ}
theorem select_under {T : Finset (σ → k)} {A : Ideal R}
    (hz : p 0 = 1) (hb : ∀ n, 0 < p n) (ht : ¬ Low p T A) :
    ∃ P, Selected p T P ∧ dim P ≤ dim A := by
  let F := fun d => ∃ I : Ideal R, ¬ Low p T I ∧ dim I = d
  have he : ∃ d, F d := ⟨_,A,ht,rfl⟩
  obtain ⟨I,hi,hd⟩ := Nat.find_spec he
  obtain ⟨P,hp,hp',hpi⟩ := prime_of_large hz hb hi
  have hu : dim P ≤ dim A := hpi.trans (hd.le.trans (Nat.find_min' he ⟨A,ht,rfl⟩))
  refine ⟨P,⟨hp,Nat.pos_of_ne_zero (fun h => hp' (Low.zero hz h)),?_,hp',?_⟩,hu⟩
  · exact hu.trans ((natDegree_affineHilbertPolynomial_le_of_le bot_le).trans_eq
      natDegree_affineHilbertPolynomial_bot)
  · intro J hJ
    exact of_not_not fun h => Nat.find_min he ((hJ.trans_le hpi).trans_eq hd) ⟨J,h,rfl⟩
def GraphBill (b : σ → ι) (c : ℕ) : Prop :=
  ∀ n : ℕ, (∏ i, (n + Fintype.card (Block b i)).choose (Fintype.card (Block b i))) ≤
    c * (n + Nat.card σ).choose (Nat.card σ)
theorem GraphBill.leading {c : ℕ} (h : GraphBill b c) :
    (affineHilbertPolynomial (graph b k)).leadingCoeff ≤
      c * (affineHilbertPolynomial (⊥ : Ideal (MvPolynomial σ k))).leadingCoeff := by
  let A := graph b k
  let H := affineHilbertPolynomial (⊥ : Ideal R)
  let f := Polynomial.C (c : ℚ) * H
  have hd : dim A = H.natDegree :=
    (graph_dim b).trans natDegree_affineHilbertPolynomial_bot.symm
  have hf : f.natDegree ≤ dim A := (Polynomial.natDegree_C_mul_le _ _).trans_eq hd.symm
  by_contra! hh
  have ht : f.coeff (dim A) < (affineHilbertPolynomial A).coeff (dim A) := by
    rw [Polynomial.coeff_C_mul,congrArg H.coeff hd]
    exact hh
  obtain ⟨n,hn,he,hg⟩ := ((cap_lower hf le_rfl ht).and
    ((eventually_eval_affineHilbertPolynomial (⊥ : Ideal R)).and
      (eventually_eval_affineHilbertPolynomial A))).exists
  rw [hg,Polynomial.eval_mul,Polynomial.eval_C,show H = _ from rfl,he] at hn
  have hv := graph_hf (k := k) b n
  have hc : affineHilbertFunction A n ≤ c * affineHilbertFunction (⊥ : Ideal R) n := by
    rw [affineHilbertFunction_bot]
    exact hv.trans (h n)
  exact hn.not_ge (by exact_mod_cast hc)
theorem GraphBill.large {c : ℕ} (h : GraphBill b c) {T : Finset (σ → k)}
    (hp : ∀ n, 0 < p n) (ht : p (Nat.card σ) * c < (T.card : ℚ)) :
    ¬ Low p (T.image (segPoint b)) (graph b k) := by
  rintro ⟨Q,hq,hc,he⟩
  let H := affineHilbertPolynomial (⊥ : Ideal R)
  let M := Polynomial.C (T.card : ℚ) * H
  have hd : dim (graph b k) = H.natDegree :=
    (graph_dim b).trans natDegree_affineHilbertPolynomial_bot.symm
  have hm : M.natDegree ≤ dim (graph b k) := (Polynomial.natDegree_C_mul_le _ _).trans_eq hd.symm
  have hh : Q.coeff (dim (graph b k)) < M.coeff (dim (graph b k)) := by
    refine hc.trans_lt ?_
    rw [rate,Polynomial.coeff_C_mul,graph_dim]
    refine (mul_le_mul_of_nonneg_left (h.leading (k := k)) (hp _).le).trans_lt ?_
    rw [←mul_assoc,←natDegree_affineHilbertPolynomial_bot (σ := σ) (k := k)]
    exact mul_lt_mul_of_pos_right (by rwa [natDegree_affineHilbertPolynomial_bot])
      (leadingCoeff_affineHilbertPolynomial_pos bot_ne_top)
  obtain ⟨n,h₁,h₂,h₃⟩ := (he.and ((cap_lower hq hm hh).and
    (eventually_eval_affineHilbertPolynomial (⊥ : Ideal R)))).exists
  apply (not_lt_of_ge h₁)
  rw [Polynomial.eval_mul,Polynomial.eval_C,show H = _ from rfl,h₃] at h₂
  exact h₂.trans_le (by exact_mod_cast graph_volume b T n)
theorem GraphBill.choose {c : ℕ} (h : GraphBill b c) {T : Finset (σ → k)}
    (hz : p 0 = 1) (hp : ∀ n, 0 < p n) (ht : p (Nat.card σ) * c < (T.card : ℚ)) :
    ∃ P, Selected p (T.image (segPoint b)) P ∧ dim P ≤ Nat.card σ := by
  simpa only [graph_dim] using select_under hz hp (h.large hp ht)
end Koala73.Geometry
end
end
end GroupLegacyPart022

section GroupLegacyPart023
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable [Finite σ] {T S : Finset (σ → k)} {P : Ideal (MvPolynomial σ k)} {b : ℚ}
  {t : ℕ} {g : MvPolynomial σ k}
theorem Concentrated.cut_relative (h : Concentrated b T P) (hb : 0 < b)
    (hs : S ⊆ T) (hg : g ∉ P) (ht : 0 < t) {g' : R} (hmod : g - g' ∈ P) (hv : ∀ x ∈ S, g' ∈ thick x t)
    {q : ℚ} (hq : g.totalDegree < q * b * t) :
    Cap (volume P S) (dim P) (q * rate h.p P) := by
  let J := P ⊔ Ideal.span {g}
  obtain ⟨hd,hc⟩ :=
    principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime h.prime hg le_rfl
  have hp := h.positive
  have hj : dim J < dim P := hd.trans_lt (Nat.sub_lt hp (by decide))
  have hi := ((h.chosen.below J hj).sub hs).at_degree hd
  have hpos : 0 < q := by
    by_contra! hq'
    have hm := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hq' hb.le) (Nat.cast_nonneg t)
    exact (Nat.cast_nonneg _).not_gt (hq.trans_le hm)
  have he : P ⊔ Ideal.span {g'} = P ⊔ Ideal.span {g} := by
    refine le_antisymm (sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
      (sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
    · have hu := (P ⊔ Ideal.span {g}).sub_mem
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)) (Ideal.mem_sup_left hmod)
      rwa [sub_sub_cancel] at hu
    · have hu := (P ⊔ Ideal.span {g'}).add_mem
        (Ideal.mem_sup_left hmod) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g'))
      rwa [sub_add_cancel] at hu
  have hstep := fun N => volume_step P P g' S N t Ideal.le_colon hv
  rw [he] at hstep
  refine Cap.accumulate hstep
    hi ht hp (mul_pos hpos (rate_pos h.pos h.prime)) ?_
  have hcoef : 0 < (affineHilbertPolynomial P).leadingCoeff :=
    leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hh : 0 < (dim P : ℚ) := by exact_mod_cast hp
  have hh' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hq hh) hcoef
  have hv' : 0 < q * t * (dim P : ℚ) * (affineHilbertPolynomial P).leadingCoeff :=
    mul_pos (mul_pos (mul_pos hpos (by positivity)) hh) hcoef
  calc
    _ ≤ h.p (dim P - 1) * (g.totalDegree * (dim P : ℚ) *
        (affineHilbertPolynomial P).leadingCoeff) := mul_le_mul_of_nonneg_left hc (h.pos _).le
    _ < _ := mul_lt_mul_of_pos_left hh' (h.pos (dim P-1))
    _ = h.p (dim P - 1) * b *
        (q * t * (dim P : ℚ) * (affineHilbertPolynomial P).leadingCoeff) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.gap hv'.le
    _ = _ := by rw [rate]; ring
theorem Concentrated.impose_relative (h : Concentrated b T P) (hb : 0 < b)
    (ht : 0 < t) {g' : R} (hmod : g - g' ∈ P) (hv : ∀ x ∈ sites T P, g' ∈ thick x t)
    (hdeg : g.totalDegree < b * (t : ℚ)) : g ∈ P := by
  by_contra hn
  have he := h.cut_relative hb (show sites T P ⊆ T from filter_subset _ _) hn ht hmod hv
    (q := 1) (by rwa [one_mul])
  rw [one_mul,show volume P (sites T P) = volume P T from funext (volume_sites P T)] at he
  exact h.chosen.heavy he
end Koala73.Geometry
end
end
end GroupLegacyPart023

section GroupLegacyPart024
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {ι : Type*} [Fintype σ] [Fintype ι] {b : σ → ι} {m n : ℕ}
abbrev lineLift (b : σ → ι) : R →ₐ[k] MvPolynomial (Blocks b) k := rename (unitExp b)
theorem InBox.one_degree {a : σ →₀ ℕ} (h : InBox b 1 a) :
    Finsupp.degree a ≤ Fintype.card ι := by
  calc
    Finsupp.degree a = ∑ i, Finsupp.weight (colour b i) a := by
      simp_rw [Finsupp.weight_eq_sum]
      rw [sum_comm,Finsupp.degree_eq_sum]
      simp [colour]
    _ ≤ ∑ _i : ι, 1 := sum_le_sum (fun i _ => h i)
    _ = _ := by simp
variable {T : Finset (σ → k)} {P : Ideal (MvPolynomial (Blocks b) k)}
  {B : ℚ}
omit [Fintype σ] [Fintype ι] in
theorem seg_back (x : σ → k) (p : R) :
    eval (segPoint b x) (lineLift b p) = eval x p := by
  rw [lineLift, eval_rename]
  have he : segPoint b x ∘ unitExp b = x := by ext i; simp
  rw [he]
omit [Fintype σ] [Fintype ι] in
theorem seg_back_thick {x : σ → k} :
    thick x n ≤ (thick (segPoint b x) n).comap (lineLift b) := by
  have hm : (thick x 1).map (lineLift b) ≤ thick (segPoint b x) 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap,thick_one,aeval_eq_eval,seg_back,←aeval_eq_eval]
    exact thick_one.mp hp
  rw [←Ideal.map_le_iff_le_comap,thick_eq_pow x n,thick_eq_pow (segPoint b x) n,Ideal.map_pow]
  exact Ideal.pow_right_mono hm _
theorem Concentrated.graph_axis (h : Concentrated B (T.image (segPoint b)) P)
    (hc : 1 < B) (hd : (Fintype.card ι : ℚ) < B) (i : Blocks b) :
    X i - lineLift b (monomial i.val (1:k)) ∈ P := by
  refine h.impose (by linarith) (t := 1) (by decide) ?_ ?_
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    rw [thick_one,aeval_eq_eval,map_sub,eval_X,seg_back]
    exact sub_self _
  · have he : (lineLift b (monomial i.val (1:k))).totalDegree ≤ Fintype.card ι :=
      (totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans
        (InBox.one_degree i.property))
    rw [Nat.cast_one,mul_one]
    refine lt_of_le_of_lt (Nat.cast_le.mpr (totalDegree_sub _ _)) ?_
    rw [totalDegree_X,Nat.cast_max,Nat.cast_one]
    exact max_lt hc (lt_of_le_of_lt (Nat.cast_le.mpr he) hd)
theorem Concentrated.graph_mod (h : Concentrated B (T.image (segPoint b)) P)
    (hc : 1 < B) (hd : (Fintype.card ι : ℚ) < B) (Q : MvPolynomial (Blocks b) k) :
    Q - lineLift b (seg b Q) ∈ P := by
  let π := Ideal.Quotient.mkₐ k P
  have he : π = π.comp ((lineLift b).comp (seg b)) := by
    ext i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,seg_X]
    exact Ideal.Quotient.eq.mpr (h.graph_axis hc hd i)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he Q)
theorem Concentrated.graph_le (h : Concentrated B (T.image (segPoint b)) P)
    (hc : 1 < B) (hd : (Fintype.card ι : ℚ) < B) : graph b k ≤ P := by
  intro Q hQ
  have he := h.graph_mod hc hd Q
  rwa [RingHom.mem_ker.mp hQ,map_zero,sub_zero] at he
end Koala73.Geometry
end
end
end GroupLegacyPart024

section GroupLegacyPart025
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {A B : Type*} [CommRing A] [CommRing B] {τ : Type*}
  {w : σ → ℕ} {v : τ → ℕ} {n m : ℕ} {p : MvPolynomial σ A}
theorem WeightCap.decrease (h : WeightCap w n p) (v : σ → ℕ) (hv : ∀ i, v i ≤ w i)
    [Fintype σ] : WeightCap v n p := by
  intro a ha
  refine le_trans ?_ (h a ha)
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hv i)
theorem WeightCap.scale (h : WeightCap w n p) (c : ℕ)
    [Fintype σ] : WeightCap (fun i => c * w i) (c*n) p := by
  intro a ha
  refine le_trans ?_ (Nat.mul_le_mul_left c (h a ha))
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,mul_sum]
  exact sum_le_sum fun i _ => by simp only [smul_eq_mul]; exact le_of_eq (by ring)
theorem WeightCap.of_total {p : MvPolynomial σ A} (h : p.totalDegree ≤ n) :
    WeightCap (fun _ => 1) n p := by
  intro a ha
  rw [←Finsupp.degree_eq_weight_one]
  exact (le_totalDegree ha).trans h
theorem WeightCap.prod {f : τ → MvPolynomial σ A} {g : τ → ℕ} {S : Finset τ}
    (h : ∀ i ∈ S, WeightCap w (g i) (f i)) :
    WeightCap w (∑ i ∈ S, g i) (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; exact one
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
theorem WeightCap.term [Fintype σ]
    (φ : MvPolynomial σ A →+* MvPolynomial τ B) {a : σ →₀ ℕ} {c : A}
    (hc : WeightCap v n (φ (C c))) (hvar : ∀ i, WeightCap v (w i) (φ (X i))) :
    WeightCap v (n + Finsupp.weight w a) (φ (monomial a c)) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod,Finsupp.weight_eq_sum]
  refine hc.mul (WeightCap.prod (fun i _ => ?_))
  rw [map_pow]
  exact (hvar i).pow _
theorem WeightCap.substitute [Fintype σ]
    (h : WeightCap w n p) (φ : MvPolynomial σ A →+* MvPolynomial τ B)
    (hc : ∀ c, WeightCap v 0 (φ (C c))) (hvar : ∀ i, WeightCap v (w i) (φ (X i))) :
    WeightCap v n (φ p) := by
  rw [as_sum p,map_sum]
  refine WeightCap.sum fun i hi => (WeightCap.term _ (hc _) hvar).mono ?_
  rw [zero_add]
  exact h i hi
theorem WeightCap.power [Fintype σ] {a t : σ → ℕ} {p : R}
    (h : WeightCap (fun i => t i * a i) n p) (c : σ → k) :
    WeightCap a n (pull t c p) := by
  refine h.substitute (pull t c).toRingHom (fun r => ?_) (fun i => ?_)
  · change WeightCap a 0 (pull t c (C r))
    rw [show pull t c (C r) = C r from (pull t c).commutes _]
    exact WeightCap.const _
  · change WeightCap a _ (pull t c (X i))
    rw [pull,aeval_X]
    exact ((WeightCap.const _).mono (Nat.zero_le _)).add ((WeightCap.var _).pow _)
end Koala73.Geometry
end
end
end GroupLegacyPart025

section GroupLegacyPart026
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped Polynomial
variable {F : Type*} [Field F] {d g a r H B W : ℕ}
def fee (d g a r : ℕ) : JetVariable d → ℕ
  | none => g
  | some j => a + r * j.val
theorem fee_eval (u : InExp d) :
    Finsupp.weight (fee d 0 a r) u =
      a * totalJetDegree u + r * fullDerivativeJetWeight u := by
  rw [Finsupp.weight_eq_sum,Fintype.sum_option,← degree_in,← weight_in,deg,wt,
    Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  simp only [fee,smul_eq_mul,mul_zero,zero_add]
  apply sum_congr rfl
  intro j _
  simp only [inJet]
  ring
structure Limits {A : Type*} [CommRing A] (H B W : ℕ) (p : MvPolynomial (JetVariable d) A) : Prop where
  label : WeightCap (fee d 1 0 0) H p
  jets : WeightCap (fee d 0 1 0) B p
  index : WeightCap (fee d 0 0 1) W p
variable {ι : Type*} {D m L : ℕ} {x : ι ↪ F} {w : ι → (Polynomial F)}
theorem Limits.mapped {A E : Type*} [CommRing A] [CommRing E] {p : MvPolynomial (JetVariable d) A}
    (h : Limits H B W p) (φ : A →+* E) : Limits H B W (MvPolynomial.map φ p) :=
  ⟨h.label.mapped φ,h.jets.mapped φ,h.index.mapped φ⟩
end Koala73.Geometry
end
end
end GroupLegacyPart026

section GroupLegacyPart027
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open PolynomialDifferential
variable {d H B W H' B' W' : ℕ} {A : Type*} [CommRing A]
  {p q : MvPolynomial (JetVariable d) A}
namespace Limits
theorem mono (h : Limits H B W p) (hz : H ≤ H') (hb : B ≤ B') (hw : W ≤ W') :
    Limits H' B' W' p := ⟨h.label.mono hz,h.jets.mono hb,h.index.mono hw⟩
theorem mul (h : Limits H B W p) (g : Limits H' B' W' q) :
    Limits (H+H') (B+B') (W+W') (p*q) :=
  ⟨h.label.mul g.label,h.jets.mul g.jets,h.index.mul g.index⟩
theorem pow (h : Limits H B W p) (j : ℕ) :
    Limits (j*H) (j*B) (j*W) (p^j) :=
  ⟨h.label.pow j,h.jets.pow j,h.index.pow j⟩
theorem scal (h : Limits H B W p) (a : A) :
    Limits H B W (C a*p) :=
  ⟨h.label.scal a,h.jets.scal a,h.index.scal a⟩
theorem sub (h : Limits H B W p) (g : Limits H B W q) :
    Limits H B W (p-q) := ⟨h.label.sub g.label,h.jets.sub g.jets,h.index.sub g.index⟩
theorem add (h : Limits H B W p) (g : Limits H B W q) :
    Limits H B W (p+q) := ⟨h.label.add g.label,h.jets.add g.jets,h.index.add g.index⟩
theorem sum {τ : Type*} {S : Finset τ} {g : τ → MvPolynomial (JetVariable d) A}
    (h : ∀ i ∈ S, Limits H B W (g i)) : Limits H B W (∑ i ∈ S, g i) :=
  ⟨WeightCap.sum fun i hi => (h i hi).label,WeightCap.sum fun i hi => (h i hi).jets,
    WeightCap.sum fun i hi => (h i hi).index⟩
theorem pd (h : Limits H B W p) (i : JetVariable d) :
    Limits H B W (pderiv i p) :=
  ⟨(h.label.pd i).mono (Nat.sub_le ..),(h.jets.pd i).mono (Nat.sub_le ..),
    (h.index.pd i).mono (Nat.sub_le ..)⟩
theorem const (a : A) : Limits H B W (C a : MvPolynomial (JetVariable d) A) :=
  ⟨(WeightCap.const a).mono (Nat.zero_le _),(WeightCap.const a).mono (Nat.zero_le _),
    (WeightCap.const a).mono (Nat.zero_le _)⟩
theorem label_var [Nontrivial A] :
    Limits 1 0 0 (X none : MvPolynomial (JetVariable d) A) :=
  ⟨WeightCap.var _,WeightCap.var _,WeightCap.var _⟩
theorem jet_var [Nontrivial A] (i : Fin (d+1)) :
    Limits 0 1 i.val (X (some i) : MvPolynomial (JetVariable d) A) := by
  constructor <;> refine (WeightCap.var _).mono ?_ <;> simp [fee]
theorem total (h : Limits H B W p) : p.totalDegree ≤ H+B := by
  refine Finset.sup_le fun a ha => ?_
  have he : Finsupp.degree a =
      Finsupp.weight (fee d 1 0 0) a + Finsupp.weight (fee d 0 1 0) a := by
    rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,
      Finsupp.weight_eq_sum,←sum_add_distrib]
    refine sum_congr rfl ?_
    rintro (_|i) _ <;> simp [fee]
  change Finsupp.degree a ≤ _
  rw [he]
  exact Nat.add_le_add (h.label _ ha) (h.jets _ ha)
end Limits
end Koala73.Geometry
end
end
end GroupLegacyPart027

section GroupLegacyPart028
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial
local notation "Poly" => MvPolynomial σ (Polynomial k)
variable [Fintype σ] {w : σ → ℕ} {n m j : ℕ}
structure Motion (w : σ → ℕ) (n : ℕ) (k : Type*) [Field k] where
  base : MvPolynomial σ (Polynomial k)
  drift : MvPolynomial σ (Polynomial k)
  vector : σ → MvPolynomial σ (Polynomial k)
  low : WeightCap w n base
  low' : WeightCap w n drift
  steps : ∀ i, WeightCap w (w i+n) (vector i)
namespace Motion
variable (V : Motion w n k) {x : σ → (Polynomial k)}
structure Path (x : σ → (Polynomial k)) : Prop where
  deriv : eval x V.drift = Polynomial.derivative (eval x V.base)
  track : ∀ i, eval x (V.vector i) = eval x V.base * Polynomial.derivative (x i)
def run (p : Poly) : Poly := dotC p * V.base + ∑ i, pderiv i p * V.vector i
theorem run_bound {p : Poly} (hp : WeightCap w m p) :
    WeightCap w (m+n) (V.run p) :=
  ((hp.via (dotC_support p)).mul V.low).add
    (WeightCap.sum (fun i _ => hp.pd_mul i (V.steps i)))
theorem run_apply (hx : V.Path x) (p : Poly) :
    eval x (V.run p) = eval x V.base * Polynomial.derivative (eval x p) := by
  let v := fun i => (C (Polynomial.derivative (x i)) : Poly)
  have he := along_eval v x (by simp [v]) p
  rw [←he,run,along,map_add,map_add,map_mul,mul_add,mul_comm _ (eval x (dotC p)),
    map_sum,map_sum,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_mul,hx.track]
  simp only [v,eval_C]
  ring
def follow (p : Poly) : ℕ → Poly
  | 0 => p
  | j+1 => V.run (follow p j) - C (j : (Polynomial k)) * V.drift * follow p j
theorem follow_bound {p : Poly} (hp : WeightCap w m p) (j : ℕ) :
    WeightCap w (m+j*n) (V.follow p j) := by
  induction j with
  | zero => simpa [follow] using hp
  | succ j ih =>
    rw [follow,Nat.succ_mul j,←add_assoc]
    exact (V.run_bound ih).sub (((V.low'.scal _).mul ih).mono (by omega))
theorem remove_power (b y : (Polynomial k)) (j : ℕ) :
    b * Polynomial.derivative (b^j * y) - j * Polynomial.derivative b * (b^j * y) =
      b^(j+1) * Polynomial.derivative y := by
  rw [Polynomial.derivative_mul,Polynomial.derivative_pow]
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one, map_natCast, pow_succ _ (j+1),pow_succ _ j]
    ring
theorem follow_apply (hx : V.Path x) (p : Poly) (j : ℕ) :
    eval x (V.follow p j) = eval x V.base ^ j * Polynomial.derivative^[j] (eval x p) := by
  induction j with
  | zero => simp [follow]
  | succ j ih =>
    rw [follow,map_sub,map_mul,map_mul,eval_C,hx.deriv,V.run_apply hx,ih,
      Function.iterate_succ_apply',remove_power]
end Motion
end Koala73.Geometry
end
end
end GroupLegacyPart028

section GroupLegacyPart029
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial
local notation "Poly" => MvPolynomial σ (Polynomial k)
variable [Fintype σ] {w : σ → ℕ} {n m j : ℕ}
section
open Polynomial
omit [Fintype σ] in
theorem read_taylor (q : (Polynomial k)) (a : k) (D : ℕ) (hd : q.natDegree ≤ D) :
    Polynomial.C (Polynomial.eval a q) =
      ∑ j ∈ range (D+1), hasseDeriv j q * (Polynomial.C a - Polynomial.X)^j := by
  have hb : (taylor Polynomial.X (q.map Polynomial.C)).natDegree < D+1 := by
    rw [natDegree_taylor]
    exact Nat.lt_succ_of_le (natDegree_map_le.trans hd)
  have hh := eval_eq_sum_range' hb (Polynomial.C a - Polynomial.X)
  rw [taylor_eval,sub_add_cancel,eval_map_apply] at hh
  refine hh.trans (sum_congr rfl fun i _ => ?_)
  rw [taylor_coeff,hasseDeriv_map,Polynomial.eval_map,eval₂_C_X]
omit [Fintype σ] in
theorem hasse_from_iterate {j : ℕ} (hn : (j.factorial : k) ≠ 0) (q : (Polynomial k)) :
    Polynomial.C (j.factorial : k)⁻¹ * Polynomial.derivative^[j] q =
      Polynomial.hasseDeriv j q := by
  rw [← Polynomial.factorial_smul_hasseDeriv]
  change Polynomial.C _ * (j.factorial • Polynomial.hasseDeriv j q) = _
  rw [nsmul_eq_mul,←map_natCast (Polynomial.C : k →+* (Polynomial k)),←mul_assoc,
    ←map_mul,inv_mul_cancel₀ hn,map_one,one_mul]
end
end Koala73.Geometry
end
end
end GroupLegacyPart029

section GroupLegacyPart030
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial
local notation "Poly" => MvPolynomial σ (Polynomial k)
variable [Fintype σ] {w : σ → ℕ} {n m j : ℕ}
namespace Motion
variable {p : MvPolynomial σ (Polynomial k)} {v : σ → MvPolynomial σ (Polynomial k)}
def square (V : Motion w n k) : Motion w (2*n) k where
  base := V.base^2
  drift := C 2 * V.run V.base
  vector := fun i => V.vector i * V.base
  low := V.low.pow _
  low' := ((V.run_bound V.low).scal _).mono (by omega)
  steps := fun i => ((V.steps i).mul V.low).mono (by omega)
theorem on_square (V : Motion w n k) {x : σ → (Polynomial k)}
    (ht : ∀ i, eval x (V.vector i) = eval x V.base * Polynomial.derivative (x i)) :
    V.square.Path x := by
  constructor
  · have ha : eval x (V.run V.base) = eval x V.base * Polynomial.derivative (eval x V.base) := by
      let u := fun i => (C (Polynomial.derivative (x i)) : Poly)
      have he := along_eval u x (by simp [u]) V.base
      rw [←he,run,along,map_add,map_add,map_mul,mul_add,mul_comm _ (eval x (dotC V.base)),
        map_sum,map_sum,Finset.mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [map_mul,map_mul,ht]
      simp only [u,eval_C]
      ring
    change eval x (C 2 * V.run V.base) = Polynomial.derivative (eval x (V.base^2))
    rw [map_mul,eval_C,ha,map_pow,Polynomial.derivative_pow]
    norm_num [map_ofNat]; ring
  · intro i
    change eval x (V.vector i * V.base) = eval x (V.base^2) * _
    rw [map_mul,map_pow,ht]
    ring
variable [DecidableEq σ]
def topStep (i : σ) (v : σ → Poly) (p : Poly) (j : σ) :=
  if j = i then -along v p else v j * pderiv i p
def implicitStep (i : σ) (hv : ∀ j, WeightCap w (w j) (v j)) (hp : WeightCap w n p) :
    Motion w n k where
  base := pderiv i p
  drift := 0
  vector := topStep i v p
  low := (hp.pd i).mono (Nat.sub_le ..)
  low' := WeightCap.zero
  steps := by
    intro j
    rw [topStep]
    split
    · have ha : WeightCap w n (along v p) := by
        apply (hp.via (dotC_support p)).add
        refine WeightCap.sum fun q _ => ?_
        exact (hp.pd_mul (n := 0) q ((hv q).mono (Nat.le_add_right ..))).mono (by omega)
      exact ha.neg.mono (Nat.le_add_left ..)
    · exact (hv j).mul ((hp.pd i).mono (Nat.sub_le ..))
theorem implicit_path (i : σ) (hv : ∀ j, WeightCap w (w j) (v j)) (hp : WeightCap w n p)
    (x : σ → (Polynomial k)) (hz : eval x p = 0) (hi : v i = 0)
    (hs : ∀ j, j ≠ i → eval x (v j) = Polynomial.derivative (x j)) :
    (implicitStep i hv hp).square.Path x := by
  apply on_square
  intro j
  change eval x (topStep i v p j) = eval x (pderiv i p) * _
  rw [topStep]
  split
  next hu =>
    subst j
    let u := fun t => (C (Polynomial.derivative (x t)) : Poly)
    have he := along_eval u x (by simp [u]) p
    rw [hz,map_zero,along,map_add,map_sum] at he
    rw [map_neg,along,map_add,map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
    have hsum : (∑ j ∈ univ.erase i, eval x (pderiv j p * v j)) =
        ∑ j ∈ univ.erase i, eval x (pderiv j p * u j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul,map_mul,hs _ (mem_erase.mp hj).1]
      simp [u]
    rw [hi,mul_zero,map_zero,zero_add,hsum]
    rw [map_mul,show eval x (u i) = Polynomial.derivative (x i) by simp [u]] at he
    linear_combination -he
  next hn => rw [map_mul,hs _ hn,mul_comm]
end Motion
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open Polynomial Finset
open scoped Classical
variable {k ι : Type*} [Field k] [Fintype ι] {x : ι → k} {a : k} {M D : ℕ}
theorem mixed_zero (hx : Function.Injective x) (ha : ∀ i, x i ≠ a)
    (hd : D < M + Fintype.card ι) {p : k[X]} (hp : p.natDegree ≤ D)
    (hs : ∀ j : Fin M, eval a (hasseDeriv j.val p) = 0)
    (ht : ∀ i, eval (x i) p = 0) : p = 0 := by
  have h : (X-C a)^M ∣ p := by
    rw [← X_pow_dvd_taylor_iff_X_sub_C_pow_dvd, X_pow_dvd_iff]
    intro j hj
    rw [taylor_coeff]; exact hs ⟨j,hj⟩
  obtain ⟨q,rfl⟩ := h
  by_cases hq : q = 0
  · simp [hq]
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hq, natDegree_pow,
    natDegree_X_sub_C] at hp
  exfalso
  apply hq
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hx _ (by omega)
  intro i
  have hi := ht i
  rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hi
  exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (ha i)))
theorem row_repr (φ : (ι → k) →ₗ[k] k) :
    ∃ c : ι → k, ∀ v, φ v = ∑ i, c i * v i := by
  refine ⟨fun i => φ (Pi.single i 1),fun v => ?_⟩
  have hv : v = ∑ i, v i • (Pi.single i 1 : ι → k) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  conv_lhs => rw [hv,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
theorem mixed_read (hx : Function.Injective x) (ha : ∀ i, x i ≠ a)
    (hd : D < M + Fintype.card ι) (t : k) :
    ∃ (A : Fin M → k) (B : ι → k), ∀ p : k[X], p.natDegree ≤ D →
      eval t p = (∑ j, A j * eval a (hasseDeriv j.val p)) + ∑ i, B i * eval (x i) p := by
  let U := degreeLE k D
  let F : U →ₗ[k] (Fin M ⊕ ι → k) :=
    LinearMap.pi (fun i => (Sum.elim
      (fun j : Fin M => (leval a).comp (hasseDeriv j.val))
      (fun b => leval (x b)) i).comp U.subtype)
  have hi : F.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply Subtype.ext
    have hq : v.val.natDegree ≤ D := natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp v.property)
    exact mixed_zero hx ha hd hq (fun j => congrFun hv (Sum.inl j))
      (fun i => congrFun hv (Sum.inr i))
  obtain ⟨g,hg⟩ := F.exists_leftInverse_of_injective hi
  obtain ⟨c,hc⟩ := row_repr ((leval t).comp (U.subtype.comp g))
  refine ⟨c ∘ Sum.inl, c ∘ Sum.inr,fun p hp => ?_⟩
  let v : U := ⟨p,mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hp)⟩
  have h := hc (F v)
  have he : g (F v) = v := DFunLike.congr_fun hg v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,he,Fintype.sum_sum_type] at h
  exact h
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
namespace Koala73.RectNum73
private def U (d v : ℕ) : ℕ :=
  match d with
  | 0 => v
  | 1 => (0x20c120401fc01f411ec31e461dca1d4f1cd51c5c1be41b6d1af71a821a0e199b192918b8184817d9176b16fe1692162715bd155414ec1485141f13ba135612f31291123011d01171111310b6105a0fff0fa50f4c0ef40e9d0e470df20d9e0d4b0cf90ca80c580c090bbb0b6e0b220ad70a8d0a4409fc09b5096f092a08e608a30861082007e007a10763072606ea06af0675063c060405cd05970562052e04fb04c9049804680439040b03de03b20387035d0334030c02e502bf029a027602530231021001f001d101b30196017a015f0145012c011400fd00e700d200be00ab0099008800780069005b004e00420037002d0024001c0015000f000a0006000300010000 >>> (16 * v)) % 65536
  | 2 => (0x2d3612c2e02b2a02a2a0292e02835f2741d2651925653247ca2397e22b6e21d9a21001202a31f57f1e8951dbe41cf6c1c32c1b7241ab5319fb9194551892717e2e1736a168da15e7e1545514a5f1409b1370912da81247811b78112a810a07101950f9510f13b0e9520e1960da060d2a20cb690c45b0bd770b6bd0b02c0a9c40a38409d6c0977b091b108c0d0868f0813607c02076f20720606d3d068970641305fb105b70057500535004f7004baf0480d044890412303dda03aae0379e034aa031d102f1302c6f029e5027740251c022dc020b401ea301ca901ac5018f70173e0159a0140a0128e0112500fcf00e8b00d5900c3800b2800a28009380085700785006c10060b00562004c600436003b200339002cb002670020d001bc0017400134000fc000cb000a10007d0005f000460003200022000160000d00007000030000100000 >>> (20 * v)) % 1048576
  | _ => 0
def cut (v : ℕ) : ℕ := (0x10101010101020202020303030304040405050506060607070708080909090a0a0b0b0b0c0c0d0d0e0e0f0f1010111112121313141415151617171818191a1a1b1b1c1d1d1e1f1f20212122232324252626272829292a2b2c2d2e2e2f30313233343536373738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636437373737373737373737373737373737373737373737373737373737 >>> (8 * v)) % 256
private theorem valid : TableOK U 2 129 :=
  tableOK_of_check (by decide +kernel)
theorem shifted :
    262144 * billShift 2 55 178 129 3706814 cut < srcShift 2 55 178 22774563 127606 3706814 := by
  have hs : allNat (fun q => decide (129 + 55 - q - cut q ≤ 129)) (178+1) := by decide +kernel
  rw [← fastShiftBill_eq valid (by decide) hs,← fastShiftSource_eq valid (by decide)]
  decide +kernel
end Koala73.RectNum73
end

section
@[instance high] abbrev ringHomAddMonoidHomClassShortcut {α β : Type*} [NonAssocSemiring α]
    [NonAssocSemiring β] : AddMonoidHomClass (α →+* β) α β := RingHomClass.toAddMonoidHomClass
@[instance high] abbrev ringHomMonoidHomClassShortcut {α β : Type*} [NonAssocSemiring α]
    [NonAssocSemiring β] : MonoidHomClass (α →+* β) α β := RingHomClass.toMonoidHomClass
@[instance high] abbrev ringEquivAddMonoidHomClassShortcut {α β : Type*} [NonAssocSemiring α]
    [NonAssocSemiring β] : AddMonoidHomClass (α ≃+* β) α β := RingHomClass.toAddMonoidHomClass
@[instance high] abbrev ringEquivMonoidHomClassShortcut {α β : Type*} [NonAssocSemiring α]
    [NonAssocSemiring β] : MonoidHomClass (α ≃+* β) α β := RingHomClass.toMonoidHomClass
end
end GroupLegacyPart030
