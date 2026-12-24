-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart005
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Symbolic.CurveCertificate
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Local.Coordinates
import ArkLib.ToMathlib.LinearAlgebra.ShiftedPolynomialKernelHeight
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Symbolic.LocalRank

set_option Elab.async false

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
