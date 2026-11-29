import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableRowsA
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open B6407IntFarkas B6407Table4Common
open scoped Classical

private def sparseEval (x : ℕ → ℚ) (es : List (ℕ × ℤ)) : ℚ :=
  (es.map fun e => (e.2 : ℚ) * x e.1).sum

private def flatten : Form → List (ℕ × ℤ)
  | .zero => []
  | .node c l r => (0,c) :: (flatten l).map (fun (j,a) => (2*j+1,a)) ++
    (flatten r).map (fun (j,a) => (2*j+2,a))

private theorem sparseEval_flatten (x : ℕ → ℚ) (f : Form) : sparseEval x (flatten f) = f.eval x := by
  induction f generalizing x with
  | zero => rfl
  | node c l r il ir =>
    simp only [flatten, sparseEval, List.map_cons, List.map_append, List.map_map, List.sum_cons,
      List.sum_append, Form.eval]
    rw [← il, ← ir]
    unfold sparseEval
    simp only [Function.comp_def]

private def scaleEntries (k : ℤ) (es : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  (es.map fun (a,b) => (a,k*b)).filter fun e => e.2 ≠ 0

private theorem sparseEval_scale (x : ℕ → ℚ) (k : ℤ) (es : List (ℕ × ℤ)) :
    sparseEval x (scaleEntries k es) = k * sparseEval x es := by
  induction es with
  | nil => simp [sparseEval, scaleEntries]
  | cons hd tl ih =>
    rcases hd with ⟨i,c⟩
    simp only [scaleEntries, List.map_cons, List.filter_cons] at *
    split
    · simp only [sparseEval, List.map_cons, List.sum_cons] at *
      rw [ih]
      push_cast
      ring
    · have zero : k * c = 0 := by
        by_contra nz
        exact ‹¬decide (k * c ≠ 0) = true› (decide_eq_true nz)
      simp only [sparseEval, List.map_cons, List.sum_cons] at *
      rw [ih, mul_add, ← mul_assoc, ← Int.cast_mul, zero]
      simp

private def liftTerms {n : ℕ} (slot : Fin n → ℕ) (r : SparseRow) : List (ℕ × ℤ) :=
  (0,-(BASE_DEN * r.rhsNum)) :: (r.entries.filterMap fun (i,c) =>
    if hi : i < n then some (slot ⟨i,hi⟩, r.rhsDen*c) else none)

private theorem sparseEval_lift {n : ℕ} (slot : Fin n → ℕ) (r : SparseRow)
    (y : Fin n → ℚ) (x : ℕ → ℚ) (hx0 : x 0 = 1) (hxy : ∀ i, x (slot i) = y i) :
    sparseEval x (liftTerms slot r) = (r.rhsDen : ℚ) * evalRow y r - (BASE_DEN : ℚ) * r.rhsNum := by
  have tail (es : List (ℕ × ℤ)) :
      sparseEval x (es.filterMap fun (i,c) =>
        if hi : i < n then some (slot ⟨i,hi⟩, r.rhsDen*c) else none) =
      (r.rhsDen : ℚ) * evalRow y ⟨es, 0, 1⟩ := by
    induction es with
    | nil => simp [sparseEval, evalRow]
    | cons hd tl ih =>
      rcases hd with ⟨i,c⟩
      by_cases hi : i < n
      · simp only [List.filterMap_cons, hi, dite_true, List.map_cons, List.sum_cons, evalRow]
        change (((r.rhsDen * c : ℤ) : ℚ) * x (slot ⟨i,hi⟩) + sparseEval x _) = _
        rw [hxy, ih]
        simp only [evalRow]
        push_cast
        ring
      · simpa [hi, evalRow] using ih
  unfold liftTerms
  change ((-(BASE_DEN * r.rhsNum) : ℤ) : ℚ) * x 0 + sparseEval x _ = _
  rw [hx0, tail]
  simp only [evalRow]
  push_cast
  ring

def checkLift {n : ℕ} (slot : Fin n → ℕ) (r : SparseRow) (source : Row) (s t : ℤ) : Bool :=
  match source.relation with
  | .le => decide (0 < s ∧ 0 < t ∧ 0 < r.rhsDen) &&
    (scaleEntries s (flatten source.form)).isPerm (scaleEntries t (liftTerms slot r))
  | _ => false

theorem checkLift_sound {n : ℕ} (slot : Fin n → ℕ) (r : SparseRow) (source : Row) (s t : ℤ)
    (h : checkLift slot r source s t = true) (y : Fin n → ℚ) (x : ℕ → ℚ)
    (hx0 : x 0 = 1) (hxy : ∀ i, x (slot i) = y i) (sat : RowSatLe y r) : source.Holds x := by
  rcases source with ⟨f,mode⟩
  cases mode <;> simp only [checkLift, Bool.false_eq_true] at h
  next =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at h
    obtain ⟨⟨ps,pt,pd⟩,perm⟩ := h
    have ev : sparseEval x (scaleEntries s (flatten f)) =
        sparseEval x (scaleEntries t (liftTerms slot r)) := by
      unfold sparseEval
      exact (perm.map (fun e : ℕ × ℤ => (e.2 : ℚ) * x e.1)).sum_eq
    rw [sparseEval_scale, sparseEval_scale, sparseEval_flatten, sparseEval_lift _ _ _ _ hx0 hxy] at ev
    have p : (0 : ℚ) < (r.rhsDen : ℚ) := by exact_mod_cast pd
    have qs : (0 : ℚ) < (s : ℚ) := by exact_mod_cast ps
    have qt : (0 : ℚ) ≤ (t : ℚ) := by exact_mod_cast pt.le
    have sat' := (le_div_iff₀ p).mp sat
    have sat'' : (r.rhsDen : ℚ) * evalRow y r - (BASE_DEN : ℚ) * r.rhsNum ≤ 0 := by
      linarith only [sat']
    have h := mul_nonpos_of_nonneg_of_nonpos qt sat''
    rw [← ev] at h
    exact nonpos_of_mul_nonpos_right h qs

noncomputable def overlay {n : ℕ} (slot : Fin n → ℕ) (y : Fin n → ℚ) (other : ℕ → ℚ) : ℕ → ℚ :=
  fun j => if j = 0 then 1 else if h : ∃ i, slot i = j then y (Classical.choose h) else other j

theorem overlay_zero {n : ℕ} (slot : Fin n → ℕ) (y : Fin n → ℚ) (other : ℕ → ℚ) :
    overlay slot y other 0 = 1 := by simp [overlay]

theorem overlay_slot {n : ℕ} (slot : Fin n → ℕ) (distinct : Function.Injective slot)
    (notZero : ∀ i, slot i ≠ 0) (y : Fin n → ℚ) (other : ℕ → ℚ) (i : Fin n) :
    overlay slot y other (slot i) = y i := by
  unfold overlay
  rw [if_neg (notZero i)]
  have h : ∃ j, slot j = slot i := ⟨i,rfl⟩
  rw [dif_pos h, distinct (Classical.choose_spec h)]

def nonnegRow {n : ℕ} (i : Fin n) : SparseRow :=
  ⟨[(i.val,-1)],0,1⟩

theorem nonnegRow_sat {n : ℕ} (y : Fin n → ℚ) (i : Fin n) (hn : 0 ≤ y i) :
    RowSatLe y (nonnegRow i) := by
  simp only [RowSatLe, evalRow, nonnegRow, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, dite_eq_left i.isLt]
  push_cast
  simpa using hn


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
