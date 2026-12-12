import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.List.Basic
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410

/-- Column zero denotes the affine constant. Repeated columns are allowed. -/
abbrev LinearForm := List (ℕ × ℤ)

def eval (x : ℕ → ℚ) (f : LinearForm) : ℚ :=
  (f.map fun (i, c) => (c : ℚ) * x i).sum

structure Row where
  form : LinearForm
  equality : Bool
  deriving Inhabited

def Row.Holds (r : Row) (x : ℕ → ℚ) : Prop :=
  if r.equality then eval x r.form = 0 else eval x r.form ≤ 0

def Satisfies (rows : Array Row) (x : ℕ → ℚ) : Prop :=
  ∀ i (hi : i < rows.size), rows[i].Holds x

theorem Satisfies.append {left right : Array Row} {x : ℕ → ℚ}
    (hl : Satisfies left x) (hr : Satisfies right x) :
    Satisfies (left ++ right) x := by
  intro i hi
  by_cases h : i < left.size
  · rw [Array.getElem_append_left h]
    exact hl i h
  · rw [Array.getElem_append_right (Nat.le_of_not_gt h)]
    exact hr (i - left.size) (by simp at hi; omega)

theorem Satisfies.singleton {r : Row} {x : ℕ → ℚ} (h : r.Holds x) :
    Satisfies #[r] x := by
  intro i hi
  have : i = 0 := by simp at hi; omega
  subst i
  exact h

abbrev Dual := List (ℕ × ℤ)

private def rowAt (rows : Array Row) (i : ℕ) : Row :=
  rows[i]?.getD default

def valid (rows : Array Row) (dual : Dual) : Bool :=
  dual.all fun (i, w) => decide (i < rows.size) &&
    ((rowAt rows i).equality || decide (0 ≤ w))

private def scale (w : ℤ) (f : LinearForm) : LinearForm :=
  f.map fun (i, c) => (i, w * c)

private def terms (rows : Array Row) : Dual → LinearForm
  | [] => []
  | (i, w) :: rest => scale w (rowAt rows i).form ++ terms rows rest

private def addColumn (i : ℕ) (c : ℤ) : LinearForm → LinearForm
  | [] => [(i, c)]
  | (j, d) :: rest =>
    if i = j then
      if c + d = 0 then rest else (i, c + d) :: rest
    else if i < j then (i, c) :: (j, d) :: rest
    else (j, d) :: addColumn i c rest

/-- Accumulate the sparse entries by column, deleting zero coefficients. -/
def normalize : LinearForm → LinearForm
  | [] => []
  | (i, c) :: rest => if c = 0 then normalize rest else addColumn i c (normalize rest)

private theorem eval_cons (x : ℕ → ℚ) (i : ℕ) (c : ℤ) (f : LinearForm) :
    eval x ((i, c) :: f) = (c : ℚ) * x i + eval x f := rfl

theorem eval_append (x : ℕ → ℚ) (f g : LinearForm) :
    eval x (f ++ g) = eval x f + eval x g := by
  simp [eval]

private theorem eval_scale (x : ℕ → ℚ) (w : ℤ) (f : LinearForm) :
    eval x (scale w f) = (w : ℚ) * eval x f := by
  induction f with
  | nil => simp [scale, eval]
  | cons a f ih =>
    rcases a with ⟨i, c⟩
    change eval x ((i, w * c) :: scale w f) = _
    simp only [eval_cons, ih, Int.cast_mul, mul_add, mul_assoc]

theorem eval_nonpos_of_scaled (x : ℕ → ℚ) (w : ℤ) (f out : LinearForm) (hw : 0 < w)
    (checked : scale w f = out) (h : eval x out ≤ 0) : eval x f ≤ 0 := by
  rw [← checked, eval_scale] at h
  exact nonpos_of_mul_nonpos_right h (Int.cast_pos.mpr hw)

private theorem eval_addColumn (x : ℕ → ℚ) (i : ℕ) (c : ℤ) (f : LinearForm) :
    eval x (addColumn i c f) = (c : ℚ) * x i + eval x f := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    rcases a with ⟨j, d⟩
    simp only [addColumn, eval_cons]
    split
    · next hij =>
        subst j
        split
        · next h =>
            rw [← add_assoc, ← add_mul, ← Int.cast_add, h]
            simp
        · rw [eval_cons, Int.cast_add, add_mul, add_assoc]
    · split
      · rw [eval_cons, eval_cons]
      · rw [eval_cons, ih]
        ac_rfl

theorem eval_normalize (x : ℕ → ℚ) (f : LinearForm) :
    eval x (normalize f) = eval x f := by
  induction f with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨i, c⟩
    rw [normalize, eval_cons]
    split
    · next h => simp [h, ih]
    · rw [eval_addColumn, ih]

private def mergeCons (i : ℕ) (c : ℤ) (f' : LinearForm) (cont : LinearForm → LinearForm) :
    LinearForm → LinearForm
  | [] => (i, c) :: f'
  | (j, d) :: g' =>
    if i == j then
      let s := c + d
      if s == 0 then cont g' else (i, s) :: cont g'
    else if i < j then
      (i, c) :: cont ((j, d) :: g')
    else
      (j, d) :: mergeCons i c f' cont g'

/-- O(L) structural merge of two sorted sparse linear forms, cancelling zero sums. -/
def mergeAdd : LinearForm → LinearForm → LinearForm
  | [], g => g
  | (i, c) :: f', g => mergeCons i c f' (mergeAdd f') g

private theorem eval_mergeCons (x : ℕ → ℚ) (i : ℕ) (c : ℤ) (f' : LinearForm)
    (cont : LinearForm → LinearForm)
    (hcont : ∀ g, eval x (cont g) = eval x f' + eval x g) (g : LinearForm) :
    eval x (mergeCons i c f' cont g) = (c : ℚ) * x i + eval x f' + eval x g := by
  induction g with
  | nil => simp [mergeCons, eval]
  | cons a g' ih =>
    rcases a with ⟨j, d⟩
    simp only [mergeCons]
    split
    · next hij =>
        have heq : i = j := eq_of_beq hij
        subst heq
        split
        · next hs =>
            have hs0 : c + d = 0 := eq_of_beq hs
            rw [hcont g', eval_cons]
            have hcd : (c : ℚ) + (d : ℚ) = 0 := by exact_mod_cast hs0
            have hmul : ((c : ℚ) + (d : ℚ)) * x i = 0 := by rw [hcd, zero_mul]
            rw [add_mul] at hmul
            rw [← add_assoc, add_right_comm ((c : ℚ) * x i) (eval x f') ((d : ℚ) * x i),
              add_assoc ((c : ℚ) * x i) ((d : ℚ) * x i), ← add_assoc ((c : ℚ) * x i), hmul, zero_add]
        · rw [eval_cons, hcont g', eval_cons, Int.cast_add, add_mul]
          ac_rfl
    · split
      · rw [eval_cons, hcont ((j, d) :: g')]
        ac_rfl
      · rw [eval_cons, ih, eval_cons]
        ac_rfl

theorem eval_mergeAdd (x : ℕ → ℚ) (f g : LinearForm) :
    eval x (mergeAdd f g) = eval x f + eval x g := by
  induction f generalizing g with
  | nil => simp [mergeAdd, eval]
  | cons a f' ih =>
    rcases a with ⟨i, c⟩
    rw [mergeAdd, eval_mergeCons x i c f' (mergeAdd f') ih g, eval_cons]

def combine (rows : Array Row) : Dual → LinearForm
  | [] => []
  | (i, w) :: rest =>
    if w == 0 then combine rows rest
    else mergeAdd (scale w (rowAt rows i).form) (combine rows rest)

private theorem combine_nonpos (x : ℕ → ℚ) (rows : Array Row) (dual : Dual)
    (h : ∀ i, i < rows.size → (rowAt rows i).Holds x)
    (checked : valid rows dual = true) :
    eval x (combine rows dual) ≤ 0 := by
  induction dual with
  | nil => simp [combine, eval]
  | cons a dual ih =>
    rcases a with ⟨i, w⟩
    simp only [valid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at checked
    rw [combine]
    split
    · exact ih checked.2
    · rw [eval_mergeAdd, eval_scale]
      have hr := h i checked.1.1
      refine add_nonpos ?_ (ih checked.2)
      by_cases he : (rowAt rows i).equality = true
      · simp [Row.Holds, he] at hr
        simp [hr]
      · have hw : 0 ≤ w := by simpa [he] using checked.1.2
        simp [Row.Holds, he] at hr
        have hwQ : (0 : ℚ) ≤ (w : ℚ) := by
          simpa only [Int.cast_zero] using (Int.cast_le (R := ℚ)).2 hw
        exact mul_nonpos_of_nonneg_of_nonpos hwQ hr

theorem checked_nonpos (x : ℕ → ℚ) (rows : Array Row) (dual : Dual) (out : LinearForm)
    (h : Satisfies rows x)
    (checked : valid rows dual = true ∧ combine rows dual = out) : eval x out ≤ 0 := by
  rw [← checked.2]
  apply combine_nonpos x rows dual ?_ checked.1
  intro i hi
  simpa [rowAt, Array.getElem?_eq_getElem hi] using h i hi

theorem checked_add (x : ℕ → ℚ) (f g out : LinearForm)
    (hf : eval x f ≤ 0) (hg : eval x g ≤ 0)
    (checked : mergeAdd f g = out) : eval x out ≤ 0 := by
  rw [← checked, eval_mergeAdd]
  exact add_nonpos hf hg

theorem positive_constant (x : ℕ → ℚ) (one : x 0 = 1) (c : ℤ) (hc : 0 < c)
    (h : eval x [(0, c)] ≤ 0) : False := by
  have hc' : (0 : ℚ) < (c : ℚ) := Int.cast_pos.mpr hc
  exact hc'.not_ge (by simpa [eval, one] using h)

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410
