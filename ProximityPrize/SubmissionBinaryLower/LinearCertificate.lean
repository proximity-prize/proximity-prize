import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
set_option Elab.async false

/-! Soundness of finite rational LP certificates used by the 6402 price cover.
All profile coordinates are nonnegative. Original equalities are supplied as
two inequalities, so every stored multiplier is nonnegative. -/

namespace ProximityPrize.SubmissionBinaryLower.B6402LinearCertificate
open scoped BigOperators
set_option autoImplicit false

structure Row where
  entries : List (ℕ × ℚ)
  bound : ℚ
  deriving Inhabited,Repr

def coeff (r : Row) (i : ℕ) : ℚ :=
  (r.entries.map fun p => if p.1=i then p.2 else 0).sum

def dot {n : ℕ} (f x : Fin n → ℚ) : ℚ := ∑ j, f j*x j

def lhs {n : ℕ} (r : Row) (x : Fin n → ℚ) : ℚ := dot (fun j => coeff r j.val) x

abbrev Weights := List (ℕ × ℚ)

def dualCoeff (src : Array Row) (ws : Weights) (j : ℕ) : ℚ :=
  (ws.map fun w => w.2 * coeff (src[w.1]?.getD ⟨[],0⟩) j).sum

def rhs (src : Array Row) (ws : Weights) : ℚ :=
  (ws.map fun w => w.2 * (src[w.1]?.getD ⟨[],0⟩).bound).sum

def certifies (n : ℕ) (src : Array Row) (ws : Weights) (target : Row) (strict : Bool) : Bool :=
  ws.all (fun w => decide (0≤ w.2)) &&
  decide (∀ j : Fin n, coeff target j.val ≤ dualCoeff src ws j.val) &&
  (if strict then decide (rhs src ws < target.bound) else decide (rhs src ws ≤ target.bound))

def fmRowsOf (src : Array Row) (ws : Weights) : List (ℚ × Row) :=
  ws.map fun w => (w.2, src[w.1]?.getD ⟨[],0⟩)

def fmCoeffF (r : Row) (j : ℕ) : ℚ :=
  r.entries.foldl (fun a p => if p.1 = j then a + p.2 else a) 0

def fmDualCoeffF (rs : List (ℚ × Row)) (j : ℕ) : ℚ :=
  rs.foldl (fun a p => if fmCoeffF p.2 j = 0 then a else a + p.1 * fmCoeffF p.2 j) 0

def fmRhsF (rs : List (ℚ × Row)) : ℚ :=
  rs.foldl (fun a p => a + p.1 * p.2.bound) 0

def fmCertifiesF (n : ℕ) (src : Array Row) (ws : Weights) (target : Row) (strict : Bool) : Bool :=
  ws.all (fun w => decide (0≤ w.2)) &&
  decide (∀ j : Fin n, fmCoeffF target j.val ≤ fmDualCoeffF (fmRowsOf src ws) j.val) &&
  (if strict then decide (fmRhsF (fmRowsOf src ws) < target.bound)
    else decide (fmRhsF (fmRowsOf src ws) ≤ target.bound))

theorem fm_foldl_add {α : Type*} (f : α → ℚ) (l : List α) (a : ℚ) :
    l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

theorem fm_coeff_eq (r : Row) (j : ℕ) : coeff r j = fmCoeffF r j := by
  unfold coeff fmCoeffF
  have := fm_foldl_add (fun p : ℕ × ℚ => if p.1 = j then p.2 else 0) r.entries 0
  rw [zero_add] at this
  rw [← this]
  congr 1; funext a p; split_ifs <;> simp

theorem fm_skip (l : List (ℚ × Row)) (j : ℕ) (a : ℚ) :
    l.foldl (fun a p => if fmCoeffF p.2 j = 0 then a else a + p.1 * fmCoeffF p.2 j) a =
    l.foldl (fun a p => a + p.1 * fmCoeffF p.2 j) a := by
  induction l generalizing a with
  | nil => rfl
  | cons x t ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    by_cases h : fmCoeffF x.2 j = 0
    · simp [h]
    · simp [h]

theorem fm_dual_eq (src : Array Row) (ws : Weights) (j : ℕ) :
    dualCoeff src ws j = fmDualCoeffF (fmRowsOf src ws) j := by
  unfold dualCoeff fmDualCoeffF
  rw [fm_skip]
  unfold fmRowsOf
  have := fm_foldl_add (fun p : ℚ × Row => p.1 * fmCoeffF p.2 j) (ws.map fun w => (w.2, src[w.1]?.getD ⟨[],0⟩)) 0
  rw [zero_add] at this
  rw [this, List.map_map]
  simp only [Function.comp_def, fm_coeff_eq]

theorem fm_rhs_eq (src : Array Row) (ws : Weights) : rhs src ws = fmRhsF (fmRowsOf src ws) := by
  unfold rhs fmRhsF fmRowsOf
  have := fm_foldl_add (fun p : ℚ × Row => p.1 * p.2.bound) (ws.map fun w => (w.2, src[w.1]?.getD ⟨[],0⟩)) 0
  rw [zero_add] at this
  rw [this, List.map_map]
  rfl

theorem fm_certifies_eq (n : ℕ) (src : Array Row) (ws : Weights) (target : Row) (strict : Bool) :
    certifies n src ws target strict = fmCertifiesF n src ws target strict := by
  unfold certifies fmCertifiesF
  have h1 : (∀ j : Fin n, coeff target j.val ≤ dualCoeff src ws j.val) ↔
      (∀ j : Fin n, fmCoeffF target j.val ≤ fmDualCoeffF (fmRowsOf src ws) j.val) := by
    simp only [fm_coeff_eq, fm_dual_eq]
  rw [decide_eq_decide.mpr h1, fm_rhs_eq]

private theorem accumulated_bound {n : ℕ} (src : Array Row) (ws : Weights) (x : Fin n → ℚ)
    (hn : ∀ w∈ws, 0≤ w.2)
    (input : ∀ r∈src.toList, lhs r x ≤ r.bound) :
    dot (fun j => dualCoeff src ws j.val) x ≤ rhs src ws := by
  induction ws with
  | nil => simp [dot,dualCoeff,rhs]
  | cons w rest ih =>
    have tail := ih (fun v hv => hn v (List.mem_cons_of_mem _ hv))
    have hrow : lhs (src[w.1]?.getD ⟨[],0⟩) x ≤ (src[w.1]?.getD ⟨[],0⟩).bound := by
      by_cases hi : w.1< src.size
      · simpa [hi] using input src[w.1] (by simp)
      · simp [Array.getElem?_eq_none (by omega : src.size≤ w.1),lhs,dot,coeff]
    have onestep := mul_le_mul_of_nonneg_left hrow (hn w List.mem_cons_self)
    simp only [dualCoeff,rhs,List.map_cons,List.sum_cons] at *
    change (∑ j, (w.2 * coeff (src[w.1]?.getD ⟨[],0⟩) j.val + _) * x j) ≤ _
    simp only [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
    exact add_le_add onestep tail

theorem sound {n : ℕ} (src : Array Row) (ws : Weights) (target : Row) (strict : Bool)
    (checked : certifies n src ws target strict = true) (x : Fin n → ℚ)
    (xnonneg : ∀ j, 0≤ x j) (input : ∀ r∈src.toList, lhs r x ≤ r.bound) :
    if strict then lhs target x < target.bound else lhs target x ≤ target.bound := by
  unfold certifies at checked
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨hn,hc⟩,hb⟩ := checked
  have h1 : lhs target x ≤ dot (fun j => dualCoeff src ws j.val) x :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hc j) (xnonneg j))
  have h2 := accumulated_bound src ws x hn input
  cases strict <;> simp_all <;> linarith only [h1,h2,hb]

end ProximityPrize.SubmissionBinaryLower.B6402LinearCertificate
