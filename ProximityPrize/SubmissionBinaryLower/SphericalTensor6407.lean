import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SphericalTensor

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I U : Type*} [Fintype I] [Fintype U]

abbrev Tensor (I : Type*) (n : ℕ) := (Fin n→I)→ℝ

def tensorDot {n : ℕ} (p q : Tensor I n) : ℝ :=
  ∑ j, p j*q j

noncomputable def pure (n : ℕ) (x : I→ℝ) : Tensor I n :=
  fun j => ∏ a, x (j a)

noncomputable def delta (a b : I) : ℝ := if a=b then 1 else 0

noncomputable def insertPair {n : ℕ} (q : Tensor I n) : Tensor I (n+2) :=
  fun j => delta (j 0) (j (Fin.succ 0)) * q (j ∘ Fin.succ ∘ Fin.succ)

noncomputable def trace {n : ℕ} (p : Tensor I (n+2)) : Tensor I n :=
  fun j => ∑ i, p (Fin.cons i (Fin.cons i j))

theorem sum_tuple_succ {n : ℕ} (f : Tensor I (n+1)) :
    (∑ j, f j)=∑ i,∑ j : Fin n→I, f (Fin.cons i j) := by
  calc
    _ = ∑ z : I×(Fin n→I),f (Fin.cons z.1 z.2) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => I)).symm _ _
        (by intro j; simp [←Fin.consEquiv_apply])
    _ = _ := Fintype.sum_prod_type _

theorem dot_pair {n : ℕ} (p : Tensor I (n+2)) (q : Tensor I n) :
    tensorDot p (insertPair q)=tensorDot (trace p) q := by
  unfold tensorDot
  rw [sum_tuple_succ]
  simp_rw [sum_tuple_succ]
  simp only [insertPair,Fin.cons_zero,Fin.cons_succ,Function.comp_apply,delta,mul_ite,one_mul,zero_mul,mul_zero]
  have collapse (i : I) (j : Fin n→I) :
      (∑ l : I, if i=l then p (Fin.cons i (Fin.cons l j))*q j else 0)=
        p (Fin.cons i (Fin.cons i j))*q j := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ ne
      simp [Ne.symm ne]
    · simp
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
    simp only [collapse]
  rw [Finset.sum_comm]
  have tail (i l : I) (j : Fin n→I) : Fin.cons i (Fin.cons l j) ∘ Fin.succ ∘ Fin.succ=j := by
    funext k
    rfl
  simp [tail,trace,Finset.sum_mul]

theorem pure_dot (n : ℕ) (x y : I→ℝ) :
    tensorDot (pure n x) (pure n y)=(∑ i,x i*y i)^n := by
  induction n with
  | zero => simp [tensorDot,pure]
  | succ n ih =>
    have eq (i : I) (j : Fin n→I) :
        pure (n+1) x (Fin.cons i j)*pure (n+1) y (Fin.cons i j)=
           (x i*y i)*(pure n x j*pure n y j) := by
      simp only [pure,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
      simp only [mul_assoc,mul_left_comm,mul_comm]
    unfold tensorDot at *
    rw [sum_tuple_succ]
    simp_rw [eq,←Finset.mul_sum,ih,←Finset.sum_mul,pow_succ']
    
theorem gram_nonnegative {n : ℕ} (u : U→Tensor I n) :
    0≤∑ x,∑ y,tensorDot (u x) (u y) := by
  have id : (∑ x,∑ y,tensorDot (u x) (u y))=
      ∑ j : Fin n→I, (∑ x,u x j)^2 := by
    unfold tensorDot
    calc
      _ = ∑ x : U,∑ j : Fin n→I,∑ y : U,u x j*u y j := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = ∑ j : Fin n→I,∑ x : U,∑ y : U,u x j*u y j := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_two,Finset.sum_mul]
        simp only [Finset.mul_sum]
  rw [id]
  exact Finset.sum_nonneg (fun j _ => sq_nonneg _)

end ProximityPrize.SubmissionBinaryLower.B6407SphericalTensor
