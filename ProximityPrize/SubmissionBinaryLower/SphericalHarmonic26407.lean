import ProximityPrize.SubmissionBinaryLower.SphericalTensor6407
import Mathlib.GroupTheory.Perm.Sign
set_option Elab.async false

-- merged module SphericalProjection6407
section Merged_SphericalProjection6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SphericalTensor

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type*} [Fintype I]

def permute {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Tensor I n) : Tensor I n :=
  fun j => p (j ∘ π)

def Symmetric {n : ℕ} (p : Tensor I n) : Prop := ∀ π,permute π p=p

theorem symmetric_of_swap {n : ℕ} (p : Tensor I n)
    (h : ∀ i j,permute (Equiv.swap i j) p=p) : Symmetric p := by
  intro π
  induction π using Equiv.Perm.swap_induction_on with
  | one => rfl
  | swap_mul π i j ne stable =>
    have e : permute (Equiv.swap i j * π) p=permute (Equiv.swap i j) (permute π p) := rfl
    rw [e,stable,h]

theorem pure_symm (n : ℕ) (x : I→ℝ) : Symmetric (pure n x) := by
  intro π
  funext j
  exact Fintype.prod_equiv π (fun i => x ((j ∘ π) i)) (fun i => x (j i)) (fun _ => rfl)

theorem tensorDot_comm {n : ℕ} (p q : Tensor I n) : tensorDot p q=tensorDot q p := by
  unfold tensorDot
  simp only [mul_comm]

@[simp] theorem dot_add {n : ℕ} (p q r : Tensor I n) :
    tensorDot p (q+r)=tensorDot p q+tensorDot p r := by
  simp [tensorDot,mul_add,Finset.sum_add_distrib]

@[simp] theorem dot_sub {n : ℕ} (p q r : Tensor I n) :
    tensorDot p (q-r)=tensorDot p q-tensorDot p r := by
  simp [tensorDot,mul_sub,Finset.sum_sub_distrib]

@[simp] theorem dot_smul {n : ℕ} (p q : Tensor I n) (a : ℝ) :
    tensorDot p (a • q)=a*tensorDot p q := by
  simp [tensorDot,Finset.mul_sum,mul_left_comm]

theorem dot_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (p q : Tensor I n) :
    tensorDot p (permute π q)=tensorDot (permute π.symm p) q := by
  unfold tensorDot
  exact Fintype.sum_equiv (π.symm.arrowCongr (Equiv.refl I)) _ _ (by
    intro j
    have e : ((π.symm.arrowCongr (Equiv.refl I)) j)=j ∘ π := rfl
    have e' : (j ∘ π) ∘ π.symm=j := by
      funext k
      simp
    simp [permute,e,e'])

theorem dot_perm_symm {n : ℕ} (p q : Tensor I n) (sym : Symmetric p)
    (π : Equiv.Perm (Fin n)) : tensorDot p (permute π q)=tensorDot p q := by
  rw [dot_perm,sym]

theorem trace_pure {n : ℕ} (x : I→ℝ) (one : ∑ i,x i*x i=1) :
    trace (pure (n+2) x)=pure n x := by
  funext j
  simp only [trace,pure,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  simp_rw [←mul_assoc,←Finset.sum_mul,one,one_mul]

theorem dot_perp {n : ℕ} {p : Tensor I (n+2)} (sym : Symmetric p)
    (zero : trace p=0) (π : Equiv.Perm (Fin (n+2))) (q : Tensor I n) :
    tensorDot p (permute π (insertPair q))=0 := by
  rw [dot_perm_symm _ _ sym,dot_pair,zero]
  simp [tensorDot]

theorem dot_pure_pair {n : ℕ} (x : I→ℝ) (one : ∑ i,x i*x i=1)
    (π : Equiv.Perm (Fin (n+2))) (q : Tensor I n) :
    tensorDot (pure (n+2) x) (permute π (insertPair q))=tensorDot (pure n x) q := by
  rw [dot_perm_symm _ _ (pure_symm _ _),dot_pair,trace_pure x one]

theorem trace_add {n : ℕ} (p q : Tensor I (n+2)) : trace (p+q)=trace p+trace q := by
  funext j
  simp [trace,Finset.sum_add_distrib]

theorem trace_sub {n : ℕ} (p q : Tensor I (n+2)) : trace (p-q)=trace p-trace q := by
  funext j
  simp [trace,Finset.sum_sub_distrib]

theorem trace_smul {n : ℕ} (a : ℝ) (p : Tensor I (n+2)) : trace (a • p)=a • trace p := by
  funext j
  simp [trace,Finset.mul_sum]

theorem delta_comm (i j : I) : delta i j=delta j i := by simp [delta,eq_comm]
@[simp] theorem delta_diag (i : I) : delta i i=1 := by simp [delta]

theorem sum_delta_mul (i : I) (f : I→ℝ) :
    (∑ j,delta j i*f j)=f i := by
  simp [delta,ite_mul,eq_comm]

theorem sum_delta_delta (i j : I) :
    (∑ k,delta k i*delta k j)=delta i j := sum_delta_mul i (fun k => delta k j)

end ProximityPrize.SubmissionBinaryLower.B6407SphericalTensor

end Merged_SphericalProjection6407

-- merged module SphericalHarmonic26407
section Merged_SphericalHarmonic26407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SphericalTensor

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {I : Type*} [Fintype I]

private noncomputable def corr2_1 (x : I→ℝ) : Tensor I 2 :=
  permute (Equiv.refl _) (insertPair (pure 0 x))

private theorem corr2_1_eval (x : I→ℝ) (j : Fin 2→I) :
    corr2_1 x j =
    delta (j 0) (j 1) := by
  simp only [corr2_1,Pi.add_apply,permute,insertPair,pure,Fin.prod_univ_succ,
    Fin.prod_univ_zero,Function.comp_apply]
  simp only [mul_assoc,mul_one]
  rfl

private theorem corr2_1_trace (x : I→ℝ) (one : ∑ a,x a*x a=1)
    (j : Fin 0→I) : trace (corr2_1 x) j =
      ((Fintype.card I:ℝ)+0) * pure 0 x j := by
  unfold trace
  simp_rw [corr2_1_eval]
  change (∑ a : I, (delta a a)) = _
  have e0 : (∑ a : I, delta a a)=((Fintype.card I:ℝ))*(1) := by
    calc
      _ = ∑ a : I, ((1:ℝ))*(1) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, (1:ℝ))=(Fintype.card I:ℝ) from by simp]
  have fprod : pure 0 x j=1 := by
    simp only [pure,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    try rfl
  simp only [Finset.sum_add_distrib, e0, fprod]
  try ring

noncomputable def H2 (x : I→ℝ) : Tensor I 2 :=
  pure 2 x - ((1/((Fintype.card I:ℝ))) : ℝ) • corr2_1 x

private theorem H2_symm (x : I→ℝ) : Symmetric (H2 x) := by
  apply symmetric_of_swap
  intro a b
  funext j
  have e10 : delta (j 1) (j 0)=delta (j 0) (j 1) := delta_comm _ _
  fin_cases a <;> fin_cases b
  all_goals
    simp only [H2, permute, pure, Fin.prod_univ_succ, Fin.prod_univ_zero, Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, corr2_1_eval]
    norm_num [Equiv.swap_apply_def]
    <;> simp only [e10]
    <;> ring

private theorem H2_trace (x : I→ℝ) (one : ∑ a,x a*x a=1) : trace (H2 x)=0 := by
  funext j
  simp only [H2,trace_add,trace_sub,trace_smul,trace_pure x one,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,corr2_1_trace x one]
  have pos : (0:ℝ)<Fintype.card I := by
    by_contra! h
    have c : Fintype.card I=0 := by exact_mod_cast (le_antisymm h (Nat.cast_nonneg _))
    letI : IsEmpty I := Fintype.card_eq_zero_iff.mp c
    simp at one
  field_simp
  <;> ring

theorem kernel2 (x y : I→ℝ) (ux : ∑ a,x a*x a=1) (uy : ∑ a,y a*y a=1) :
    tensorDot (H2 x) (H2 y)=(∑ a, x a*y a)^2 - 1/((Fintype.card I:ℝ))*(∑ a, x a*y a)^0 := by
  have sym := H2_symm x
  have tf := H2_trace x ux
  have e : tensorDot (H2 x) (H2 y)=tensorDot (H2 x) (pure 2 y) := by
    conv_lhs => rhs; unfold H2
    simp [dot_perp sym tf,corr2_1]
  rw [e,tensorDot_comm]
  unfold H2 corr2_1
  simp only [dot_add,dot_sub,dot_smul,dot_pure_pair y uy,pure_dot]
  rw [show (∑ a,y a*x a)=(∑ a,x a*y a) by simp only [mul_comm]]
  try ring

end ProximityPrize.SubmissionBinaryLower.B6407SphericalTensor

end Merged_SphericalHarmonic26407
