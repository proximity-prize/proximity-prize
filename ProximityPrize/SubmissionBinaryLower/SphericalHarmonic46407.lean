import ProximityPrize.SubmissionBinaryLower.SphericalHarmonic26407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SphericalTensor

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {I : Type*} [Fintype I]

private noncomputable def corr4_1 (x : I→ℝ) : Tensor I 4 :=
  permute (Equiv.refl _) (insertPair (pure 2 x)) +
  permute (Equiv.swap (1:Fin 4) 2) (insertPair (pure 2 x)) +
  permute (Equiv.swap (1:Fin 4) 3 * Equiv.swap (2:Fin 4) 3) (insertPair (pure 2 x)) +
  permute (Equiv.swap (0:Fin 4) 1 * Equiv.swap (1:Fin 4) 2) (insertPair (pure 2 x)) +
  permute (Equiv.swap (0:Fin 4) 1 * Equiv.swap (1:Fin 4) 3 * Equiv.swap (2:Fin 4) 3) (insertPair (pure 2 x)) +
  permute (Equiv.swap (0:Fin 4) 2 * Equiv.swap (1:Fin 4) 3) (insertPair (pure 2 x))

private theorem corr4_1_eval (x : I→ℝ) (j : Fin 4→I) :
    corr4_1 x j =
    delta (j 0) (j 1) * x (j 2) * x (j 3) +
    delta (j 0) (j 2) * x (j 1) * x (j 3) +
    delta (j 0) (j 3) * x (j 1) * x (j 2) +
    delta (j 1) (j 2) * x (j 0) * x (j 3) +
    delta (j 1) (j 3) * x (j 0) * x (j 2) +
    delta (j 2) (j 3) * x (j 0) * x (j 1) := by
  simp only [corr4_1,Pi.add_apply,permute,insertPair,pure,Fin.prod_univ_succ,
    Fin.prod_univ_zero,Function.comp_apply]
  simp only [mul_assoc,mul_one]
  rfl

private theorem corr4_1_trace (x : I→ℝ) (one : ∑ a,x a*x a=1)
    (j : Fin 2→I) : trace (corr4_1 x) j =
      ((Fintype.card I:ℝ)+4) * pure 2 x j + (delta (j 0) (j 1)) := by
  unfold trace
  simp_rw [corr4_1_eval]
  change (∑ a : I, (delta a a * x (j 0) * x (j 1) + delta a (j 0) * x a * x (j 1) + delta a (j 1) * x a * x (j 0) + delta a (j 0) * x a * x (j 1) + delta a (j 1) * x a * x (j 0) + delta (j 0) (j 1) * x a * x a)) = _
  have e0 : (∑ a : I, delta a a * x (j 0) * x (j 1))=((Fintype.card I:ℝ))*(x (j 0) * x (j 1)) := by
    calc
      _ = ∑ a : I, ((1:ℝ))*(x (j 0) * x (j 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, (1:ℝ))=(Fintype.card I:ℝ) from by simp]
  have e1 : (∑ a : I, delta a (j 0) * x a * x (j 1))=(x (j 0))*(x (j 1)) := by
    calc
      _ = ∑ a : I, (delta a (j 0)*x a)*(x (j 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 0)*x a)=x (j 0) from sum_delta_mul (j 0) x]
  have e2 : (∑ a : I, delta a (j 1) * x a * x (j 0))=(x (j 1))*(x (j 0)) := by
    calc
      _ = ∑ a : I, (delta a (j 1)*x a)*(x (j 0)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 1)*x a)=x (j 1) from sum_delta_mul (j 1) x]
  have e3 : (∑ a : I, delta a (j 0) * x a * x (j 1))=(x (j 0))*(x (j 1)) := by
    calc
      _ = ∑ a : I, (delta a (j 0)*x a)*(x (j 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 0)*x a)=x (j 0) from sum_delta_mul (j 0) x]
  have e4 : (∑ a : I, delta a (j 1) * x a * x (j 0))=(x (j 1))*(x (j 0)) := by
    calc
      _ = ∑ a : I, (delta a (j 1)*x a)*(x (j 0)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 1)*x a)=x (j 1) from sum_delta_mul (j 1) x]
  have e5 : (∑ a : I, delta (j 0) (j 1) * x a * x a)=(1)*(delta (j 0) (j 1)) := by
    calc
      _ = ∑ a : I, (x a*x a)*(delta (j 0) (j 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, x a*x a)=1 from one]
  have fprod : pure 2 x j=x (j 0) * x (j 1) := by
    simp only [pure,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    try rfl
  simp only [Finset.sum_add_distrib, e0, e1, e2, e3, e4, e5, fprod]
  try ring

private noncomputable def corr4_2 (x : I→ℝ) : Tensor I 4 :=
  permute (Equiv.refl _) (insertPair (insertPair (pure 0 x))) +
  permute (Equiv.swap (1:Fin 4) 2) (insertPair (insertPair (pure 0 x))) +
  permute (Equiv.swap (1:Fin 4) 3 * Equiv.swap (2:Fin 4) 3) (insertPair (insertPair (pure 0 x)))

private theorem corr4_2_eval (x : I→ℝ) (j : Fin 4→I) :
    corr4_2 x j =
    delta (j 0) (j 1) * delta (j 2) (j 3) +
    delta (j 0) (j 2) * delta (j 1) (j 3) +
    delta (j 0) (j 3) * delta (j 1) (j 2) := by
  simp only [corr4_2,Pi.add_apply,permute,insertPair,pure,Fin.prod_univ_succ,
    Fin.prod_univ_zero,Function.comp_apply]
  simp only [mul_assoc,mul_one]
  rfl

private theorem corr4_2_trace (x : I→ℝ) (one : ∑ a,x a*x a=1)
    (j : Fin 2→I) : trace (corr4_2 x) j =
      ((Fintype.card I:ℝ)+2) * (delta (j 0) (j 1)) := by
  unfold trace
  simp_rw [corr4_2_eval]
  change (∑ a : I, (delta a a * delta (j 0) (j 1) + delta a (j 0) * delta a (j 1) + delta a (j 1) * delta a (j 0))) = _
  have e0 : (∑ a : I, delta a a * delta (j 0) (j 1))=((Fintype.card I:ℝ))*(delta (j 0) (j 1)) := by
    calc
      _ = ∑ a : I, ((1:ℝ))*(delta (j 0) (j 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, (1:ℝ))=(Fintype.card I:ℝ) from by simp]
  have e1 : (∑ a : I, delta a (j 0) * delta a (j 1))=(delta (j 0) (j 1))*(1) := by
    calc
      _ = ∑ a : I, (delta a (j 0)*delta a (j 1))*(1) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 0)*delta a (j 1))=delta (j 0) (j 1) from sum_delta_delta (j 0) (j 1)]
  have e2 : (∑ a : I, delta a (j 1) * delta a (j 0))=(delta (j 1) (j 0))*(1) := by
    calc
      _ = ∑ a : I, (delta a (j 1)*delta a (j 0))*(1) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 1)*delta a (j 0))=delta (j 1) (j 0) from sum_delta_delta (j 1) (j 0)]
  simp only [Finset.sum_add_distrib, e0, e1, e2, delta_comm (j 1) (j 0)]
  try ring

noncomputable def H4 (x : I→ℝ) : Tensor I 4 :=
  pure 4 x - ((1/((Fintype.card I:ℝ)+4)) : ℝ) • corr4_1 x + ((1/(((Fintype.card I:ℝ)+4)*((Fintype.card I:ℝ)+2))) : ℝ) • corr4_2 x

private theorem H4_symm (x : I→ℝ) : Symmetric (H4 x) := by
  apply symmetric_of_swap
  intro a b
  funext j
  have e10 : delta (j 1) (j 0)=delta (j 0) (j 1) := delta_comm _ _
  have e20 : delta (j 2) (j 0)=delta (j 0) (j 2) := delta_comm _ _
  have e30 : delta (j 3) (j 0)=delta (j 0) (j 3) := delta_comm _ _
  have e21 : delta (j 2) (j 1)=delta (j 1) (j 2) := delta_comm _ _
  have e31 : delta (j 3) (j 1)=delta (j 1) (j 3) := delta_comm _ _
  have e32 : delta (j 3) (j 2)=delta (j 2) (j 3) := delta_comm _ _
  fin_cases a <;> fin_cases b
  all_goals
    simp only [H4, permute, pure, Fin.prod_univ_succ, Fin.prod_univ_zero, Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, corr4_1_eval, corr4_2_eval]
    norm_num [Equiv.swap_apply_def]
    <;> simp only [e10, e20, e30, e21, e31, e32]
    <;> ring

private theorem H4_trace (x : I→ℝ) (one : ∑ a,x a*x a=1) : trace (H4 x)=0 := by
  funext j
  simp only [H4,trace_add,trace_sub,trace_smul,trace_pure x one,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,corr4_1_trace x one]
  rw [corr4_2_trace x one]
  have pos : (0:ℝ)<(Fintype.card I:ℝ)+4 := by positivity
  have pos2 : (0:ℝ)<(Fintype.card I:ℝ)+2 := by positivity
  field_simp
  <;> ring

theorem kernel4 (x y : I→ℝ) (ux : ∑ a,x a*x a=1) (uy : ∑ a,y a*y a=1) :
    tensorDot (H4 x) (H4 y)=(∑ a, x a*y a)^4 - 6/((Fintype.card I:ℝ)+4)*(∑ a, x a*y a)^2 + 3/(((Fintype.card I:ℝ)+4)*((Fintype.card I:ℝ)+2))*(∑ a, x a*y a)^0 := by
  have sym := H4_symm x
  have tf := H4_trace x ux
  have e : tensorDot (H4 x) (H4 y)=tensorDot (H4 x) (pure 4 y) := by
    conv_lhs => rhs; unfold H4
    simp [dot_perp sym tf,corr4_1,corr4_2]
  rw [e,tensorDot_comm]
  unfold H4 corr4_1 corr4_2
  simp only [dot_add,dot_sub,dot_smul,dot_pure_pair y uy,pure_dot]
  simp only [dot_pair,trace_pure y uy,pure_dot]
  rw [show (∑ a,y a*x a)=(∑ a,x a*y a) by simp only [mul_comm]]
  try ring

end ProximityPrize.SubmissionBinaryLower.B6407SphericalTensor
