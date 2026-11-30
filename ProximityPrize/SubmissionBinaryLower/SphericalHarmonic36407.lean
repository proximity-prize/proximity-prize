import ProximityPrize.SubmissionBinaryLower.SphericalHarmonic26407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SphericalTensor

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {I : Type*} [Fintype I]

private noncomputable def corr3_1 (x : I→ℝ) : Tensor I 3 :=
  permute (Equiv.refl _) (insertPair (pure 1 x)) +
  permute (Equiv.swap (1:Fin 3) 2) (insertPair (pure 1 x)) +
  permute (Equiv.swap (0:Fin 3) 1 * Equiv.swap (1:Fin 3) 2) (insertPair (pure 1 x))

private theorem corr3_1_eval (x : I→ℝ) (j : Fin 3→I) :
    corr3_1 x j =
    delta (j 0) (j 1) * x (j 2) +
    delta (j 0) (j 2) * x (j 1) +
    delta (j 1) (j 2) * x (j 0) := by
  simp only [corr3_1,Pi.add_apply,permute,insertPair,pure,Fin.prod_univ_succ,
    Fin.prod_univ_zero,Function.comp_apply]
  simp only [mul_assoc,mul_one]
  rfl

private theorem corr3_1_trace (x : I→ℝ) (one : ∑ a,x a*x a=1)
    (j : Fin 1→I) : trace (corr3_1 x) j =
      ((Fintype.card I:ℝ)+2) * pure 1 x j := by
  unfold trace
  simp_rw [corr3_1_eval]
  change (∑ a : I, (delta a a * x (j 0) + delta a (j 0) * x a + delta a (j 0) * x a)) = _
  have e0 : (∑ a : I, delta a a * x (j 0))=((Fintype.card I:ℝ))*(x (j 0)) := by
    calc
      _ = ∑ a : I, ((1:ℝ))*(x (j 0)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, (1:ℝ))=(Fintype.card I:ℝ) from by simp]
  have e1 : (∑ a : I, delta a (j 0) * x a)=(x (j 0))*(1) := by
    calc
      _ = ∑ a : I, (delta a (j 0)*x a)*(1) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 0)*x a)=x (j 0) from sum_delta_mul (j 0) x]
  have e2 : (∑ a : I, delta a (j 0) * x a)=(x (j 0))*(1) := by
    calc
      _ = ∑ a : I, (delta a (j 0)*x a)*(1) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 0)*x a)=x (j 0) from sum_delta_mul (j 0) x]
  have fprod : pure 1 x j=x (j 0) := by
    simp only [pure,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    try rfl
  simp only [Finset.sum_add_distrib, e0, e1, e2, fprod]
  try ring

noncomputable def H3 (x : I→ℝ) : Tensor I 3 :=
  pure 3 x - ((1/((Fintype.card I:ℝ)+2)) : ℝ) • corr3_1 x

private theorem H3_symm (x : I→ℝ) : Symmetric (H3 x) := by
  apply symmetric_of_swap
  intro a b
  funext j
  have e10 : delta (j 1) (j 0)=delta (j 0) (j 1) := delta_comm _ _
  have e20 : delta (j 2) (j 0)=delta (j 0) (j 2) := delta_comm _ _
  have e21 : delta (j 2) (j 1)=delta (j 1) (j 2) := delta_comm _ _
  fin_cases a <;> fin_cases b
  all_goals
    simp only [H3, permute, pure, Fin.prod_univ_succ, Fin.prod_univ_zero, Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, corr3_1_eval]
    norm_num [Equiv.swap_apply_def]
    <;> simp only [e10, e20, e21]
    <;> ring

private theorem H3_trace (x : I→ℝ) (one : ∑ a,x a*x a=1) : trace (H3 x)=0 := by
  funext j
  simp only [H3,trace_add,trace_sub,trace_smul,trace_pure x one,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,corr3_1_trace x one]
  have pos : (0:ℝ)<(Fintype.card I:ℝ)+2 := by positivity
  field_simp
  <;> ring

theorem kernel3 (x y : I→ℝ) (ux : ∑ a,x a*x a=1) (uy : ∑ a,y a*y a=1) :
    tensorDot (H3 x) (H3 y)=(∑ a, x a*y a)^3 - 3/((Fintype.card I:ℝ)+2)*(∑ a, x a*y a)^1 := by
  have sym := H3_symm x
  have tf := H3_trace x ux
  have e : tensorDot (H3 x) (H3 y)=tensorDot (H3 x) (pure 3 y) := by
    conv_lhs => rhs; unfold H3
    simp [dot_perp sym tf,corr3_1]
  rw [e,tensorDot_comm]
  unfold H3 corr3_1
  simp only [dot_add,dot_sub,dot_smul,dot_pure_pair y uy,pure_dot]
  rw [show (∑ a,y a*x a)=(∑ a,x a*y a) by simp only [mul_comm]]
  try ring

end ProximityPrize.SubmissionBinaryLower.B6407SphericalTensor
