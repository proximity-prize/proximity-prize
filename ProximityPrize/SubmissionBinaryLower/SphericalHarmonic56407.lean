import ProximityPrize.SubmissionBinaryLower.SphericalHarmonic26407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SphericalTensor

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {I : Type*} [Fintype I]

private noncomputable def corr5_1 (x : I→ℝ) : Tensor I 5 :=
  permute (Equiv.refl _) (insertPair (pure 3 x)) +
  permute (Equiv.swap (1:Fin 5) 2) (insertPair (pure 3 x)) +
  permute (Equiv.swap (1:Fin 5) 3 * Equiv.swap (2:Fin 5) 3) (insertPair (pure 3 x)) +
  permute (Equiv.swap (1:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (3:Fin 5) 4) (insertPair (pure 3 x)) +
  permute (Equiv.swap (0:Fin 5) 1 * Equiv.swap (1:Fin 5) 2) (insertPair (pure 3 x)) +
  permute (Equiv.swap (0:Fin 5) 1 * Equiv.swap (1:Fin 5) 3 * Equiv.swap (2:Fin 5) 3) (insertPair (pure 3 x)) +
  permute (Equiv.swap (0:Fin 5) 1 * Equiv.swap (1:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (3:Fin 5) 4) (insertPair (pure 3 x)) +
  permute (Equiv.swap (0:Fin 5) 2 * Equiv.swap (1:Fin 5) 3) (insertPair (pure 3 x)) +
  permute (Equiv.swap (0:Fin 5) 2 * Equiv.swap (1:Fin 5) 4 * Equiv.swap (3:Fin 5) 4) (insertPair (pure 3 x)) +
  permute (Equiv.swap (0:Fin 5) 3 * Equiv.swap (1:Fin 5) 4 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4) (insertPair (pure 3 x))

private theorem corr5_1_eval (x : I→ℝ) (j : Fin 5→I) :
    corr5_1 x j =
    delta (j 0) (j 1) * x (j 2) * x (j 3) * x (j 4) +
    delta (j 0) (j 2) * x (j 1) * x (j 3) * x (j 4) +
    delta (j 0) (j 3) * x (j 1) * x (j 2) * x (j 4) +
    delta (j 0) (j 4) * x (j 1) * x (j 2) * x (j 3) +
    delta (j 1) (j 2) * x (j 0) * x (j 3) * x (j 4) +
    delta (j 1) (j 3) * x (j 0) * x (j 2) * x (j 4) +
    delta (j 1) (j 4) * x (j 0) * x (j 2) * x (j 3) +
    delta (j 2) (j 3) * x (j 0) * x (j 1) * x (j 4) +
    delta (j 2) (j 4) * x (j 0) * x (j 1) * x (j 3) +
    delta (j 3) (j 4) * x (j 0) * x (j 1) * x (j 2) := by
  simp only [corr5_1,Pi.add_apply,permute,insertPair,pure,Fin.prod_univ_succ,
    Fin.prod_univ_zero,Function.comp_apply]
  simp only [mul_assoc,mul_one]
  rfl

private theorem corr5_1_trace (x : I→ℝ) (one : ∑ a,x a*x a=1)
    (j : Fin 3→I) : trace (corr5_1 x) j =
      ((Fintype.card I:ℝ)+6) * pure 3 x j + (delta (j 0) (j 1) * x (j 2) + delta (j 0) (j 2) * x (j 1) + delta (j 1) (j 2) * x (j 0)) := by
  unfold trace
  simp_rw [corr5_1_eval]
  change (∑ a : I, (delta a a * x (j 0) * x (j 1) * x (j 2) + delta a (j 0) * x a * x (j 1) * x (j 2) + delta a (j 1) * x a * x (j 0) * x (j 2) + delta a (j 2) * x a * x (j 0) * x (j 1) + delta a (j 0) * x a * x (j 1) * x (j 2) + delta a (j 1) * x a * x (j 0) * x (j 2) + delta a (j 2) * x a * x (j 0) * x (j 1) + delta (j 0) (j 1) * x a * x a * x (j 2) + delta (j 0) (j 2) * x a * x a * x (j 1) + delta (j 1) (j 2) * x a * x a * x (j 0))) = _
  have e0 : (∑ a : I, delta a a * x (j 0) * x (j 1) * x (j 2))=((Fintype.card I:ℝ))*(x (j 0) * x (j 1) * x (j 2)) := by
    calc
      _ = ∑ a : I, ((1:ℝ))*(x (j 0) * x (j 1) * x (j 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, (1:ℝ))=(Fintype.card I:ℝ) from by simp]
  have e1 : (∑ a : I, delta a (j 0) * x a * x (j 1) * x (j 2))=(x (j 0))*(x (j 1) * x (j 2)) := by
    calc
      _ = ∑ a : I, (delta a (j 0)*x a)*(x (j 1) * x (j 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 0)*x a)=x (j 0) from sum_delta_mul (j 0) x]
  have e2 : (∑ a : I, delta a (j 1) * x a * x (j 0) * x (j 2))=(x (j 1))*(x (j 0) * x (j 2)) := by
    calc
      _ = ∑ a : I, (delta a (j 1)*x a)*(x (j 0) * x (j 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 1)*x a)=x (j 1) from sum_delta_mul (j 1) x]
  have e3 : (∑ a : I, delta a (j 2) * x a * x (j 0) * x (j 1))=(x (j 2))*(x (j 0) * x (j 1)) := by
    calc
      _ = ∑ a : I, (delta a (j 2)*x a)*(x (j 0) * x (j 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 2)*x a)=x (j 2) from sum_delta_mul (j 2) x]
  have e4 : (∑ a : I, delta a (j 0) * x a * x (j 1) * x (j 2))=(x (j 0))*(x (j 1) * x (j 2)) := by
    calc
      _ = ∑ a : I, (delta a (j 0)*x a)*(x (j 1) * x (j 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 0)*x a)=x (j 0) from sum_delta_mul (j 0) x]
  have e5 : (∑ a : I, delta a (j 1) * x a * x (j 0) * x (j 2))=(x (j 1))*(x (j 0) * x (j 2)) := by
    calc
      _ = ∑ a : I, (delta a (j 1)*x a)*(x (j 0) * x (j 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 1)*x a)=x (j 1) from sum_delta_mul (j 1) x]
  have e6 : (∑ a : I, delta a (j 2) * x a * x (j 0) * x (j 1))=(x (j 2))*(x (j 0) * x (j 1)) := by
    calc
      _ = ∑ a : I, (delta a (j 2)*x a)*(x (j 0) * x (j 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 2)*x a)=x (j 2) from sum_delta_mul (j 2) x]
  have e7 : (∑ a : I, delta (j 0) (j 1) * x a * x a * x (j 2))=(1)*(delta (j 0) (j 1) * x (j 2)) := by
    calc
      _ = ∑ a : I, (x a*x a)*(delta (j 0) (j 1) * x (j 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, x a*x a)=1 from one]
  have e8 : (∑ a : I, delta (j 0) (j 2) * x a * x a * x (j 1))=(1)*(delta (j 0) (j 2) * x (j 1)) := by
    calc
      _ = ∑ a : I, (x a*x a)*(delta (j 0) (j 2) * x (j 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, x a*x a)=1 from one]
  have e9 : (∑ a : I, delta (j 1) (j 2) * x a * x a * x (j 0))=(1)*(delta (j 1) (j 2) * x (j 0)) := by
    calc
      _ = ∑ a : I, (x a*x a)*(delta (j 1) (j 2) * x (j 0)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, x a*x a)=1 from one]
  have fprod : pure 3 x j=x (j 0) * x (j 1) * x (j 2) := by
    simp only [pure,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    simp only [mul_assoc] <;> rfl
  simp only [Finset.sum_add_distrib, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, fprod]
  try ring

private noncomputable def corr5_2 (x : I→ℝ) : Tensor I 5 :=
  permute (Equiv.refl _) (insertPair (insertPair (pure 1 x))) +
  permute (Equiv.swap (3:Fin 5) 4) (insertPair (insertPair (pure 1 x))) +
  permute (Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4) (insertPair (insertPair (pure 1 x))) +
  permute (Equiv.swap (1:Fin 5) 2) (insertPair (insertPair (pure 1 x))) +
  permute (Equiv.swap (1:Fin 5) 2 * Equiv.swap (3:Fin 5) 4) (insertPair (insertPair (pure 1 x))) +
  permute (Equiv.swap (1:Fin 5) 2 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4) (insertPair (insertPair (pure 1 x))) +
  permute (Equiv.swap (1:Fin 5) 3 * Equiv.swap (2:Fin 5) 3) (insertPair (insertPair (pure 1 x))) +
  permute (Equiv.swap (1:Fin 5) 3 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4) (insertPair (insertPair (pure 1 x))) +
  permute (Equiv.swap (1:Fin 5) 3 * Equiv.swap (3:Fin 5) 4) (insertPair (insertPair (pure 1 x))) +
  permute (Equiv.swap (1:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (3:Fin 5) 4) (insertPair (insertPair (pure 1 x))) +
  permute (Equiv.swap (1:Fin 5) 4 * Equiv.swap (2:Fin 5) 4) (insertPair (insertPair (pure 1 x))) +
  permute (Equiv.swap (1:Fin 5) 4) (insertPair (insertPair (pure 1 x))) +
  permute (Equiv.swap (0:Fin 5) 1 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4) (insertPair (insertPair (pure 1 x))) +
  permute (Equiv.swap (0:Fin 5) 1 * Equiv.swap (1:Fin 5) 3 * Equiv.swap (3:Fin 5) 4) (insertPair (insertPair (pure 1 x))) +
  permute (Equiv.swap (0:Fin 5) 1 * Equiv.swap (1:Fin 5) 4) (insertPair (insertPair (pure 1 x)))

private theorem corr5_2_eval (x : I→ℝ) (j : Fin 5→I) :
    corr5_2 x j =
    delta (j 0) (j 1) * delta (j 2) (j 3) * x (j 4) +
    delta (j 0) (j 1) * delta (j 2) (j 4) * x (j 3) +
    delta (j 0) (j 1) * delta (j 3) (j 4) * x (j 2) +
    delta (j 0) (j 2) * delta (j 1) (j 3) * x (j 4) +
    delta (j 0) (j 2) * delta (j 1) (j 4) * x (j 3) +
    delta (j 0) (j 2) * delta (j 3) (j 4) * x (j 1) +
    delta (j 0) (j 3) * delta (j 1) (j 2) * x (j 4) +
    delta (j 0) (j 3) * delta (j 1) (j 4) * x (j 2) +
    delta (j 0) (j 3) * delta (j 2) (j 4) * x (j 1) +
    delta (j 0) (j 4) * delta (j 1) (j 2) * x (j 3) +
    delta (j 0) (j 4) * delta (j 1) (j 3) * x (j 2) +
    delta (j 0) (j 4) * delta (j 2) (j 3) * x (j 1) +
    delta (j 1) (j 2) * delta (j 3) (j 4) * x (j 0) +
    delta (j 1) (j 3) * delta (j 2) (j 4) * x (j 0) +
    delta (j 1) (j 4) * delta (j 2) (j 3) * x (j 0) := by
  simp only [corr5_2,Pi.add_apply,permute,insertPair,pure,Fin.prod_univ_succ,
    Fin.prod_univ_zero,Function.comp_apply]
  simp only [mul_assoc,mul_one]
  rfl

private theorem corr5_2_trace (x : I→ℝ) (one : ∑ a,x a*x a=1)
    (j : Fin 3→I) : trace (corr5_2 x) j =
      ((Fintype.card I:ℝ)+4) * (delta (j 0) (j 1) * x (j 2) + delta (j 0) (j 2) * x (j 1) + delta (j 1) (j 2) * x (j 0)) := by
  unfold trace
  simp_rw [corr5_2_eval]
  change (∑ a : I, (delta a a * delta (j 0) (j 1) * x (j 2) + delta a a * delta (j 0) (j 2) * x (j 1) + delta a a * delta (j 1) (j 2) * x (j 0) + delta a (j 0) * delta a (j 1) * x (j 2) + delta a (j 0) * delta a (j 2) * x (j 1) + delta a (j 0) * delta (j 1) (j 2) * x a + delta a (j 1) * delta a (j 0) * x (j 2) + delta a (j 1) * delta a (j 2) * x (j 0) + delta a (j 1) * delta (j 0) (j 2) * x a + delta a (j 2) * delta a (j 0) * x (j 1) + delta a (j 2) * delta a (j 1) * x (j 0) + delta a (j 2) * delta (j 0) (j 1) * x a + delta a (j 0) * delta (j 1) (j 2) * x a + delta a (j 1) * delta (j 0) (j 2) * x a + delta a (j 2) * delta (j 0) (j 1) * x a)) = _
  have e0 : (∑ a : I, delta a a * delta (j 0) (j 1) * x (j 2))=((Fintype.card I:ℝ))*(delta (j 0) (j 1) * x (j 2)) := by
    calc
      _ = ∑ a : I, ((1:ℝ))*(delta (j 0) (j 1) * x (j 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, (1:ℝ))=(Fintype.card I:ℝ) from by simp]
  have e1 : (∑ a : I, delta a a * delta (j 0) (j 2) * x (j 1))=((Fintype.card I:ℝ))*(delta (j 0) (j 2) * x (j 1)) := by
    calc
      _ = ∑ a : I, ((1:ℝ))*(delta (j 0) (j 2) * x (j 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, (1:ℝ))=(Fintype.card I:ℝ) from by simp]
  have e2 : (∑ a : I, delta a a * delta (j 1) (j 2) * x (j 0))=((Fintype.card I:ℝ))*(delta (j 1) (j 2) * x (j 0)) := by
    calc
      _ = ∑ a : I, ((1:ℝ))*(delta (j 1) (j 2) * x (j 0)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, (1:ℝ))=(Fintype.card I:ℝ) from by simp]
  have e3 : (∑ a : I, delta a (j 0) * delta a (j 1) * x (j 2))=(delta (j 0) (j 1))*(x (j 2)) := by
    calc
      _ = ∑ a : I, (delta a (j 0)*delta a (j 1))*(x (j 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 0)*delta a (j 1))=delta (j 0) (j 1) from sum_delta_delta (j 0) (j 1)]
  have e4 : (∑ a : I, delta a (j 0) * delta a (j 2) * x (j 1))=(delta (j 0) (j 2))*(x (j 1)) := by
    calc
      _ = ∑ a : I, (delta a (j 0)*delta a (j 2))*(x (j 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 0)*delta a (j 2))=delta (j 0) (j 2) from sum_delta_delta (j 0) (j 2)]
  have e5 : (∑ a : I, delta a (j 0) * delta (j 1) (j 2) * x a)=(x (j 0))*(delta (j 1) (j 2)) := by
    calc
      _ = ∑ a : I, (delta a (j 0)*x a)*(delta (j 1) (j 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 0)*x a)=x (j 0) from sum_delta_mul (j 0) x]
  have e6 : (∑ a : I, delta a (j 1) * delta a (j 0) * x (j 2))=(delta (j 1) (j 0))*(x (j 2)) := by
    calc
      _ = ∑ a : I, (delta a (j 1)*delta a (j 0))*(x (j 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 1)*delta a (j 0))=delta (j 1) (j 0) from sum_delta_delta (j 1) (j 0)]
  have e7 : (∑ a : I, delta a (j 1) * delta a (j 2) * x (j 0))=(delta (j 1) (j 2))*(x (j 0)) := by
    calc
      _ = ∑ a : I, (delta a (j 1)*delta a (j 2))*(x (j 0)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 1)*delta a (j 2))=delta (j 1) (j 2) from sum_delta_delta (j 1) (j 2)]
  have e8 : (∑ a : I, delta a (j 1) * delta (j 0) (j 2) * x a)=(x (j 1))*(delta (j 0) (j 2)) := by
    calc
      _ = ∑ a : I, (delta a (j 1)*x a)*(delta (j 0) (j 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 1)*x a)=x (j 1) from sum_delta_mul (j 1) x]
  have e9 : (∑ a : I, delta a (j 2) * delta a (j 0) * x (j 1))=(delta (j 2) (j 0))*(x (j 1)) := by
    calc
      _ = ∑ a : I, (delta a (j 2)*delta a (j 0))*(x (j 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 2)*delta a (j 0))=delta (j 2) (j 0) from sum_delta_delta (j 2) (j 0)]
  have e10 : (∑ a : I, delta a (j 2) * delta a (j 1) * x (j 0))=(delta (j 2) (j 1))*(x (j 0)) := by
    calc
      _ = ∑ a : I, (delta a (j 2)*delta a (j 1))*(x (j 0)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 2)*delta a (j 1))=delta (j 2) (j 1) from sum_delta_delta (j 2) (j 1)]
  have e11 : (∑ a : I, delta a (j 2) * delta (j 0) (j 1) * x a)=(x (j 2))*(delta (j 0) (j 1)) := by
    calc
      _ = ∑ a : I, (delta a (j 2)*x a)*(delta (j 0) (j 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 2)*x a)=x (j 2) from sum_delta_mul (j 2) x]
  have e12 : (∑ a : I, delta a (j 0) * delta (j 1) (j 2) * x a)=(x (j 0))*(delta (j 1) (j 2)) := by
    calc
      _ = ∑ a : I, (delta a (j 0)*x a)*(delta (j 1) (j 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 0)*x a)=x (j 0) from sum_delta_mul (j 0) x]
  have e13 : (∑ a : I, delta a (j 1) * delta (j 0) (j 2) * x a)=(x (j 1))*(delta (j 0) (j 2)) := by
    calc
      _ = ∑ a : I, (delta a (j 1)*x a)*(delta (j 0) (j 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 1)*x a)=x (j 1) from sum_delta_mul (j 1) x]
  have e14 : (∑ a : I, delta a (j 2) * delta (j 0) (j 1) * x a)=(x (j 2))*(delta (j 0) (j 1)) := by
    calc
      _ = ∑ a : I, (delta a (j 2)*x a)*(delta (j 0) (j 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        (try simp only [delta_diag]) <;> ring
      _ = _ := by
        rw [←Finset.sum_mul]
        rw [show (∑ a : I, delta a (j 2)*x a)=x (j 2) from sum_delta_mul (j 2) x]
  simp only [Finset.sum_add_distrib, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, delta_comm (j 1) (j 0), delta_comm (j 2) (j 0), delta_comm (j 2) (j 1)]
  try ring

noncomputable def H5 (x : I→ℝ) : Tensor I 5 :=
  pure 5 x - ((1/((Fintype.card I:ℝ)+6)) : ℝ) • corr5_1 x + ((1/(((Fintype.card I:ℝ)+6)*((Fintype.card I:ℝ)+4))) : ℝ) • corr5_2 x

private theorem H5_symm (x : I→ℝ) : Symmetric (H5 x) := by
  apply symmetric_of_swap
  intro a b
  funext j
  have e10 : delta (j 1) (j 0)=delta (j 0) (j 1) := delta_comm _ _
  have e20 : delta (j 2) (j 0)=delta (j 0) (j 2) := delta_comm _ _
  have e30 : delta (j 3) (j 0)=delta (j 0) (j 3) := delta_comm _ _
  have e40 : delta (j 4) (j 0)=delta (j 0) (j 4) := delta_comm _ _
  have e21 : delta (j 2) (j 1)=delta (j 1) (j 2) := delta_comm _ _
  have e31 : delta (j 3) (j 1)=delta (j 1) (j 3) := delta_comm _ _
  have e41 : delta (j 4) (j 1)=delta (j 1) (j 4) := delta_comm _ _
  have e32 : delta (j 3) (j 2)=delta (j 2) (j 3) := delta_comm _ _
  have e42 : delta (j 4) (j 2)=delta (j 2) (j 4) := delta_comm _ _
  have e43 : delta (j 4) (j 3)=delta (j 3) (j 4) := delta_comm _ _
  fin_cases a <;> fin_cases b
  all_goals
    simp only [H5, permute, pure, Fin.prod_univ_succ, Fin.prod_univ_zero, Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, corr5_1_eval, corr5_2_eval]
    norm_num [Equiv.swap_apply_def]
    <;> simp only [e10, e20, e30, e40, e21, e31, e41, e32, e42, e43]
    <;> ring

private theorem H5_trace (x : I→ℝ) (one : ∑ a,x a*x a=1) : trace (H5 x)=0 := by
  funext j
  simp only [H5,trace_add,trace_sub,trace_smul,trace_pure x one,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,corr5_1_trace x one]
  rw [corr5_2_trace x one]
  have pos : (0:ℝ)<(Fintype.card I:ℝ)+6 := by positivity
  have pos2 : (0:ℝ)<(Fintype.card I:ℝ)+4 := by positivity
  field_simp
  <;> ring

theorem kernel5 (x y : I→ℝ) (ux : ∑ a,x a*x a=1) (uy : ∑ a,y a*y a=1) :
    tensorDot (H5 x) (H5 y)=(∑ a, x a*y a)^5 - 10/((Fintype.card I:ℝ)+6)*(∑ a, x a*y a)^3 + 15/(((Fintype.card I:ℝ)+6)*((Fintype.card I:ℝ)+4))*(∑ a, x a*y a)^1 := by
  have sym := H5_symm x
  have tf := H5_trace x ux
  have e : tensorDot (H5 x) (H5 y)=tensorDot (H5 x) (pure 5 y) := by
    conv_lhs => rhs; unfold H5
    simp [dot_perp sym tf,corr5_1,corr5_2]
  rw [e,tensorDot_comm]
  unfold H5 corr5_1 corr5_2
  simp only [dot_add,dot_sub,dot_smul,dot_pure_pair y uy,pure_dot]
  simp only [dot_pair,trace_pure y uy,pure_dot]
  rw [show (∑ a,y a*x a)=(∑ a,x a*y a) by simp only [mul_comm]]
  try ring

end ProximityPrize.SubmissionBinaryLower.B6407SphericalTensor
