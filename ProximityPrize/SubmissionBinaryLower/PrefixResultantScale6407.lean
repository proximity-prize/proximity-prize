import ProximityPrize.SubmissionBinaryLower.PrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousContact6407
import Mathlib.RingTheory.Polynomial.Resultant.Basic
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X

private def colDegree {m n : ℕ} (j : Fin (m+n)) : ℕ :=
  j.addCases (fun i : Fin m => i.val) (fun i : Fin n => i.val)

private theorem colDegree_sum (m n : ℕ) :
    (∑ j : Fin (m+n),colDegree (m:=m) (n:=n) j)=(∑ i∈Finset.range m,i)+(∑ i∈Finset.range n,i) := by
  calc
    _ = ∑ j : Fin m⊕Fin n,colDegree (m:=m) (n:=n) (finSumFinEquiv j) :=
      (Fintype.sum_equiv (finSumFinEquiv : (Fin m⊕Fin n)≃Fin (m+n)) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp only [colDegree,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
        Fin.addCases_left,Fin.addCases_right,
        Fin.sum_univ_eq_sum_range (fun i : ℕ => i)]

private theorem row_col_difference (m n : ℕ) :
    (∑ i : Fin (m+n),i.val)=(∑ j : Fin (m+n),colDegree (m:=m) (n:=n) j)+m*n := by
  have es : (∑ i∈Finset.range n,(m+i))=n*m+∑ i∈Finset.range n,i := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i),colDegree_sum,Finset.sum_range_add,es]
  ring

private theorem prod_pow_over {R V : Type*} [CommMonoid R]
    (s : Finset V) (r : R) (b : V→ℕ) :
    (∏ x∈s,r^(b x))=r^(∑ x∈s,b x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s h ih => rw [Finset.prod_insert h,Finset.sum_insert h,ih,pow_add]

/-- Padded resultant under a common linear ordinate scaling. The proof uses
diagonal row and column scalings of the Sylvester matrix. -/
theorem resultant_scale_variable {R : Type*} [CommRing R] [IsDomain R]
    (f g : R[X]) (m n : ℕ) (a : R) (an : a≠0) :
    resultant (f.comp (C a*X)) (g.comp (C a*X)) m n=a^(m*n)*resultant f g m n := by
  let rdiag : Matrix (Fin (m+n)) (Fin (m+n)) R := Matrix.diagonal (fun i => a^i.val)
  let cdiag : Matrix (Fin (m+n)) (Fin (m+n)) R := Matrix.diagonal (fun j => a^(colDegree (m:=m) (n:=n) j))
  have eq : sylvester (f.comp (C a*X)) (g.comp (C a*X)) m n*cdiag=
      rdiag*sylvester f g m n := by
    apply Matrix.ext
    intro i j
    dsimp only [rdiag,cdiag]
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    induction j using Fin.addCases with
    | left j =>
      simp only [colDegree,sylvester,Matrix.of_apply,Fin.addCases_left,comp_C_mul_X_coeff]
      split_ifs with h
      · have e : (i.val-j.val)+j.val=i.val := Nat.sub_add_cancel h.1
        rw [mul_assoc,←pow_add,e,mul_comm]
      · simp
    | right j =>
      simp only [colDegree,sylvester,Matrix.of_apply,Fin.addCases_right,comp_C_mul_X_coeff]
      split_ifs with h
      · have e : (i.val-j.val)+j.val=i.val := Nat.sub_add_cancel h.1
        rw [mul_assoc,←pow_add,e,mul_comm]
      · simp
  have d := congrArg Matrix.det eq
  rw [Matrix.det_mul,Matrix.det_mul] at d
  unfold rdiag cdiag at d
  rw [Matrix.det_diagonal,Matrix.det_diagonal,prod_pow_over,prod_pow_over,row_col_difference,pow_add] at d
  change resultant (f.comp (C a*X)) (g.comp (C a*X)) m n*
    a^(∑ j : Fin (m+n),colDegree (m:=m) (n:=n) j)=
      a^(∑ j : Fin (m+n),colDegree (m:=m) (n:=n) j)*a^(m*n)*resultant f g m n at d
  rw [mul_assoc] at d
  conv_lhs at d => rw [mul_comm]
  exact mul_left_cancel₀ (pow_ne_zero _ an) d

section Original
variable {K : Type*} [Field K] [CharP K 2]

theorem corrected_resultant (f h : BiPoly K) (hd : h.natDegree≤4) :
    resultant h (corrected f h) 4 5=(X:K[X])^4*resultant h f 4 5 := by
  unfold corrected
  rw [mul_comm X h,resultant_add_mul_right _ _ _ _ _ (by simp) hd,resultant_C_mul_right]

/-- The initial order-two site chart spends exactly eleven units of the
padded slope-free/slope resultant's spatial order. -/
theorem regular_opening_resultant (f h V W : BiPoly K) (hd : h.natDegree≤4)
    (hv : blow h=C (X:K[X])^3*V)
    (hw : blow (corrected f h)=C (X:K[X])^5*W) :
    (X:K[X])^11*resultant V W 4 5=resultant h f 4 5 := by
  have r : resultant (blow h) (blow (corrected f h)) 4 5=
      (X:K[X])^(4*5)*resultant h (corrected f h) 4 5 :=
    resultant_scale_variable h (corrected f h) 4 5 X X_ne_zero
  rw [hv,hw,←C_pow,←C_pow,resultant_C_mul_left,resultant_C_mul_right,corrected_resultant f h hd] at r
  simp only [←pow_mul,←mul_assoc,←pow_add] at r
  have l : (5*4+3*5:ℕ)=24+11 := by decide
  have rr : (4*5+4:ℕ)=24 := by decide
  have eq : (X:K[X])^24*(X^11*resultant V W 4 5)=X^24*resultant h f 4 5 := by
    simpa only [l,rr,pow_add,mul_assoc] using r
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) eq

end Original

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
