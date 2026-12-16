import ProximityPrize.SubmissionBinaryLower.PrefixCRT6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500

variable {R I : Type*} [CommRing R] [IsDomain R]

noncomputable def vecPoly {d : ℕ} (v : Fin d→R) : R[X] :=
  ∑ j : Fin d,monomial j.val (v j)

theorem vecPoly_zero (d : ℕ) : vecPoly (0 : Fin d→R)=0 := by
  unfold vecPoly
  simp

theorem vecPoly_lt {d : ℕ} (v : Fin d→R) (pos : 0<d) :
    (vecPoly v).natDegree<d := by
  apply (show (vecPoly v).natDegree≤d-1 from ?_).trans_lt (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt i.isLt)






private theorem coeff_vecPoly_mul (p : R[X]) {d : ℕ} (v : Fin d→R) (i : ℕ) :
    (vecPoly v*p).coeff i=
      ∑ j : Fin d,if j.val ≤ i then p.coeff (i-j.val)*v j else 0 := by
  unfold vecPoly
  rw [Finset.sum_mul,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val ≤ i
  · rw [if_pos h]
    conv_lhs => rw [←Nat.sub_add_cancel h]
    rw [coeff_monomial_mul,mul_comm]
  · rw [if_neg h,←C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_neg h,mul_zero]

theorem sylvester_coeff (f g : R[X]) (d e : ℕ)
    (fd : f.natDegree≤d) (gd : g.natDegree≤e)
    (u : Fin d→R) (v : Fin e→R) (i : Fin (d+e)) :
    (vecPoly u*g+vecPoly v*f).coeff i.val=
      ∑ j : Fin (d+e),sylvester f g d e i j*(j.addCases u v) := by
  have e₀ :
      (∑ j : Fin (d+e),sylvester f g d e i j*(j.addCases u v))=
        ∑ j : Fin d⊕Fin e,
          sylvester f g d e i (finSumFinEquiv j)*((finSumFinEquiv j).addCases u v) :=
    (Fintype.sum_equiv (finSumFinEquiv : (Fin d⊕Fin e)≃Fin (d+e)) _ _ (fun _ => rfl)).symm
  rw [e₀,Fintype.sum_sum_type,coeff_add,coeff_vecPoly_mul,coeff_vecPoly_mul]
  simp only [sylvester,Matrix.of_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
    Fin.addCases_left,Fin.addCases_right,Set.mem_Icc]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    by_cases past : j.val ≤ i.val
    · rw [if_pos past]
      by_cases within : i.val≤j.val+e
      · rw [if_pos ⟨past,within⟩]
      · rw [if_neg (fun h => within h.2),zero_mul]
        rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i.val-j.val),zero_mul]
    · rw [if_neg past,if_neg (fun h => past h.1),zero_mul]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases past : j.val ≤ i.val
    · rw [if_pos past]
      by_cases within : i.val≤j.val+d
      · rw [if_pos ⟨past,within⟩]
      · rw [if_neg (fun h => within h.2),zero_mul]
        rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i.val-j.val),zero_mul]
    · rw [if_neg past,if_neg (fun h => past h.1),zero_mul]

structure PolynomialBasisCertificate (π : R) (P : R[X]→Prop) (d idx : ℕ) where
  matrix : Matrix (Fin d) (Fin d) R
  columns : ∀ j,P (vecPoly (fun i => matrix i j))
  spans : ∀ p : R[X],p.natDegree<d → P p →
    ∃ v : Fin d→R,∀ i : Fin d,p.coeff i.val=∑ j,matrix i j*v j
  unit : R
  unit_isUnit : IsUnit unit
  det_eq : matrix.det=π^idx*unit

theorem budget_from_polynomial_bases (π : R) (pn : π≠0)
    (P Q : R[X]→Prop) (pzero : P 0)
    (pq : ∀ a b : R[X],P a→P b→Q (a*b))
    (qadd : ∀ a b : R[X],Q a→Q b→Q (a+b))
    (f g : R[X]) (d e : ℕ) (dpos : 0<d) (epos : 0<e)
    (fd : f.natDegree≤d) (gd : g.natDegree≤e)
    (fTree : P f) (gTree : P g) (cost gain : ℕ)
    (left : PolynomialBasisCertificate π P d cost)
    (right : PolynomialBasisCertificate π P e cost)
    (out : PolynomialBasisCertificate π Q (d+e) (2*cost+gain)) :
    π^gain∣resultant f g d e := by
  let eqv : (Fin d⊕Fin e) ≃ Fin (d+e) := finSumFinEquiv
  let B := (Matrix.fromBlocks left.matrix (0:Matrix (Fin d) (Fin e) R)
    (0:Matrix (Fin e) (Fin d) R) right.matrix).reindex eqv eqv
  let u (j : Fin (d+e)) (k : Fin d) := B (eqv (.inl k)) j
  let v (j : Fin (d+e)) (k : Fin e) := B (eqv (.inr k)) j
  have uT (j : Fin (d+e)) : P (vecPoly (u j)) := by
    induction j using Fin.addCases with
    | left j =>
      have e : u (Fin.castAdd e j)=(fun i => left.matrix i j) := by
        funext i
        simp [u,B,eqv,Matrix.reindex_apply,Matrix.fromBlocks_apply₁₁]
      rw [e]
      exact left.columns j
    | right j =>
      have r : u (Fin.natAdd d j)=0 := by
        funext i
        simp [u,B,eqv,Matrix.reindex_apply,Matrix.fromBlocks_apply₁₂]
      rw [r,vecPoly_zero]
      exact pzero
  have vT (j : Fin (d+e)) : P (vecPoly (v j)) := by
    induction j using Fin.addCases with
    | left j =>
      have r : v (Fin.castAdd e j)=0 := by
        funext i
        simp [v,B,eqv,Matrix.reindex_apply,Matrix.fromBlocks_apply₂₁]
      rw [r,vecPoly_zero]
      exact pzero
    | right j =>
      have r : v (Fin.natAdd d j)=(fun i => right.matrix i j) := by
        funext i
        simp [v,B,eqv,Matrix.reindex_apply,Matrix.fromBlocks_apply₂₂]
      rw [r]
      exact right.columns j
  let M (j : Fin (d+e)) := vecPoly (u j)*g+vecPoly (v j)*f
  have Mp (j : Fin (d+e)) : (M j).natDegree<d+e := by
    have p := vecPoly_lt (u j) dpos
    have q := vecPoly_lt (v j) epos
    exact (natDegree_add_le _ _).trans_lt (max_lt
      (natDegree_mul_le.trans_lt (by omega)) (natDegree_mul_le.trans_lt (by omega)))
  have mt (j : Fin (d+e)) : Q (M j) :=
    qadd _ _ (pq _ _ (uT j) gTree) (pq _ _ (vT j) fTree)
  choose col hcol using fun j : Fin (d+e) => out.spans (M j) (Mp j) (mt j)
  let D : Matrix (Fin (d+e)) (Fin (d+e)) R := Matrix.of fun i j => col j i
  have eq : sylvester f g d e*B=out.matrix*D := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    dsimp only [D,Matrix.of_apply]
    rw [←hcol j i]
    have hs := sylvester_coeff f g d e fd gd (u j) (v j) i
    change _=(M j).coeff i.val
    rw [hs]
    apply Finset.sum_congr rfl
    intro k _
    induction k using Fin.addCases <;> simp [u,v,eqv]
  have det : B.det=π^(2*(cost))*(left.unit*right.unit) := by
    dsimp only [B]
    rw [Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,left.det_eq,right.det_eq]
    rw [two_mul,pow_add]
    ring
  exact lattice_budget_indices π pn (2*cost) gain (sylvester f g d e) B out.matrix D _ _
    (left.unit_isUnit.mul right.unit_isUnit) det out.det_eq eq


end ProximityPrize.SubmissionBinaryLower.B6407Prefix
