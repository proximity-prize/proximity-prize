import ProximityPrize.SubmissionBinaryLower.PrefixRootTransfer6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
local notation (priority := high) "X" => Polynomial.X

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The unconstrained directions above `deg T` are multiples of a monic
annihilator T. The associated coordinate change has determinant one. -/
noncomputable def monicExtensionMatrix (T : R[X]) (d e : ℕ) :
    Matrix (Fin (d+e)) (Fin (d+e)) R :=
  Matrix.of fun i j => if j.val<d then if j.val=i.val then 1 else 0
    else (T*X^(j.val-d)).coeff i.val

theorem monicExtensionMatrix_det (T : R[X]) (mon : T.Monic)
    (d e : ℕ) (deg : T.natDegree=d) :
    (monicExtensionMatrix T d e).det=1 := by
  classical
  have degcol (j : Fin (d+e)) (hj : ¬ j.val<d) :
      (T*X^(j.val-d)).natDegree=j.val := by
    rw [natDegree_mul mon.ne_zero (pow_ne_zero _ X_ne_zero),natDegree_X_pow,deg]
    omega
  have up : (monicExtensionMatrix T d e).IsUpperTriangular := by
    intro i j gt
    have gt' : j.val < i.val := gt
    simp only [monicExtensionMatrix,Matrix.of_apply]
    split_ifs with h he
    · omega
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt ((degcol j h).trans_lt gt')
  rw [Matrix.det_of_isUpperTriangular up]
  have diag (j : Fin (d+e)) : monicExtensionMatrix T d e j j=1 := by
    simp only [monicExtensionMatrix,Matrix.of_apply,ite_self,if_true]
    split_ifs with h
    · rfl
    · have lc := (mon.mul (monic_X_pow (j.val-d))).leadingCoeff
      rw [←coeff_natDegree,degcol j h] at lc
      exact lc
  simp [diag]

theorem monicExtension_decompose (T p : R[X]) (mon : T.Monic)
    (d e : ℕ) (deg : T.natDegree=d) (pd : p.natDegree<d+e) (dpos : 0<d) :
    ∃ r v : R[X], r.natDegree<d ∧ (v=0 ∨ v.natDegree<e) ∧ p=r+T*v := by
  refine ⟨p %ₘ T,p /ₘ T,?_,?_,(modByMonic_add_div p T).symm⟩
  · rw [←deg]
    exact natDegree_modByMonic_lt p mon (fun h => by simp [h] at deg; omega)
  · by_cases zero : e=0
    · left
      apply (divByMonic_eq_zero_iff mon).2
      apply degree_lt_degree
      omega
    · right
      rw [natDegree_divByMonic p mon,deg]
      omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
