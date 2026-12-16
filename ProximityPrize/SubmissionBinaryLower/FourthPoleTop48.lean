import ProximityPrize.SubmissionBinaryLower.FourthPoleTests48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
theorem top_kill (A P R:K[X][X]) (r:K[X]) (k:ℕ)
    (cop:IsCoprime A.leadingCoeff r) (cap:k< A.natDegree)
    (md:C r∣P-A*R) (high:∀i,k < i → r∣P.coeff i) :
    C r∣P := by
  let I := Ideal.span {r}
  let φ := Ideal.Quotient.mk I
  have rhs (x:K[X]) : φ x=0 ↔ r∣x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have low : (P.map φ).natDegree≤ k := by
    refine natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => ?_)
    rw [coeff_map]
    exact (rhs _).mpr (high i hi)
  have ep : P.map φ=A.map φ*R.map φ := by
    obtain ⟨U,e⟩:=md
    have H := congrArg (fun Q => Polynomial.map φ Q) e
    simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,(rhs r).mpr (dvd_refl _),map_zero,zero_mul] at H
    exact sub_eq_zero.mp H
  have target : P.map φ=0 := by
    by_contra pn
    haveI : Nontrivial (K[X] ⧸ I) := by
      by_contra! h
      exact pn (Subsingleton.elim _ _)
    have rn : R.map φ≠0 := by
      intro e
      exact pn (by rw [ep,e,mul_zero])
    have unit : IsUnit (φ A.leadingCoeff) := (cop.map φ).isUnit_of_dvd
      (by rw [(rhs r).mpr (dvd_refl _)];exact dvd_zero _)
    have lc : (A.map φ).leadingCoeff*(R.map φ).leadingCoeff ≠0 := by
      rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ unit.ne_zero]
      exact fun e => leadingCoeff_ne_zero.mpr rn (unit.mul_left_cancel (e.trans (mul_zero _).symm))
    rw [ep,natDegree_mul' lc,natDegree_map_of_leadingCoeff_ne_zero φ unit.ne_zero] at low
    omega
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  rw [←rhs,←coeff_map,target,coeff_zero]

theorem tail_change {R:Type} [CommRing R] (P:R[X]) (z r:R) (k:ℕ)
    (high:∀i,k < i → r∣P.coeff i) :
    r∣(taylor z P).coeff k-P.coeff k := by
  have rep (n:ℕ) (a:R) :
      r∣(taylor z (monomial n a)).coeff k-(monomial n a).coeff k ∨ k< n := by
    by_cases h : k< n
    · exact Or.inr h
    left
    rw [taylor_coeff,hasseDeriv_monomial,eval_monomial,coeff_monomial]
    by_cases en : n=k
    · simp [en]
    · simp [en,Nat.choose_eq_zero_of_lt (by omega : n< k)]
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
  simp only [map_sum,finset_sum_coeff,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  rw [C_mul_X_pow_eq_monomial]
  rcases rep i (P.coeff i) with h|h
  · exact h
  rw [taylor_coeff,hasseDeriv_monomial,eval_monomial,coeff_monomial,Finsupp.single_eq_of_ne (by omega : k≠i),sub_zero]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (high i h) _) _


end
end ProximityPrize.SubmissionBinaryLower.Pole48
