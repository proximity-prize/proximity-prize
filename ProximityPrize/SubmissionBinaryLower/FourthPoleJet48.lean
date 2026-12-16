import ProximityPrize.SubmissionBinaryLower.FourthPoleGraph48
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
namespace Graph
variable {q d : ℕ} (g : Graph K q d)
theorem swap_coeff (P:K[X][X]) (i j:ℕ) :
    ((Bivariate.swap P).coeff i).coeff j=(P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add,coeff_add,hp,hr]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p r hp hr => simp only [map_add,coeff_add,hp,hr]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases h : n=j <;> by_cases k : m=i <;> simp [coeff_monomial,h,k,eq_comm]

theorem swap_bd (P:K[X][X]) (D:ℕ) (H:∀i,(P.coeff i).natDegree≤ D) :
    (Bivariate.swap P).natDegree≤ D := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  ext j
  rw [swap_coeff,coeff_zero,coeff_eq_zero_of_natDegree_lt ((H j).trans_lt hi)]

theorem swap_eval (P:K[X][X]) (z:K) :
    P.map (evalRingHom z)=(Bivariate.swap P).eval (C z) := by
  induction P using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add,Polynomial.map_add,eval_add,hp,hr]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p r hp hr => simp only [map_add,Polynomial.map_add,eval_add,hp,hr]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial]
      rw [Polynomial.map_monomial,Polynomial.coe_evalRingHom,eval_monomial,eval_monomial,
        ← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,map_mul,map_pow]
      ring

def tile (D j k:ℕ) : K[X] :=
  (k.choose j:K[X])*g.A^(k-j)*g.B^(D-k)

def jet (D j u:ℕ) : K[X][X] →ₗ[K] K[X] where
  toFun P := ∑k∈Finset.range (D+1),(Bivariate.swap P).coeff (q*k+u)*g.tile D j k
  map_add' P Q := by simp only [map_add,coeff_add,add_mul,Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [map_smul,Polynomial.coeff_smul,RingHom.id_apply,Finset.smul_sum,smul_mul_assoc]

theorem jet_degree (D j u m:ℕ) (P:K[X][X]) (hd:P.natDegree≤ m) :
    (g.jet D j u P).natDegree≤ m+(D-j)*d := by
  change (∑k∈Finset.range (D+1), (Bivariate.swap P).coeff (q*k+u)*g.tile D j k).natDegree≤_
  apply natDegree_sum_le_of_forall_le
  intro k hk
  replace hk:=Finset.mem_range.mp hk
  by_cases hj : k< j
  · simp [tile,Nat.choose_eq_zero_of_lt hj]
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [swap_coeff,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),coeff_zero]
  unfold tile
  rw [show D-j=(k-j)+(D-k) by omega,add_mul]
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_natCast,natDegree_pow,zero_add]
    exact Nat.mul_le_mul_left _ g.ad
  · rw [natDegree_pow]
    exact Nat.mul_le_mul_left _ g.bd

theorem jet_dvd (D j u:ℕ) (P:K[X][X]) (r:K[X])
    (hh:r.map C∣P) : r∣g.jet D j u P := by
  obtain ⟨Q,rfl⟩:=hh
  change r∣∑k∈Finset.range (D+1), (Bivariate.swap (r.map C*Q)).coeff (q*k+u)*g.tile D j k
  apply Finset.dvd_sum
  intro k hk
  rw [map_mul,Bivariate.swap_map_C,coeff_C_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
end Graph


end
end ProximityPrize.SubmissionBinaryLower.Pole48
