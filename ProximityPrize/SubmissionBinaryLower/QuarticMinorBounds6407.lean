import ProximityPrize.SubmissionBinaryLower.QuarticResidue6407
import ProximityPrize.SubmissionBinaryLower.OrderCap
import ProximityPrize.SubmissionBinaryLower.B6401FactorBound
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401ContactKerD B6401QuotInterp
open B6407SeedResidue BCHKSSubstitutionVanish
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : Type*} [Field K]
local notation (priority := high) "X" => Polynomial.X

private theorem space_residue (m r : ℕ) (p : Polynomial K[X]) :
    (spatial m r p).natDegree≤p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_spatial,coeff_eq_zero_of_natDegree_lt hj,residue_zero]

private theorem degree_minorCoeff (m r s : ℕ) (a b : Polynomial K[X]) :
    (minorCoeff m r s a b).natDegree≤a.natDegree+b.natDegree := by
  unfold minorCoeff
  exact (natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add (space_residue m r a) (space_residue m s b)))
      (natDegree_mul_le.trans (Nat.add_le_add (space_residue m s a) (space_residue m r b))))

private theorem seed_mul (a b : Polynomial K[X]) (H : ℕ)
    (ha : ∀ j,(a.coeff j).natDegree≤H) (hb : ∀ j,(b.coeff j).natDegree≤H) (j : ℕ) :
    ((a*b).coeff j).natDegree≤2*H := by
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro l _
  exact natDegree_mul_le.trans (by have e := ha l.1; have f := hb l.2; omega)

private theorem seed_minorCoeff (m r s : ℕ) (a b : Polynomial K[X]) (H : ℕ)
    (ha : ∀ j,(a.coeff j).natDegree≤H) (hb : ∀ j,(b.coeff j).natDegree≤H) (j : ℕ) :
    ((minorCoeff m r s a b).coeff j).natDegree≤2*H := by
  have space (r : ℕ) (a : Polynomial K[X]) (h : ∀ i,(a.coeff i).natDegree≤H) :
      ∀ i,((spatial m r a).coeff i).natDegree≤H := by
    intro i
    rw [coeff_spatial]
    exact (residue_natDegree _ _ _).trans (h i)
  rw [minorCoeff,coeff_sub]
  exact (natDegree_sub_le _ _).trans
    (max_le (seed_mul _ _ H (space r a ha) (space s b hb) j) (seed_mul _ _ H (space s a ha) (space r b hb) j))

theorem minor_degree (m r s : ℕ) (h : BiPoly (Polynomial K)) :
    (minor m r s h).natDegree≤2 := by
  unfold minor quadratic
  apply (natDegree_add_le _ _).trans
  exact max_le (by simp) (natDegree_mul_le.trans (by simp))

theorem minor_seed (m r s : ℕ) (h : BiPoly (Polynomial K)) (H : ℕ)
    (cap : ∀ j i,((h.coeff j).coeff i).natDegree≤H) :
    ∀ j i,(((minor m r s h).coeff j).coeff i).natDegree≤2*H := by
  intro j i
  rcases eq_or_ne j 0 with rfl | h0
  · simpa [minor,quadratic] using seed_minorCoeff m r s (h.coeff 4) (h.coeff 0) H (cap 4) (cap 0) i
  rcases eq_or_ne j 2 with rfl | h2
  · simpa [minor,quadratic] using seed_minorCoeff m r s (h.coeff 4) (h.coeff 2) H (cap 4) (cap 2) i
  simp [minor,quadratic,coeff_C_of_ne_zero h0,h2]

private theorem eval_quadratic (b c : Polynomial K[X]) (z : K) (P : K[X]) :
    triEval (quadratic b c) z P=c.map (evalRingHom z)+b.map (evalRingHom z)*P^2 := by
  simp [quadratic,triEval,specializeZ]

theorem eval_cap (m r s w : ℕ) (h : BiPoly (Polynomial K)) (z : K) (P : K[X]) (hp : P.natDegree≤w) :
    (triEval (minor m r s h) z P).natDegree≤
      max ((h.coeff 4).natDegree+(h.coeff 0).natDegree) ((h.coeff 4).natDegree+(h.coeff 2).natDegree+2*w) := by
  rw [minor,eval_quadratic]
  apply (natDegree_add_le _ _).trans
  apply max_le_max
  · exact natDegree_map_le.trans (degree_minorCoeff _ _ _ _ _)
  · apply natDegree_mul_le.trans
    exact Nat.add_le_add (natDegree_map_le.trans (degree_minorCoeff _ _ _ _ _))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hp))

local notation "F" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem spatial_cap {u₀ u₁ : I→F} {q : ℕ} (f : B6402HardFactor.Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (r s : ℕ) (z : F) (P : F[X]) (hp : P.natDegree≤wY) :
    (triEval (minor (2*q) r s (f.F.coeff 1)) z P).natDegree≤2*f.WF-6*wY+2 := by
  have degree (j : ℕ) : ((f.F.coeff 1).coeff j).natDegree≤f.WF-(wY-1+j*wY) := by
    by_cases hx : (f.F.coeff 1).coeff j=0
    · simp [hx]
    have nz := leadingCoeff_ne_zero.mpr hx
    rw [←coeff_natDegree] at nz
    have h := (wdeg_le_iff wY f.WF f.F).mp f.fw.le 1 j _ nz
    omega
  apply (eval_cap (2*q) r s wY (f.F.coeff 1) z P hp).trans
  apply max_le
  · have h0 := degree 0; have h4 := degree 4
    change ((f.F.coeff 1).coeff 4).natDegree+((f.F.coeff 1).coeff 0).natDegree≤_
    have w : wY=1048575 := rfl
    omega
  · have h2 := degree 2; have h4 := degree 4
    change ((f.F.coeff 1).coeff 4).natDegree+((f.F.coeff 1).coeff 2).natDegree+2*wY≤_
    have w : wY=1048575 := rfl
    omega

end ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
