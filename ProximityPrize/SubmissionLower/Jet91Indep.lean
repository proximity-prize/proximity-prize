import ProximityPrize.SubmissionLower.Jet91Lattice

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

open MvPolynomial
variable {σ F : Type*} [Fintype σ] [DecidableEq σ] [Field F]

private theorem wt_one_coord (i : σ) (m : σ →₀ ℕ) :
    (Finsupp.weight (fun t => if t=i then (1:ℕ) else 0)) m = m i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

private theorem coord_proj (i : σ) {a : MvPolynomial σ F}
    (ha : ∀ m ∈ a.support, m i = 0) (k n : ℕ) (m : σ →₀ ℕ) :
    weightedHomogeneousComponent (fun t => if t=i then (1:ℕ) else 0) k
      (monomial m 1 * a^n) =
    if m i=k then monomial m 1 * a^n else 0 := by
  let w : σ → ℕ := fun t => if t=i then 1 else 0
  have hh : IsWeightedHomogeneous w a 0 := by
    intro x hx
    rw [wt_one_coord i x,ha _ (mem_support_iff.mpr hx)]
  have hm : IsWeightedHomogeneous w (monomial m 1 * a^n) (m i) := by
    simpa using (isWeightedHomogeneous_monomial w m (1:F) (wt_one_coord i m)).mul (hh.pow n)
  ext z
  rw [coeff_weightedHomogeneousComponent,wt_one_coord]
  by_cases hn : z ∈ (monomial m 1 * a^n).support
  · have he := hm (mem_support_iff.mp hn)
    rw [wt_one_coord i z] at he
    rw [he]
    split <;> simp
  · rw [MvPolynomial.mem_support_iff] at hn
    push Not at hn
    split <;> split <;> simp [hn]

theorem twisted_independent (i : σ) {a : MvPolynomial σ F} (hn : a ≠ 0)
    (ha : ∀ m ∈ a.support, m i = 0) (f : ℕ → ℕ) :
    LinearIndependent F (fun m : σ →₀ ℕ => monomial m 1 * a^(f (m i))) := by
  classical
  rw [linearIndependent_iff']
  intro s g he y hy
  let q := s.filter (fun m => m i=y i)
  have hyq : y ∈ q := Finset.mem_filter.mpr ⟨hy,rfl⟩
  let π := weightedHomogeneousComponent (fun t => if t=i then (1:ℕ) else 0) (y i)
    (R:=F)
  have hp := congrArg π he
  simp only [π,map_sum,map_smul,coord_proj i ha,map_zero] at hp
  have hsum : (∑ z ∈ q, monomial z (g z)) * a^(f (y i)) = 0 := by
    rw [Finset.sum_mul, ←hp, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro z _
    split
    · rename_i h
      rw [h,←smul_mul_assoc,smul_monomial,smul_eq_mul,mul_one]
    · rw [smul_zero]
  have hz := (mul_eq_zero.mp hsum).resolve_right (pow_ne_zero _ hn)
  have hc := congrArg (fun p : MvPolynomial σ F => p.coeff y) hz
  simp only [coeff_sum,coeff_monomial] at hc
  simpa [hyq] using hc

end Jet91
