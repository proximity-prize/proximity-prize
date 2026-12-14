import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.R6966ProofPadeRank
set_option Elab.async false
namespace MvPolynomial
theorem unit_degree62 {σ R : Type*} [CommRing R] [IsDomain R]
    {f : MvPolynomial σ R} (h : IsUnit f) : IsUnit (f.coeff 0) ∧ f.totalDegree = 0 := by
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp h
  have hn := mul_ne_zero_iff.mp (hg.symm ▸ one_ne_zero : f * g ≠ 0)
  have he := congrArg totalDegree hg
  rw [totalDegree_mul_of_isDomain hn.1 hn.2, totalDegree_one] at he
  exact ⟨by rw [← constantCoeff_eq]; exact h.map constantCoeff, by omega⟩
end MvPolynomial
