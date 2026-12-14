import ProximityPrize.SubmissionBinaryLower.TerminalCycleCut6438

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6422Locator B6438Cycle
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]
private theorem twist_coeff (h : K[X]) (i j : ℕ) :
    (h^(2^j)).coeff (i * 2^j) = (h.coeff i)^(2^j) := by
  have eq : h = ∑ n ∈ h.support, monomial n (h.coeff n) := h.sum_monomial_eq.symm
  conv_lhs => rw [eq, sum_pow_char_pow, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · rw [monomial_pow, coeff_monomial, Finsupp.single_eq_same]
  · intro n _ ni
    have ne : i * 2^j ≠ n * 2^j := fun z =>
      ni (Nat.eq_of_mul_eq_mul_right (by positivity) z.symm)
    rw [monomial_pow, coeff_monomial, Finsupp.single_eq_of_ne ne]
  · intro out
    rw [notMem_support_iff.mp out, monomial_zero_right, zero_pow (by positivity), coeff_zero]

private theorem below_frob (h : K[X]) (j i : ℕ)
    (hi : 0 < i) (hlt : i < 2^j) : (h^(2^j)).coeff i = 0 := by
  have eq : h = ∑ n ∈ h.support, monomial n (h.coeff n) := h.sum_monomial_eq.symm
  rw [eq, sum_pow_char_pow, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro n _
  have ne : n * 2^j ≠ i := by
    by_cases z : n=0
    · simpa [z] using hi.ne
    have := Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero z)
    omega
  rw [monomial_pow, coeff_monomial]
  simp [Ne.symm ne]

theorem split_shape (J Y₂ M : K[X]) (lin : ∀ i : ℕ, M.coeff i ≠ 0 → ∃ j : ℕ, i=2^j) (b γ : K)
    (gn : γ ≠ 0) (dy : Y₂.natDegree=1024)
    (src : M * C b = C γ * Y₂ + J^2048) : Shape J ∧ Shape Y₂ := by
  rw [show (2048:ℕ)=2^11 from rfl] at src
  constructor
  · intro i hi nz
    have c := congrArg (fun p : K[X] => p.coeff (i*2^11)) src
    rw [coeff_mul_C,coeff_add,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (show Y₂.natDegree < i*2^11 by omega),mul_zero,zero_add,
      twist_coeff] at c
    have ni : M.coeff (i*2^11) ≠ 0 := by
      intro z
      rw [z,zero_mul] at c
      exact pow_ne_zero _ nz c.symm
    obtain ⟨j,hj⟩ := lin _ ni
    have ge : 11 ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
      (by rw [← hj]; exact Nat.le_mul_of_pos_left _ hi)
    refine ⟨j-11, Nat.eq_of_mul_eq_mul_right (by decide : 0 < (2:ℕ)^11) ?_⟩
    rw [hj, ← pow_add, Nat.sub_add_cancel ge]
  · intro i hi nz
    have le := le_natDegree_of_ne_zero nz
    have c := congrArg (fun p : K[X] => p.coeff i) src
    rw [coeff_mul_C,coeff_add,coeff_C_mul,below_frob _ _ _ hi (by omega),add_zero] at c
    apply lin
    intro z
    rw [z, zero_mul] at c
    exact mul_ne_zero gn nz c.symm

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
