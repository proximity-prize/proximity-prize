import ProximityPrize.SubmissionLower.FieldLength68
import ProximityPrize.SubmissionLower.HigherDetect

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

namespace Koala6977.HigherDetect

open MvPolynomial
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}
local notation "R" => MvPolynomial (Fin n) K
variable {P : Ideal (MvPolynomial (Fin n) K)} [P.IsPrime]
  {a : Fin n → K} {F g x : MvPolynomial (Fin n) K} {r p : ℕ}

private theorem singular_dir_sym (a : Fin n → K) (hx : Sym P (r+1) x) :
    Sym P r (dir a x) := by
  unfold Sym dir
  simp only [MvPolynomial.smul_eq_C_mul, map_sum, map_mul]
  refine Ideal.sum_mem _ fun i _ => ?_
  exact Ideal.mul_mem_left _ _ (pderiv_sym i hx)

private theorem singular_dir_pow_mul (a : Fin n → K) (F g : R) (r : ℕ) :
    dir a (F ^ (r+1) * g) =
      F ^ r * (((r+1 : ℕ) : R) * dir a F * g + F * dir a g) := by
  simp only [dir, MvPolynomial.smul_eq_C_mul, pderiv_mul, pderiv_pow,
    Nat.add_sub_cancel, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

variable [CharP K p]

private theorem singular_remove_dir
    (hF : F ∈ P) (hd : dir a F ∉ P) (hp : r+1 < p)
    (h : ((r+1 : ℕ) : R) * dir a F * g + F * dir a g ∈ P) : g ∈ P := by
  have hne : ((r+1 : ℕ) : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact fun hdiv => (not_le_of_gt hp) (Nat.le_of_dvd (Nat.succ_pos _) hdiv)
  have hu : IsUnit ((r+1 : ℕ) : R) := by
    rw [← map_natCast (C : K →+* R)]
    exact (isUnit_iff_ne_zero.mpr hne).map C
  have hnot : ((r+1 : ℕ) : R) ∉ P :=
    fun hh => (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P hh hu)
  have hmul := P.sub_mem h (P.mul_mem_right (dir a g) hF)
  rw [add_sub_cancel_right] at hmul
  exact ((inferInstance : P.IsPrime).mem_or_mem hmul).resolve_left
    fun hbad => hd (((inferInstance : P.IsPrime).mem_or_mem hbad).resolve_left hnot)

/-- A factor with nonvanishing transverse derivative accounts for exactly one
unit of symbolic order per copy, for exponents strictly below the characteristic. -/
theorem singular_cancel_pow
    (hF : F ∈ P) (hd : dir a F ∉ P) (hp : r < p)
    (hx : Sym P (r+1) (F ^ r * g)) : g ∈ P := by
  induction r generalizing g with
  | zero =>
    rw [pow_zero, one_mul] at hx
    exact sym_one.mp hx
  | succ r ih =>
    have h := singular_dir_sym a hx
    rw [singular_dir_pow_mul] at h
    exact singular_remove_dir hF hd hp (ih (by omega) h)

/-- In the degree range where every polynomial in the prime has a common
factor, every symbolic order can be extracted as an ordinary power of it. -/
theorem singular_dvd_pow {D : ℕ}
    (hF : F ∈ P) (hd : dir a F ∉ P)
    (hall : ∀ y : R, y ∈ P → y.totalDegree ≤ D → F ∣ y)
    (hp : r < p) (hdeg : x.totalDegree ≤ D) (hx : Sym P r x) : F ^ r ∣ x := by
  by_cases h0 : x = 0
  · rw [h0]; exact dvd_zero _
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev : Sym P r x := Ideal.pow_le_pow_right (Nat.le_succ r) hx
    obtain ⟨g, hg⟩ := ih (by omega) hprev
    have hdg : g.totalDegree ≤ D := by
      have hdvd : g ∣ x := ⟨F ^ r, hg.trans (mul_comm _ _)⟩
      exact (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd h0).trans hdeg
    rw [hg] at hx ⊢
    have hmem := singular_cancel_pow hF hd (p := p) (by omega : r < p) hx
    rw [pow_succ]
    exact mul_dvd_mul_left _ (hall g hmem hdg)

/-- A single transverse direction suffices under the bounded-degree common
factor hypothesis. This proof uses no smoothness or residue-field lifting. -/
theorem detect_singular {D j : ℕ}
    (hF : F ∈ P) (hd : dir a F ∉ P)
    (hall : ∀ y : R, y ∈ P → y.totalDegree ≤ D → F ∣ y)
    (hp : j+1 < p) (hdeg : x.totalDegree ≤ D)
    (hx : Sym P (j+1) x) (hdir : Sym P (j+1) (dir a x)) :
    Sym P (j+2) x := by
  obtain ⟨g, hg⟩ := singular_dvd_pow hF hd hall hp hdeg hx
  rw [hg, singular_dir_pow_mul] at hdir
  have hgmem : g ∈ P :=
    singular_remove_dir hF hd hp (singular_cancel_pow hF hd (p := p) (by omega : j < p) hdir)
  rw [hg]
  refine sym_iff.mpr ⟨1, P.primeCompl.one_mem, ?_⟩
  rw [one_mul, show j + 2 = j + 1 + 1 from rfl, pow_succ P]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hF (j+1)) hgmem

end
end Koala6977.HigherDetect
