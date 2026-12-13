import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6422Locator
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary B6401Params B6407ExteriorNative
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom

private def word (i : ℕ) : BF64 := BF64.ofBitVec (BitVec.ofNat 64 (2^i))

private theorem word_mod (i : ℕ) (small : i < 64) :
    BF64.toQuot (word i) = AdjoinRoot.mk BF64.basePoly (X^i) := by
  have unit := BinaryField.toPoly_one_shiftLeft (w := 64) i small
  rw [Nat.shiftLeft_eq, one_mul] at unit
  unfold BF64.toQuot BF64.toPolyBF64 word
  rw [BF64.toBitVec_ofBitVec]
  exact congrArg (AdjoinRoot.mk BF64.basePoly) unit

private theorem word_power (i : ℕ) (small : i < 64) : word 1 ^ i = word i := by
  apply BF64.toQuot_injective
  rw [BF64.toQuot_npow, word_mod _ small, word_mod 1 (by decide), pow_one, map_pow]

private theorem base_not_fixed (k : ℕ) (h : 0 < k) (lo : k ≤ 21) :
    word 1 ^ (2^k) ≠ word 1 := by
  intro eq
  let ι := AdjoinRoot.mk BF64.basePoly
  have gen : ι X ^ (2^k) = ι X := by
    have b := congrArg BF64.toQuot eq
    rw [BF64.toQuot_npow, word_mod 1 (by decide), pow_one] at b
    exact b
  have fixed (p : (ZMod 2)[X]) : ι p ^ (2^k) = ι p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, add_pow_char_pow _ _ 2 k, hp, hq]
    | monomial n c =>
      have zeroOrOne : c = 0 ∨ c = 1 := by
        have bound := c.val_lt
        have hv : c.val = 0 ∨ c.val = 1 := by omega
        have e := ZMod.natCast_zmod_val c
        rcases hv with hc|hc
        · left; simpa [hc] using e.symm
        · right; simpa [hc] using e.symm
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_pow, pow_right_comm (ι X), gen]
      rcases zeroOrOne with rfl|rfl <;> simp
  have allElements (a : BF64) : a ^ (2^k) = a := by
    apply BF64.toQuot_injective
    rw [BF64.toQuot_npow]
    exact fixed (BF64.toPolyBF64 a)
  let p : BF64[X] := X^(2^k) - X
  have two : 1 < 2^k := one_lt_pow₀ (by decide) h.ne'
  have pn : p ≠ 0 := X_pow_sub_X_ne_zero two
  have inside : (Finset.univ : Finset BF64) ⊆ p.roots.toFinset := by
    intro a _
    apply Multiset.mem_toFinset.mpr
    rw [mem_roots pn]
    simp [IsRoot, p, allElements]
  have cnt := (Finset.card_le_card inside).trans
    (p.roots.toFinset_card_le.trans (card_roots' p))
  rw [Finset.card_univ, BF64.card_bf64] at cnt
  have dp : p.natDegree = 2^k := natDegree_X_pow_sub_X two
  rw [dp] at cnt
  exact (Nat.not_lt_of_ge cnt) (Nat.pow_lt_pow_right (by decide) (by omega))

private noncomputable def alpha : K := algebraMap BF64 K (word 1)

private theorem alpha_root (i : ℕ) (small : i ≤ 20) : Ndom.eval (alpha ^ i) = 0 := by
  have h : 2^i < 2^21 := Nat.pow_lt_pow_right (by decide) (by omega)
  have ha : alpha ^ i = BinaryIRSProfile.domain ⟨2^i,h⟩ := by
    unfold alpha
    rw [← map_pow, word_power i (by omega)]
    rfl
  rw [ha]
  exact locator_root _

private theorem alpha_top (i : ℕ) (h : i < 21) : alpha^(2^21) ≠ alpha^(2^i) := by
  intro eq
  have cancel (j : ℕ) (u v : K) (e : u^(2^j) = v^(2^j)) : u=v := by
    induction j with
    | zero => simpa using e
    | succ j ih =>
      rw [pow_succ, pow_mul, pow_mul] at e
      exact ih (frobenius_inj K 2 e)
  have r : (alpha ^ (2^(21-i))) ^ (2^i) = alpha ^ (2^i) := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h.le, eq]
  have u := cancel i _ _ r
  unfold alpha at u
  rw [← map_pow] at u
  exact base_not_fixed (21-i) (by omega) (by omega) ((algebraMap BF64 K).injective u)

private theorem linear_moments (p : K[X]) (z : K) (n i : ℕ)
    (lin : IsLinearized p) (degree : p.natDegree = 2^n) (root : p.eval (z^i) = 0) :
    ∑ j ∈ Finset.range (n+1), p.coeff (2^j) * (z ^ (2^j)) ^ i = 0 := by
  classical
  have pm : StrictMono (fun j : ℕ => (2:ℕ)^j) :=
    fun _ _ hh => Nat.pow_lt_pow_right (by decide) hh
  have incl : p.support ⊆ (Finset.range (n+1)).image (fun j : ℕ => (2:ℕ)^j) := by
    intro u hn
    have nz := mem_support_iff.mp hn
    obtain ⟨j, rfl⟩ := lin u nz
    have jle := le_natDegree_of_ne_zero nz
    rw [degree] at jle
    have hj : j < n+1 := Nat.lt_succ_of_le (pm.le_iff_le.mp jle)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  rw [eval_eq_sum] at root
  unfold Polynomial.sum at root
  rw [Finset.sum_subset incl, Finset.sum_image pm.injective.injOn] at root
  · simpa only [pow_right_comm z i] using root
  · intro n _ no
    simp only [notMem_support_iff.mp no, zero_mul]

private theorem locator_weighted (f : K[X]) (z : K) (lin : IsLinearized f)
    (deg : f.natDegree = 2^21) (hroot : ∀ i : ℕ, i ≤ 20 → f.eval (z^i) = 0) (p : K[X]) (hp : p.natDegree ≤ 20) :
    ∑ j ∈ Finset.range (21+1), f.coeff (2^j) * p.eval (z^(2^j)) = 0 := by
  simp only [eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  have small : i ≤ 20 := by have := Finset.mem_range.mp hi; omega
  have e := congrArg (fun z => p.coeff i * z) (linear_moments f z 21 i lin deg (hroot i small))
  simp only [Finset.mul_sum, mul_zero] at e
  rw [← e]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem spectrum (f : K[X]) (z : K) (lin : IsLinearized f)
    (deg : f.natDegree = 2^21) (hroot : ∀ i : ℕ, i ≤ 20 → f.eval (z^i) = 0)
    (htop : ∀ i : ℕ, i < 21 → z^(2^21) ≠ z^(2^i)) (j : ℕ) (hj : j ≤ 21) : f.coeff (2^j) ≠ 0 := by
  classical
  have top : f.coeff (2^21) ≠ 0 := by
    have n : f ≠ 0 := by
      intro hn
      have := deg
      rw [hn, natDegree_zero] at this
      omega
    rw [show (2:ℕ)^21=f.natDegree from deg.symm]
    exact leadingCoeff_ne_zero.mpr n
  by_cases eq : j = 21
  · exact eq ▸ top
  have mem : j ∈ Finset.range 21 := Finset.mem_range.mpr (by omega)
  intro missing
  let s := (Finset.range 21).erase j
  let q (k : ℕ) : K[X] := X - C (z^(2^k))
  let p := ∏ k ∈ s, q k
  have hp : p.natDegree ≤ 20 := by
    refine (natDegree_prod_le s q).trans ?_
    simp only [q, natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, s,
      Finset.card_erase_of_mem mem, Finset.card_range]
    decide
  have wt := locator_weighted f z lin deg hroot p hp
  rw [Finset.sum_eq_single_of_mem 21 (by decide)] at wt
  · apply (mul_ne_zero top _) wt
    unfold p
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have kh := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    simpa [q] using sub_ne_zero.mpr (htop k kh)
  · intro k hk kt
    by_cases ej : k = j
    · rw [ej, missing, zero_mul]
    have m : k ∈ s := Finset.mem_erase.mpr ⟨ej, Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hk
      omega)⟩
    have val : p.eval (z^(2^k)) = 0 := by
      unfold p
      rw [eval_prod]
      exact Finset.prod_eq_zero m (by simp [q])
    rw [val, mul_zero]

def allCoeffs (f : K[X]) : Prop := ∀ j : ℕ, j ≤ 21 → f.coeff (2^j) ≠ 0
private theorem fullSpectrum (f : K[X]) (lin : IsLinearized f) (d : f.natDegree = 2^21)
    (r : ∀ i : ℕ, i ≤ 20 → f.eval (alpha^i) = 0) : allCoeffs f :=
  spectrum f alpha lin d r alpha_top
theorem locator_coeff_ne : allCoeffs Ndom :=
  fullSpectrum Ndom (Eq.mp (congrArg IsLinearized subDomPoly_21)
    (subDomPoly_linearized_and_coeff1 21 le_rfl).1) locator_degree alpha_root
end ProximityPrize.SubmissionBinaryLower.B6422Locator
