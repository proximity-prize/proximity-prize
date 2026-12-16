import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSFinite6407

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

section GlobalBridge

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK

theorem one_le_allowance_6436 {D : KerD45Data} (x : L) :
    orderOneCredit D x ≤ squarePolarAllowance D x := by
  unfold orderOneCredit squarePolarAllowance
  by_cases h : x ∈ orderOneSites D
  · obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
    have hki : D.k i = 1 := (Finset.mem_filter.mp hi).2
    rw [ite_eq_left h, ite_eq_left]
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hx⟩
  · rw [ite_eq_right h]
    split <;> decide

theorem extended_constant_zero_6436 (x : L) (P : K[X]) (d : P.natDegree=0) :
    ord x (ext (planeMap P))=0 := by
  rw [extended_polynomial_order]
  have h := (sum_rootMultiplicity_le_natDegree (W := P.map jK) {x}).trans natDegree_map_le
  rw [Finset.sum_singleton,d] at h
  omega

theorem joint_sites_6438 (J Y₂ : K[X]) (j : ℕ) (Jn : J ≠ 0) (Ys : Y₂.Separable)
    (unique : ∀ x y : L, (Y₂.map jK).eval x = 0 → (Y₂.map jK).eval y = 0 →
      (J.map jK).eval x = 0 → (J.map jK).eval y = 0 → x = y)
    (sites : Finset L) :
    (∑ x ∈ sites, if 0 < ord x (ext (planeMap (J ^ (2^j)))) then
      ord x (ext (planeMap Y₂)) else 0) ≤ (1:ℤ) := by
  let f (x : L) : ℤ := if 0 < ord x (ext (planeMap (J ^ (2^j)))) then
      ord x (ext (planeMap Y₂)) else 0
  change (∑ x ∈ sites, f x) ≤ 1
  have roots (x : L) (hx : f x ≠ 0) :
      (Y₂.map jK).eval x = 0 ∧ (J.map jK).eval x = 0 := by
    unfold f at hx
    rw [extended_polynomial_order,extended_polynomial_order] at hx
    split at hx
    · next pos =>
        have pos' : 0 < ((J ^ (2^j)).map jK).rootMultiplicity x := by omega
        have hr : (((J ^ (2^j)).map jK).eval x) = 0 :=
          (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr
            (pow_ne_zero _ Jn))).mp pos'
        rw [Polynomial.map_pow,eval_pow] at hr
        refine ⟨(rootMultiplicity_pos (Ys.map (f:=jK)).ne_zero).mp (by omega),?_⟩
        by_contra ne
        exact (pow_ne_zero _ ne) hr
    · contradiction
  by_cases h : ∃ x ∈ sites, f x ≠ 0
  · obtain ⟨x,hx,hn⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx]
    · unfold f
      rw [extended_polynomial_order,extended_polynomial_order]
      have yp := rootMultiplicity_le_one_of_separable (Ys.map (f:=jK)) x
      split <;> omega
    · intro y _ ne
      by_contra hy
      exact ne (unique y x (roots y hy).1 (roots x hn).1 (roots y hy).2 (roots x hn).2)
  · push Not at h
    rw [Finset.sum_eq_zero h]
    decide

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
