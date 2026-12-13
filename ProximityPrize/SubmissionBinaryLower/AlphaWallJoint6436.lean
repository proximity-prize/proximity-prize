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

theorem joint_sites_6436 (J Y₂ : K[X]) (j : ℕ) (Jn : J ≠ 0) (Ys : Y₂.Separable)
    (cut : ∃ c : K, J - C c * Y₂ ≠ 0 ∧ (J - C c * Y₂).natDegree ≤ 512)
    (sites : Finset L) :
    (∑ x ∈ sites, if 0 < ord x (ext (planeMap (J ^ (2^j)))) then
      ord x (ext (planeMap Y₂)) else 0) ≤ (512:ℤ) := by
  obtain ⟨c,hn,hd⟩ := cut
  let U := (J - C c * Y₂).map jK
  have um : U ≠ 0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr hn
  apply le_trans (b := ∑ x ∈ sites, ((U.rootMultiplicity x):ℤ))
  · apply Finset.sum_le_sum
    intro x _
    rw [extended_polynomial_order,extended_polynomial_order]
    split
    · next pos =>
        have pos' : 0 < ((J ^ (2^j)).map jK).rootMultiplicity x := by omega
        have hr : (((J ^ (2^j)).map jK).eval x) = 0 :=
          (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr
            (pow_ne_zero _ Jn))).mp pos'
        rw [Polynomial.map_pow,eval_pow] at hr
        have jz : (J.map jK).eval x = 0 := by
          by_contra ne
          exact (pow_ne_zero _ ne) hr
        by_cases hy : 0 < (Y₂.map jK).rootMultiplicity x
        · have yz : (Y₂.map jK).eval x = 0 :=
            (rootMultiplicity_pos (Ys.map (f:=jK)).ne_zero).mp hy
          have uz : U.eval x = 0 := by
            simp only [U,Polynomial.map_sub,Polynomial.map_mul,eval_sub,eval_mul,jz,yz,
              mul_zero,sub_zero]
          have up := (rootMultiplicity_pos um).mpr (show U.IsRoot x from uz)
          have yp := rootMultiplicity_le_one_of_separable (Ys.map (f:=jK)) x
          omega
        omega
    · omega
  · exact_mod_cast (sum_rootMultiplicity_le_natDegree (W := U) sites).trans
      (natDegree_map_le.trans hd)

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
