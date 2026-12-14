import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2020 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker, Devon Tuma, Artie Khovanov
-/
-- Adapted from Mathlib/Topology/Algebra/Order/Polynomial.lean with the lower benchmark import.
open Filter

open scoped Topology

namespace Polynomial

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {P Q : F[X]}

section PolynomialAtTop

variable (P) in
theorem tendsTo_atTop_div_nhds_leadingCoeff [TopologicalSpace F] [OrderTopology F] :
    Tendsto (fun x ↦ P.eval x / x ^ P.natDegree) atTop (𝓝 P.leadingCoeff) := by
  induction P using recOnHornerConst with
  | hC _ => simp
  | ha _ a _ hdeg _ ih =>
    convert ih.add ((tendsto_pow_neg_atTop hdeg.ne').const_mul a)
    · grind [eval_add, eval_C, zpow_neg, zpow_natCast]
    · simp_all [leadingCoeff_add_of_degree_lt' (degree_lt_degree _)]
  | hX _ _ ih =>
    convert ih.congr' _ using 2
    · simp
    · filter_upwards [eventually_ne_atTop 0]
      grind [eval_mul, eval_X,natDegree_mul_X, pow_succ]

theorem tendsTo_atTop_div_nhds_one [TopologicalSpace F] [OrderTopology F] (hP : P ≠ 0) :
    Tendsto (fun x ↦ P.eval x / (P.leadingCoeff * x ^ P.natDegree)) atTop (𝓝 1) := by
  convert (P.tendsTo_atTop_div_nhds_leadingCoeff.mul_const (1 / P.leadingCoeff)).congr' ?_
  · grind [leadingCoeff_eq_zero]
  · filter_upwards [eventually_ne_atTop 0]
    grind [leadingCoeff_eq_zero]

theorem tendsto_atTop_iff_leadingCoeff_nonneg :
    Tendsto P.eval atTop atTop ↔ 0 < P.degree ∧ 0 ≤ P.leadingCoeff := by
  let := Preorder.topology F
  have : OrderTopology F := ⟨rfl⟩
  rcases eq_or_ne P 0 with rfl | hP
  · simpa using tendsto_const_pure.not_tendsto (disjoint_pure_atTop 0)
  rw [tendsto_atTop_iff_of_tendsto_div_nhds_one (tendsTo_atTop_div_nhds_one hP),
    tendsto_const_mul_pow_atTop_iff]
  grind [natDegree_pos_iff_degree_pos, leadingCoeff_eq_zero]

theorem tendsto_atTop_of_leadingCoeff_nonneg (hdeg : 0 < P.degree) (hnng : 0 ≤ P.leadingCoeff) :
    Tendsto P.eval atTop atTop := tendsto_atTop_iff_leadingCoeff_nonneg.mpr ⟨hdeg, hnng⟩

theorem tendsto_atBot_iff_leadingCoeff_nonpos :
    Tendsto P.eval atTop atBot ↔ 0 < P.degree ∧ P.leadingCoeff ≤ 0 := by
  simp_rw [← tendsto_neg_atTop_iff, ← eval_neg, tendsto_atTop_iff_leadingCoeff_nonneg]
  simp

theorem tendsto_atBot_of_leadingCoeff_nonpos (hdeg : 0 < P.degree) (hnps : P.leadingCoeff ≤ 0) :
    Tendsto P.eval atTop atBot := tendsto_atBot_iff_leadingCoeff_nonpos.mpr ⟨hdeg, hnps⟩
end PolynomialAtTop
end Polynomial
