import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from Mathlib/RingTheory/../../ArkLib/Data/CodingTheory/ListDecodability/AgreementRadius.lean
namespace Code

variable {ι : Type*} [Fintype ι] {A : Type*} [DecidableEq A]
theorem relHammingDist_le_one_sub_div_iff (hn : 0 < Fintype.card ι) {c y : ι → A} {x : ℝ} :
    (δᵣ(y, c) : ℝ) ≤ 1 - x / Fintype.card ι ↔ x ≤ agree c y := by
  rw [relHammingDist_coe, hammingDist_comm]
  have hsum : ((agree c y : ℕ) : ℝ) + (Δ₀(c, y) : ℕ) = Fintype.card ι := by
    exact_mod_cast agree_add_hammingDist
  have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  rw [div_le_iff₀ hnR, sub_mul, div_mul_cancel₀ _ hnR.ne', one_mul]
  constructor <;> intro h <;> linarith
end Code
