import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.JetTotal68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Kai Zhe Zheng
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/JetDegree.lean
namespace PolynomialDifferential

noncomputable section

open Polynomial

variable {F : Type*} {d D : ℕ}
theorem jetDegree_le_total [CommSemiring F] (Q : DifferentialPolynomial F d)
    (j : Fin (d + 1)) : jetDegree Q j ≤ jetTotalDegree Q := by
  classical
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro u hu
  have htotal := (jetTotalDegree_le_iff Q _).mp le_rfl u hu
  rw [totalJetDegree_eq_sum] at htotal
  exact (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (u (some k)))
    (Finset.mem_univ j)).trans htotal
end
end PolynomialDifferential
