import ProximityPrize.SubmissionLower.DiffLoc70
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2024 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
-- Adapted from Mathlib/RingTheory/Etale/Kaehler.lean with the lower benchmark import.
variable (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

open TensorProduct
lemma KaehlerDifferential.span_range_map_derivation_of_isLocalization
    (M : Submonoid S) [IsLocalization M T] :
    Submodule.span T (Set.range <| map R R S T ∘ D R S) = ⊤ := by
  convert
    span_eq_top_of_isLocalizedModule T M (map R R S T) (v := Set.range <| D R S)
      (span_range_derivation R S)
  rw [← Set.range_comp, Function.comp_def]
