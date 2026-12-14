import ProximityPrize.SubmissionLower.ValClosure68
import ProximityPrize.SubmissionLower.ValIntegral68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2024 Andrew Yang, Yaël Dillies, Javier López-Contreras, Daniel Funck, Junyan Xu.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang, Yaël Dillies, Javier López-Contreras, Daniel Funck, Junyan Xu
-/
-- Adapted from Mathlib/RingTheory/Valuation/LocalSubring.lean with the lower benchmark import.
open IsLocalRing Algebra

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K]

instance (V : ValuationSubring K) : IsIntegrallyClosed V.toSubring := by
  rw [← V.integer_valuation]; infer_instance

instance (V : ValuationSubring K) : IsIntegrallyClosed V :=
  inferInstanceAs (IsIntegrallyClosed V.toSubring)
