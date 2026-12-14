import ProximityPrize.SubmissionLower.Base75
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
open scoped TensorProduct
namespace Algebra.FormallyEtale
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
/-
Copyright (c) 2022 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
-- Adapted from Mathlib/RingTheory/Etale/Basic.lean with the lower benchmark import.
instance [FormallyEtale R A] : FormallyEtale B (B ⊗[R] A) :=
  .of_formallyUnramified_and_formallySmooth
end Algebra.FormallyEtale
