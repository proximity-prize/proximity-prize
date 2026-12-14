import ProximityPrize.SubmissionLower.Etale68
import ProximityPrize.SubmissionLower.UnramBase68
import ProximityPrize.SubmissionLower.SmoothEquiv68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
namespace Algebra.FormallyEtale
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
/-
Copyright (c) 2022 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
-- Adapted from Mathlib/RingTheory/Etale/Basic.lean with the lower benchmark import.
theorem of_equiv [FormallyEtale R A] (e : A ≃ₐ[R] B) : FormallyEtale R B :=
  FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr
    ⟨FormallyUnramified.of_equiv e, FormallySmooth.of_equiv e⟩
end Algebra.FormallyEtale
