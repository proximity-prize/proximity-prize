import ProximityPrize.SubmissionLower.SmoothLift68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
namespace Algebra.FormallySmooth
/-
Copyright (c) 2022 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
-- Adapted from Mathlib/RingTheory/Smooth/Basic.lean with the lower benchmark import.
section OfEquiv

variable {R : Type*} [CommRing R]
variable {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

theorem of_equiv [FormallySmooth R A] (e : A ≃ₐ[R] B) : FormallySmooth R B :=
  (iff_split_surjection e.toAlgHom e.surjective).mpr
    ⟨(Ideal.Quotient.mkₐ _ _).comp e.symm, AlgHom.ext e.apply_symm_apply⟩
end OfEquiv
end Algebra.FormallySmooth
