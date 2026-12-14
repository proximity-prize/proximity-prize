import ProximityPrize.SubmissionLower.Locus70
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2024 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
-- Adapted from Mathlib/RingTheory/RingHom/Unramified.lean with the lower benchmark import.
namespace RingHom

variable {R : Type*} {S : Type*} [CommRing R] [CommRing S]

/--
A ring homomorphism `R →+* A` is formally unramified if `Ω[A⁄R]` is trivial.
See `Algebra.FormallyUnramified`.
-/
def FormallyUnramified (f : R →+* S) : Prop :=
  letI := f.toAlgebra
  Algebra.FormallyUnramified R S

lemma formallyUnramified_algebraMap [Algebra R S] :
    (algebraMap R S).FormallyUnramified ↔ Algebra.FormallyUnramified R S := by
  rw [FormallyUnramified, toAlgebra_algebraMap]

namespace FormallyUnramified

lemma of_surjective {f : R →+* S} (hf : Function.Surjective f) : f.FormallyUnramified := by
  letI := f.toAlgebra
  exact Algebra.FormallyUnramified.of_surjective (Algebra.ofId R S) hf

lemma of_comp {T : Type*} [CommRing T] {f : R →+* S} {g : S →+* T}
    (h : (g.comp f).FormallyUnramified) :
    g.FormallyUnramified := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := (g.comp f).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified R T := h
  exact Algebra.FormallyUnramified.of_restrictScalars R _ _

lemma comp {T : Type*} [CommRing T] {f : R →+* S} {g : S →+* T} (hf : f.FormallyUnramified)
    (hg : g.FormallyUnramified) :
    (g.comp f).FormallyUnramified := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := (g.comp f).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified R S := hf
  have : Algebra.FormallyUnramified S T := hg
  exact Algebra.FormallyUnramified.comp R S T
end FormallyUnramified
end RingHom
