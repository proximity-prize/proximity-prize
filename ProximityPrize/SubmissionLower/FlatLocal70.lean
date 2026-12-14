import ProximityPrize.SubmissionLower.FlatMap70
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2024 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
-- Adapted from Mathlib/RingTheory/RingHom/Flat.lean with the lower benchmark import.
namespace RingHom.Flat

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
lemma localRingHom {f : R →+* S} (hf : f.Flat)
    (P : Ideal S) [P.IsPrime] (Q : Ideal R) [Q.IsPrime] (hQP : Q = Ideal.comap f P) :
    (Localization.localRingHom Q P f hQP).Flat := by
  subst hQP
  letI := f.toAlgebra
  have : Module.Flat R S := hf
  letI := (Localization.localRingHom (Ideal.comap f P) P f rfl).toAlgebra
  have : IsScalarTower R (Localization.AtPrime (Ideal.comap f P)) (Localization.AtPrime P) :=
    .of_algebraMap_eq fun x ↦ (Localization.localRingHom_to_map _ _ _ rfl x).symm
  rw [RingHom.Flat, Module.flat_iff_of_isLocalization
    (S := (Localization.AtPrime (Ideal.comap f P))) (p := (Ideal.comap f P).primeCompl)]
  exact Module.Flat.trans R S (Localization.AtPrime P)
end RingHom.Flat
