import ProximityPrize.SubmissionLower.MoreFiber68
import ProximityPrize.SubmissionLower.RamIndex68
import ProximityPrize.SubmissionLower.Inertia68
import ProximityPrize.SubmissionLower.BaseLength68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
-- Adapted from Mathlib/RingTheory/RamificationInertia/Basic.lean with the lower benchmark import.
section

namespace Ideal

variable {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime] (S : Type*) [CommRing S] [Algebra R S]

open IsLocalRing Module OrderIso PrimeSpectrum in
theorem sum_ramification_inertia_eq_finrank_fiber
    [Module.Finite R S] [Fintype (p.primesOver S)] :
    ∑ q : p.primesOver S, q.1.ramificationIdx R * q.1.inertiaDeg R =
      finrank p.ResidueField (p.Fiber S) := by
  letI : IsArtinianRing (p.Fiber S) := isArtinian_of_tower p.ResidueField inferInstance
  let := Fintype.ofFinite (PrimeSpectrum (p.Fiber S))
  rw [IsArtinianRing.finrank_eq_sum_primeSpectrum, ← (primesOverOrderIsoFiber R S p).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  simp_rw [toEquiv_symm, coe_symm_toEquiv, coe_primesOverOrderIsoFiber_symm_apply]
  set r := q.1.comap Algebra.TensorProduct.includeRight
  let := Localization.AtPrime.algebraOfLiesOver p r
  rw [ramificationIdx_eq p r, inertiaDeg_eq p r]
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q.1
  let Sr := Localization.AtPrime r
  let κp := p.ResidueField
  let κr := r.ResidueField
  let A := Sr ⧸ p.map (algebraMap R Sr)
  have : Module.Finite κp Sq :=
    Module.Finite.of_surjective (Algebra.algHom κp (p.Fiber S) Sq).toLinearMap
      (IsArtinianRing.localization_surjective q.1.primeCompl Sq)
  letI : Algebra (R ⧸ p) κr := ((algebraMap (S ⧸ r) κr).comp (algebraMap (R ⧸ p) (S ⧸ r))).toAlgebra
  have : IsScalarTower (R ⧸ p) (S ⧸ r) κr := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (R ⧸ p) κp κr := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [IsScalarTower.algebraMap_apply (R ⧸ p) (S ⧸ r) κr]
    change algebraMap (S ⧸ r) κr (algebraMap R (S ⧸ r) x) = algebraMap κp κr (algebraMap (R ⧸ p) κp (algebraMap R (R ⧸ p) x))
    simp only [← IsScalarTower.algebraMap_apply]
  have : Module.Finite (R ⧸ p) (S ⧸ r) := Module.Finite.of_restrictScalars_finite R _ _
  have : Module.Finite κp κr :=
    Module.Finite.of_isLocalization (R ⧸ p) (S ⧸ r) (nonZeroDivisors (R ⧸ p))
  suffices length Sr A * finrank κp κr = finrank κp Sq by simpa using congr($(this).toNat)
  calc length Sr A * finrank κp κr = length Sr A * length κp κr := by rw [length_eq_finrank]
    _ = length Rp A := (length_restrictScalars Rp Sr A).symm
    _ = length Rp Sq := (Fiber.localizationAlgEquivQuotient p q.1).toLinearEquiv.length_eq.symm
    _ = length κp Sq := length_eq_of_surjective residue_surjective
    _ = finrank κp Sq := length_eq_finrank κp Sq

/-- Let `R` be an integral domain, let `S` be a finite flat `R`-algebra, and let `p` be a prime
ideal of `R`. Then the sum over all prime ideals `q` of `S` lying over `p` of the ramification
index of `q` times the inertia degree of `q` equals the rank of `S` as an `R`-module. -/
theorem sum_ramification_inertia_eq_finrank
    [IsDomain R] [Module.Finite R S] [Module.Free R S] [Fintype (p.primesOver S)] :
    ∑ q : p.primesOver S, q.1.ramificationIdx R * q.1.inertiaDeg R = Module.finrank R S := by
  rw [sum_ramification_inertia_eq_finrank_fiber]
  exact Module.finrank_baseChange ..
end Ideal
end
