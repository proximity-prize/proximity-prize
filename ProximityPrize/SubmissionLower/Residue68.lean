import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2025 Jingting Wang, Junyan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingting Wang, Junyan Xu, Andrew Yang
-/
-- Adapted from Mathlib/RingTheory/LocalRing/ResidueField/Fiber.lean with the lower benchmark import.
open Algebra TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime]

namespace Ideal
/-- The fiber of a prime `p` of `R` in an `R`-algebra `S`, defined to be `κ(p) ⊗ S`.

See `PrimeSpectrum.preimageHomeomorphFiber` for the homeomorphism between the spectrum of it
and the actual set-theoretic fiber of `PrimeSpectrum S → PrimeSpectrum R` at `p`. -/
abbrev Fiber (p : Ideal R) [p.IsPrime] (S : Type*) [AddCommGroup S] [Module R S] : Type _ :=
  p.ResidueField ⊗[R] S
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- `p.Fiber S` is isomorphic to the quotient `Sₚ ⧸ pSₚ`. -/
noncomputable def Fiber.algEquivQuotient :
    letI Rp := Localization p.primeCompl
    letI pRp := IsLocalRing.maximalIdeal Rp
    letI Sp := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
    letI pSp := pRp.map (algebraMap Rp Sp)
    p.Fiber S ≃ₐ[S] Sp ⧸ pSp :=
  (commRight R S p.ResidueField).symm.trans <| (tensorQuotientEquiv S _ S _).trans
    { __ := Ideal.quotientEquiv _ _ (Localization.tensorLeftAlgEquiv p.primeCompl S) (by
        rw [← Ideal.map_coe includeRight, Ideal.map_map]
        congr
        ext
        simp [Localization.tensorLeftAlgEquiv_apply_one_tmul p.primeCompl])
      commutes' := by simp }

/-- `p.Fiber S` is isomorphic to the quotient `Sₚ ⧸ pSₚ`. -/
noncomputable def Fiber.algEquivAux₁ :
    letI Sp := Localization (algebraMapSubmonoid S p.primeCompl)
    letI pS := p.map (algebraMap R S)
    letI : Algebra S (p.Fiber S) := rightAlgebra
    p.Fiber S ≃ₐ[S] Sp ⧸ pS.map (algebraMap S Sp) :=
  letI : Algebra S (p.Fiber S) := rightAlgebra
  (Fiber.algEquivQuotient p).trans <| quotientEquivAlgOfEq S <| by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, map_map, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq R S, ← map_map]
end Ideal
