import ProximityPrize.SubmissionLower.RamIndex68
import ProximityPrize.SubmissionLower.BaseLength68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
-- Adapted from Mathlib/RingTheory/RamificationInertia/Ramification.lean with the lower benchmark import.
namespace Ideal

section

variable {S : Type*} [CommRing S] (q : Ideal S) (R : Type*) [CommRing R] [Algebra R S]

theorem ramificationIdx_of_not_isPrime (hq : ¬ q.IsPrime) : q.ramificationIdx R = 0 :=
  dite_eq_right hq
end

section

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  (p : Ideal R) (q : Ideal S) (r : Ideal T)
namespace IsDedekindDomain

open UniqueFactorizationMonoid IsLocalization.AtPrime

theorem ramificationIdx_eq_of_map_eq_pow [q.LiesOver p] [q.IsPrime] (e : ℕ)
    [IsDomain (Localization.AtPrime q)] [IsDiscreteValuationRing (Localization.AtPrime q)]
    (hpS : p.map (algebraMap R (Localization.AtPrime q)) = IsLocalRing.maximalIdeal _ ^ e) :
    q.ramificationIdx R = e := by
  rw [ramificationIdx_eq p q, hpS, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
    ENat.toNat_natCast]

theorem ramificationIdx_eq_normalizedFactors_count [IsDedekindDomain S]
    [q.LiesOver p] (hp0 : p.map (algebraMap R S) ≠ ⊥) :
    q.ramificationIdx R = (normalizedFactors (p.map (algebraMap R S))).count q := by
  by_cases hq : q.IsPrime; swap
  · rw [ramificationIdx_of_not_isPrime q R hq, eq_comm, Multiset.count_eq_zero]
    contrapose hq
    exact isPrime_of_prime (prime_of_normalized_factor q hq)
  have hq0 : q ≠ ⊥ := ne_bot_of_le_ne_bot hp0 (map_le_of_le_comap (q.over_def p).le)
  have : q.IsMaximal := hq.isMaximal hq0
  obtain ⟨I, hqI, h⟩ := Ideal.eq_prime_pow_mul_coprime hp0 q
  replace hqI : ¬ I ≤ q := by
    contrapose! hqI
    rw [sup_of_le_left hqI]
    exact hq.ne_top
  have := isDiscreteValuationRing_of_dedekind_domain S hq0 (Localization.AtPrime q)
  apply ramificationIdx_eq_of_map_eq_pow p q
  conv_lhs => rw [IsScalarTower.algebraMap_eq R S, ← map_map, h, Ideal.map_mul, Ideal.map_pow,]
  rw [map_eq_maximalIdeal, map_eq_top_of_not_le (Localization.AtPrime q) hqI, mul_top]
open UniqueFactorizationMonoid in
theorem ramificationIdx_eq_multiplicity [IsDedekindDomain S]
    [q.IsPrime] [q.LiesOver p] (hp : p.map (algebraMap R S) ≠ ⊥) :
    q.ramificationIdx R = multiplicity q (p.map (algebraMap R S)) := by
  have hq : q ≠ ⊥ := ne_bot_of_le_ne_bot hp (map_le_of_le_comap (q.over_def p).le)
  rw [ramificationIdx_eq_normalizedFactors_count p q hp,
    multiplicity_eq_of_emultiplicity_eq_some (emultiplicity_eq_count_normalizedFactors
      (prime_of_isPrime hq inferInstance).irreducible hp), normalize_eq]

end IsDedekindDomain
end
end Ideal
