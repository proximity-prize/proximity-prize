import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2024 Riccardo Brasca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang, Riccardo Brasca
-/
-- Adapted from Mathlib/RingTheory/LocalRing/Quotient.lean for lower-only imports.
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R] [Module.Finite R S]

namespace IsLocalRing
lemma exists_maximalIdeal_pow_le_of_isArtinianRing_quotient
    (I : Ideal R) [IsArtinianRing (R ⧸ I)] : ∃ n, maximalIdeal R ^ n ≤ I := by
  by_cases hI : I = ⊤
  · simp [hI]
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson (R ⧸ I)
  have : (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [sup_eq_left.mpr (le_maximalIdeal hI)]
  rw [ringJacobson_eq_maximalIdeal, ← this, ← Ideal.map_pow, Ideal.zero_eq_bot,
    Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at hn
  exact ⟨n, hn⟩
end IsLocalRing

section
namespace K1_13_6_1_3_2
noncomputable section
open IsLocalRing
private theorem dim_le_two {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {f q : A} (hf : f ∈ maximalIdeal A) (hq : q ∈ maximalIdeal A)
    (hlen : Order.coheight (Ideal.span ({f, q} : Set A)) ≠ ⊤) :
    ringKrullDim A ≤ 2 := by
  let J : Ideal A := Ideal.span {f, q}
  have hJ : J ≤ maximalIdeal A :=
    Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨hf, Set.singleton_subset_iff.mpr hq⟩)
  have hfin : IsFiniteLength A (A ⧸ J) :=
    Module.length_ne_top_iff.mp (by simpa only [Module.length_quotient] using hlen)
  have : IsArtinianRing (A ⧸ J) :=
    isArtinian_of_tower A (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_le_of_isArtinianRing_quotient J
  have hmin : J.IsMinimalPrime (maximalIdeal A) := by
    refine ⟨⟨inferInstance, hJ⟩, ?_⟩
    intro p hp hp'
    have := hp.1
    exact Ideal.IsPrime.le_of_pow_le (hn.trans hp.2)
  have hcard : ({f, q} : Set A).ncard ≤ 2 := by
    classical
    simpa using (Set.ncard_insert_le f ({q} : Set A))
  have hh := (Ideal.height_le_ncard_of_mem_minimalPrimes_span (by simp) hmin).trans
    (show (({f, q} : Set A).ncard : ℕ∞) ≤ 2 by exact_mod_cast hcard)
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr hh
private theorem span_with {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {x : V} (hx : x ≠ 0) (hdim : Module.finrank k V ≤ 2) :
    ∃ y : V, Submodule.span k ({x, y} : Set V) = ⊤ := by
  let U := Submodule.span k ({x} : Set V)
  have hU : Module.finrank k U = 1 := finrank_span_singleton hx
  have hd := U.finrank_quotient_add_finrank
  rw [hU] at hd
  obtain ⟨y', hy'⟩ := finrank_le_one_iff.mp (show Module.finrank k (V ⧸ U) ≤ 1 by omega)
  obtain ⟨y, rfl⟩ := U.mkQ_surjective y'
  refine ⟨y, eq_top_iff.mpr fun z _ => ?_⟩
  obtain ⟨c, hc⟩ := hy' (U.mkQ z)
  have hz : z - c • y ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul, hc, sub_self]
  have hy : c • y ∈ Submodule.span k ({x, y} : Set V) :=
    Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  exact (Submodule.sub_mem_iff_left _ hy).mp
    ((Submodule.span_mono (by simp : ({x} : Set V) ⊆ {x, y})) hz)
private theorem maximalIdeal_span_pair {A : Type*} [CommRing A] [IsRegularLocalRing A]
    {f : A} (hf : f ∈ maximalIdeal A) (hf2 : f ∉ maximalIdeal A ^ 2)
    (hdim : ringKrullDim A ≤ 2) :
    ∃ t : A, maximalIdeal A = Ideal.span {f, t} := by
  let m := maximalIdeal A
  let f' : m := ⟨f, hf⟩
  have hf' : m.toCotangent f' ≠ 0 := by
    rwa [ne_eq, Ideal.toCotangent_eq_zero]
  have hd := (IsRegularLocalRing.iff_finrank_cotangentSpace A).mp ‹_›
  have hd' : Module.finrank (ResidueField A) (CotangentSpace A) ≤ 2 := by
    exact_mod_cast hd ▸ hdim
  obtain ⟨y, hy⟩ := span_with hf' hd'
  obtain ⟨t, rfl⟩ := m.toCotangent_surjective y
  have hs : Submodule.span A ({f', t} : Set m) = ⊤ :=
    CotangentSpace.span_image_eq_top_iff.mp (by simpa only [Set.image_insert_eq, Set.image_singleton] using hy)
  have hm := congrArg (Submodule.map m.subtype) hs
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
    Set.image_insert_eq, Set.image_singleton] at hm
  exact ⟨t, hm.symm⟩
theorem local_order {A : Type*} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [UniqueFactorizationMonoid A] {f q : A} {v : ℕ}
    (hf : f ∈ maximalIdeal A) (hq : q ∈ maximalIdeal A)
    (hf2 : f ∉ maximalIdeal A ^ 2) (hqf : q ∉ Ideal.span {f})
    (hlen : Order.coheight (Ideal.span ({f, q} : Set A)) = (v : ℕ∞)) :
    ∃ t u : A, maximalIdeal A = Ideal.span {f, t} ∧ IsUnit u ∧
      q - u * t ^ v ∈ Ideal.span {f} := by
  let I : Ideal A := Ideal.span {f}
  let B := A ⧸ I
  let π : A →+* B := Ideal.Quotient.mk I
  have hf0 : f ≠ 0 := by
    intro e
    exact hf2 (e.symm ▸ (maximalIdeal A ^ 2).zero_mem)
  have hirr : Irreducible f := by
    refine ⟨hf, fun a b e => ?_⟩
    by_contra! h
    apply hf2
    rw [e, pow_two]
    exact Ideal.mul_mem_mul h.1 h.2
  have : I.IsPrime := (Ideal.span_singleton_prime hf0).mpr (irreducible_iff_prime.mp hirr)
  have hdim := dim_le_two hf hq (hlen.trans_ne (by simp))
  obtain ⟨t, ht⟩ := maximalIdeal_span_pair hf hf2 hdim
  have : IsLocalRing B := .of_surjective' π Ideal.Quotient.mk_surjective
  have : IsLocalHom π := .of_surjective π Ideal.Quotient.mk_surjective
  have hmax : maximalIdeal B = Ideal.span {π t} := by
    rw [← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective, ht,
      Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    have hf' : π f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
    simp [hf']
  have hq0 : π q ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hqf
  have hqB : π q ∈ maximalIdeal B := map_nonunit π q hq
  have hB : ¬ IsField B := by
    rw [isField_iff_maximalIdeal_eq]
    exact fun H => hq0 (Ideal.mem_bot.mp (H ▸ hqB))
  have hprincipal : (maximalIdeal B).IsPrincipal := ⟨⟨π t, hmax⟩⟩
  have : IsDiscreteValuationRing B :=
    ((IsDiscreteValuationRing.TFAE B hB).out 5 1).mp hprincipal
  have hti := (IsDiscreteValuationRing.irreducible_iff_uniformizer (π t)).mpr hmax
  obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hq0 hti
  have hI : I ≤ Ideal.span ({f, q} : Set A) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _)))
  have hcomap : (Ideal.span ({π q} : Set B)).comap π = Ideal.span ({f, q} : Set A) := by
    have h := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective
      (Ideal.span ({f, q} : Set A))
    rwa [Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      show π f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f),
      Ideal.span_pair_comm (x := (0 : B)), Ideal.span_pair_zero,
      ← RingHom.ker_eq_comap_bot, show RingHom.ker π = I from Ideal.mk_ker, sup_of_le_left hI] at h
  have hn : Order.coheight (Ideal.span ({π q} : Set B)) = (n : ℕ∞) := by
    rw [hw, Ideal.span_singleton_mul_left_unit w.isUnit, ← Ideal.span_singleton_pow, ← hmax]
    exact IsDiscreteValuationRing.coheight_pow_maximalIdeal B n
  have hvn : v = n := by
    have h := Ideal.coheight_comap_of_surjective π Ideal.Quotient.mk_surjective
      (Ideal.span ({π q} : Set B))
    rw [hcomap, hlen, hn] at h
    exact_mod_cast h
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (w : B)
  have hu' : π u = (w : B) := hu
  refine ⟨t, u, ht, isUnit_of_map_unit π u (hu'.symm ▸ w.isUnit), ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (q - u * t ^ v) = 0
  rw [map_sub, map_mul, map_pow, hu', hvn, ← hw, sub_self]
end
end K1_13_6_1_3_2
end
