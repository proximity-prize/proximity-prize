-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart081
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import Mathlib.RingTheory.LocalRing.ResidueField.Instances

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A L : Type*} [CommRing A] [IsDomain A]
    [Field L] [Algebra A L] [IsFractionRing A L]
local notation "ι" => algebraMap A L
variable {P Q U V : L[X]} {c : L}
omit [IsDomain A] [IsFractionRing A L] in
theorem dominates.refl (A : Type*) [CommRing A] [Algebra A L] (P : L[X]) :
    dominates A P P := fun _ h => h
variable [NormalizedGCDMonoid A]
theorem dominates.mul (hp : dominates A P U) (hq : dominates A Q V) :
    dominates A (P*Q) (U*V) := by
  intro c h n
  rw [coeff_mul,mul_sum]
  apply Subring.sum_mem
  rintro ⟨i,j⟩ _
  rw [← mul_assoc]
  apply hq
  intro k
  rw [mul_right_comm]
  apply hp
  intro l
  rw [mul_right_comm,mul_assoc]
  exact split_product h l k
theorem dominates.list {ι' : Type*} {f g : ι' → L[X]} (s : Multiset ι')
    (h : ∀ i ∈ s, dominates A (f i) (g i)) :
    dominates A (s.map f).prod (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.map_zero,Multiset.map_zero,Multiset.prod_zero]; exact dominates.refl _ _
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons]
    exact (h i (Multiset.mem_cons_self ..)).mul
      (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)))
omit [IsDomain A] [IsFractionRing A L] [NormalizedGCDMonoid A] in
theorem triple {x y z r : L} {a b d : A} (he : r = x*ι a + y*ι b + z*ι d) :
    dominates A (C x + C y * X + C z * X^2)
      (C x + C y * X + C z * X^2 + C r * X^3) := by
  intro c h n
  rw [coeff_add,mul_add]
  apply Subring.add_mem _ (h n)
  rw [coeff_C_mul_X_pow]
  split
  · have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_mul_X,
      coeff_mul_X_zero, Nat.reduceEqDiff, ite_true, ite_false, zero_add,add_zero] at h0 h1 h2
    rw [he,mul_add,mul_add,←mul_assoc,←mul_assoc,←mul_assoc]
    exact Subring.add_mem _ (Subring.add_mem _
      (Subring.mul_mem _ h0 (RingHom.mem_range.mpr ⟨_,rfl⟩))
      (Subring.mul_mem _ h1 (RingHom.mem_range.mpr ⟨_,rfl⟩)))
      (Subring.mul_mem _ h2 (RingHom.mem_range.mpr ⟨_,rfl⟩))
  rw [mul_zero]
  exact Subring.zero_mem _
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
universe u
open IsLocalRing
variable {S L : Type u} [CommRing S] [IsDedekindDomain S]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra.EssFiniteType ℤ S]
theorem everywhere {x : L} {s t : S} (hs : s ≠ 0)
    (he : algebraMap S L t = algebraMap S L s * x)
    (loc : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
      [Algebra S A] [Algebra A L] [IsScalarTower S A L] [IsFractionRing A L]
      [Algebra.EssFiniteType ℤ A],
      residue A (algebraMap S A s) = 0 → x ∈ (algebraMap A L).range) :
    x ∈ (algebraMap S L).range := by
  change x ∈ Set.range (algebraMap S L)
  rw [← Algebra.mem_bot,← MaximalSpectrum.iInf_localization_eq_bot S L,Algebra.mem_iInf]
  intro v
  let A := Localization.subalgebra.ofField L _ v.asIdeal.primeCompl_le_nonZeroDivisors
  change x ∈ A
  by_cases hv : s ∈ v.asIdeal
  · have hp : v.asIdeal ≠ ⊥ := by
      intro hb
      rw [hb,Ideal.mem_bot] at hv
      exact hs hv
    have h1 : IsLocalization.AtPrime A v.asIdeal :=
      Localization.subalgebra.isLocalization_ofField _ _ _
    have h2 := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hp A
    have h3 : Algebra.EssFiniteType S A :=
      .of_isLocalization _ v.asIdeal.primeCompl
    have h4 : Algebra.EssFiniteType ℤ A := .comp _ S _
    have hm : residue A (algebraMap S A s) = 0 :=
      (residue_eq_zero_iff _).mpr
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff A v.asIdeal s).mpr hv)
    obtain ⟨y,rfl⟩ := RingHom.mem_range.mp (loc A hm)
    exact y.property
  · refine ⟨t,s,hv,?_⟩
    rw [he,mul_comm,inv_mul_cancel_left₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr hs
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
universe u
open IsLocalRing
variable {F K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra.EssFiniteType ℤ F[X]] {p : ℕ}
local notation "ρ" => algebraMap F[X] L
include K in
theorem return_base {s t : F[X]} (hs : s ≠ 0)
    (loc : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
      [Algebra F[X] A] [Algebra A L] [IsScalarTower F[X] A L] [IsFractionRing A L]
      [Algebra.EssFiniteType ℤ A],
      residue A (algebraMap F[X] A s) = 0 → ρ t / ρ s ∈ (algebraMap A L).range) :
    s ∣ t := by
  let S := integralClosure F[X] L
  let x := algebraMap F[X] K t / algebraMap F[X] K s
  have hsn := (map_ne_zero_iff ρ (inj_base K)).mpr hs
  have hv : algebraMap K L x = ρ t / ρ s := by
    rw [IsScalarTower.algebraMap_apply F[X] K L,
      IsScalarTower.algebraMap_apply F[X] K L]
    exact map_div₀ _ _ _
  have : IsDedekindDomain S := integralClosure.isDedekindDomain F[X] K L
  have : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension F[X] K L S
  have : Module.Finite F[X] S := IsIntegralClosure.finite F[X] K L S
  have : Algebra.EssFiniteType ℤ S := .comp _ F[X] _
  have hse : algebraMap F[X] S s ≠ 0 := by
    intro h
    rw [IsScalarTower.algebraMap_apply F[X] S L,h,map_zero] at hsn
    exact hsn rfl
  have hh : algebraMap S L (algebraMap F[X] S t) =
      algebraMap S L (algebraMap F[X] S s) * algebraMap K L x := by
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,hv,
      mul_div_cancel₀ _ hsn]
  have hi : algebraMap K L x ∈ S := by
    obtain ⟨y,hy⟩ := RingHom.mem_range.mp (everywhere hse hh (by
      intro A _ _ _ _ _ _ _ _ h
      letI : Algebra F[X] A := ((algebraMap S A).comp (algebraMap F[X] S)).toAlgebra
      have : IsScalarTower F[X] A L := by
        apply IsScalarTower.of_algebraMap_eq
        intro z
        rw [IsScalarTower.algebraMap_apply F[X] S L,IsScalarTower.algebraMap_apply S A L]
        rfl
      rw [hv]
      exact loc A h))
    rw [← hy]
    exact y.property
  have hx : IsIntegral F[X] x :=
    (isIntegral_algebraMap_iff (B:=L)).mp ((mem_integralClosure_iff _ _).mp hi)
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective F[X] K)).mpr hs
  refine ⟨b,IsFractionRing.injective F[X] K ?_⟩
  rw [map_mul,hb,mul_div_cancel₀ _ hn]
end Koala73.Polar
end
end
