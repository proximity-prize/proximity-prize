-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart072
import Mathlib.RingTheory.Etale.Field
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.Ring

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
open TrivSqZeroExt
variable {S E : Type*} [CommRing S] [CommRing E] [Algebra S E]
local notation "φ" => algebraMap S E
variable (E) in
def pairHom (d : Derivation ℤ S S) : S →+* TrivSqZeroExt E E where
  toFun x := (φ x, φ (d x))
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one φ
    change φ (d 1) = 0
    rw [d.map_one_eq_zero,map_zero]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul φ x y
    rw [snd_mul]
    simp only [snd_mk,fst_mk,d.leibniz,smul_eq_mul,map_add,map_mul,
      MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
    rw [mul_comm (φ y)]
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact map_zero φ
    change φ (d 0) = 0
    rw [map_zero,map_zero]
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add φ x y
    change φ (d (x+y)) = φ (d x) + φ (d y)
    rw [map_add,map_add]
def takeSnd (f : E →+* TrivSqZeroExt E E) (h : ∀ x, (f x).fst = x) :
    Derivation ℤ E E :=
  Derivation.mk' ((sndHom E E).toAddMonoidHom.comp f.toAddMonoidHom).toIntLinearMap
    (fun x y => by
      change (f (x*y)).snd = x • (f y).snd + y • (f x).snd
      rw [map_mul,snd_mul,h,h,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,
        smul_eq_mul,smul_eq_mul,mul_comm _ y])
variable (E) in
theorem prolong [Algebra.FormallySmooth S E] (d : Derivation ℤ S S) :
    ∃ D : Derivation ℤ E E, ∀ x, D (φ x) = φ (d x) := by
  letI : Algebra S (TrivSqZeroExt E E) := (pairHom E d).toAlgebra
  let g : TrivSqZeroExt E E →ₐ[S] E := {
    toRingHom := (fstHom E E E).toRingHom
    commutes' := fun _ => rfl
  }
  have hg : Function.Surjective g := fst_surjective
  have hh : IsNilpotent (RingHom.ker g) := ⟨2,kerIdeal_sq E E⟩
  let h := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id S E) g hg hh
  have he (x : E) : (h x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id S E) g hg hh x
  refine ⟨takeSnd h.toRingHom he,fun x => ?_⟩
  change (h (φ x)).snd = _
  rw [h.commutes]
  rfl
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
open IsLocalRing IsDiscreteValuationRing
variable {A F L : Type*} [Field F] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra F A] [Field L] [Algebra A L] [IsFractionRing A L]
variable {π₀ : A}
theorem residue_dvd (hπ : Irreducible π₀) (x : A) :
    residue A x = 0 ↔ π₀ ∣ x := by
  rw [residue_eq_zero_iff,(irreducible_iff_uniformizer π₀).mp hπ,
    Ideal.mem_span_singleton]
def residueSimple (F A : Type*) [Field F] [CommRing A] [Algebra F A] :=
  ∀ x : A, ∃ p : F[X], ¬ IsUnit (aeval x p) ∧ IsUnit (aeval x (derivative p))
theorem simple_of_sep [Algebra F (ResidueField A)] [IsScalarTower F A (ResidueField A)]
    [Algebra.IsSeparable F (ResidueField A)] :
    residueSimple F A := by
  intro x
  let ρ := IsScalarTower.toAlgHom F A (ResidueField A)
  have he : (ρ : A → ResidueField A) = residue A := rfl
  let p := minpoly F (ρ x)
  have hz : aeval (ρ x) p = 0 := minpoly.aeval _ _
  have hp : p.Separable := Algebra.IsSeparable.isSeparable _ _
  have hh := hp.aeval_derivative_ne_zero hz
  rw [aeval_algHom_apply,he] at hz hh
  exact ⟨p,fun hu => ((residue_ne_zero_iff_isUnit _).mpr hu) hz,
    (residue_ne_zero_iff_isUnit _).mp hh⟩
theorem res_poly (d : A → ResidueField A)
    (hadd : ∀ a b, d (a + b) = d a + d b)
    (hmul : ∀ a b, d (a*b) = residue A a * d b + residue A b * d a)
    (hc : ∀ c, d (algebraMap F A c) = 0) (x : A) (p : F[X]) :
    d (aeval x p) = residue A (aeval x (derivative p)) * d x := by
  induction p using Polynomial.induction_on with
  | C c => rw [aeval_C, hc, derivative_C, map_zero, map_zero, zero_mul]
  | add p q hp hq => rw [map_add, hadd, hp, hq, map_add, map_add, map_add, add_mul]
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,derivative_mul, derivative_X,map_mul,hmul,ih]
    simp only [map_add,map_mul,aeval_X,map_one]
    ring
theorem residue_vanish (hs : residueSimple F A) (hπ : Irreducible π₀)
    (d : A → ResidueField A)
    (hadd : ∀ a b, d (a + b) = d a + d b)
    (hmul : ∀ a b, d (a*b) = residue A a * d b + residue A b * d a)
    (hc : ∀ c, d (algebraMap F A c) = 0) (ht : d π₀ = 0) (x : A) : d x = 0 := by
  obtain ⟨p,hp,hu⟩ := hs x
  obtain ⟨b,hb⟩ := (residue_dvd hπ _).mp (not_not.mp (mt (residue_ne_zero_iff_isUnit _).mp hp))
  have he := res_poly d hadd hmul hc x p
  rw [hb,hmul,ht,(residue_dvd hπ _).mpr (dvd_refl _),mul_zero,zero_mul,add_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left ((residue_ne_zero_iff_isUnit _).mpr hu)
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
open IsLocalRing IsDiscreteValuationRing
variable {A F L : Type*} [Field F] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra F A] [Field L] [Algebra A L] [IsFractionRing A L]
variable {π₀ : A}
local notation "ι" => algebraMap A L
local notation "ι₀" => algebraMap F A
variable {D R : Derivation ℤ L L} {a : A}
def clears (D : Derivation ℤ L L) (a : A) : Prop :=
  ∀ x : A, ι a * D (ι x) ∈ (ι).range
def hasDenom (A : Type*) [CommRing A] [Algebra A L] (D : Derivation ℤ L L) : Prop :=
  ∃ a : A, a ≠ 0 ∧ clears D a
def preserves (A : Type*) [CommRing A] [Algebra A L] (D : Derivation ℤ L L) : Prop :=
  ∀ x : A, D (algebraMap A L x) ∈ (algebraMap A L).range
theorem factor_out (hπ : Irreducible π₀) (hf : clears D (π₀*a))
    (hc : ∀ c : F, D (ι (ι₀ c)) ∈ (ι).range) (ht : D (ι π₀) ∈ (ι).range)
    (hs : residueSimple F A) : clears D a := by
  choose d hd using fun x => RingHom.mem_range.mp (hf x)
  have hadd (x y : A) : d (x+y) = d x + d y := by
    apply IsFractionRing.injective A L
    simp only [map_add,hd,mul_add]
  have hmul (x y : A) : d (x*y) = x * d y + y * d x := by
    apply IsFractionRing.injective A L
    simp only [map_add,map_mul,hd,Derivation.leibniz,smul_eq_mul]
    ring
  have hv (x : A) (hx : D (ι x) ∈ (ι).range) : residue A (d x) = 0 := by
    obtain ⟨y,hy⟩ := RingHom.mem_range.mp hx
    apply (residue_dvd hπ _).mpr
    refine ⟨a*y,IsFractionRing.injective A L ?_⟩
    rw [hd,← hy,map_mul,map_mul,map_mul,mul_assoc]
  have he (x : A) : residue A (d x) = 0 :=
    residue_vanish hs hπ (fun z => residue A (d z))
      (fun x y => by rw [hadd,map_add])
      (fun x y => by rw [hmul,map_add,map_mul,map_mul])
      (fun c => hv _ (hc c)) (hv _ ht) x
  intro x
  obtain ⟨y,hy⟩ := (residue_dvd hπ _).mp (he x)
  refine RingHom.mem_range.mpr ⟨y,?_⟩
  have hh := hd x
  rw [hy,map_mul,map_mul,mul_assoc] at hh
  exact mul_left_cancel₀ ((map_ne_zero_iff ι (IsFractionRing.injective A L)).mpr hπ.ne_zero) hh
theorem regular (hπ : Irreducible π₀) (hf : hasDenom A D)
    (hc : ∀ c : F, D (ι (ι₀ c)) ∈ (ι).range) (ht : D (ι π₀) ∈ (ι).range)
    (hs : residueSimple F A) : preserves A D := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible ha hπ
  clear ha
  induction n with
  | zero =>
    rw [pow_zero,mul_one] at h
    intro x
    obtain ⟨y,hy⟩ := RingHom.mem_range.mp (h x)
    refine RingHom.mem_range.mpr ⟨↑u⁻¹ * y,?_⟩
    rw [map_mul,hy,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]
  | succ n ih =>
    rw [pow_succ',mul_left_comm] at h
    exact ih (factor_out hπ h hc ht hs)
end Koala73.Polar
end
end
