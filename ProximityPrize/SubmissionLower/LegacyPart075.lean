-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart074
import Mathlib.RingTheory.Polynomial.Content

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
open IsLocalRing IsDiscreteValuationRing
variable {A F L : Type*} [Field F] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra F A] [Field L] [Algebra A L] [IsFractionRing A L]
variable {π₀ : A}
local notation "ι" => algebraMap A L
local notation "ι₀" => algebraMap F A
variable {D R : Derivation ℤ L L} {a : A}
def logarithmic (A : Type*) [CommRing A] [Algebra A L] (D : Derivation ℤ L L) : Prop :=
  ∀ x : L, ∃ t : A, D x = x * algebraMap A L t
omit [IsFractionRing A L] in
theorem log_on_ring (hπ : Irreducible π₀) (hd : D (ι π₀) = 0) (hp : preserves A D)
    (x : A) : ∃ t : A, D (ι x) = ι x * ι t := by
  by_cases hx : x = 0
  · exact ⟨0,by rw [hx,map_zero,map_zero,zero_mul]⟩
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible hx hπ
  obtain ⟨c,hc⟩ := RingHom.mem_range.mp (hp (u : A))
  obtain ⟨b,rfl⟩ := (show (u : A) ∣ c from u.isUnit.dvd)
  refine ⟨b,?_⟩
  rw [map_mul] at hc
  rw [map_mul,map_pow,D.leibniz,D.leibniz_pow,hd,smul_zero,smul_zero,
    smul_eq_mul,smul_eq_mul,mul_zero,zero_add,← hc]
  ring
theorem log_on_field (hπ : Irreducible π₀) (hd : D (ι π₀) = 0) (hp : preserves A D) :
    logarithmic A D := by
  intro x
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective A x
  have hn : ι b ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective A L)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have he : ι a = x * ι b := (div_eq_iff hn).mp h
  obtain ⟨r,hr⟩ := log_on_ring hπ hd hp a
  obtain ⟨s,hs⟩ := log_on_ring hπ hd hp b
  refine ⟨r-s,mul_left_cancel₀ hn ?_⟩
  rw [he,D.leibniz,smul_eq_mul,smul_eq_mul,hs] at hr
  rw [map_sub,eq_sub_of_add_eq' hr]
  ring
variable [Algebra.EssFiniteType ℤ A]
theorem adapt (hc : ∀ c : F, D (ι (ι₀ c)) = 0)
    (hr : ∀ c : F, R (ι (ι₀ c)) ∈ (ι).range)
    (hs : residueSimple F A) (hx : D (ι a) = 1) :
    ∃ c : L, logarithmic A (R - c • D) := by
  obtain ⟨c,b,hb,he,hp⟩ := adapt_at hc hr hs hx
  exact ⟨c,log_on_field hb he hp⟩
theorem tangent (hc : ∀ c : F, D (ι (ι₀ c)) = 0)
    (hr : ∀ c : F, R (ι (ι₀ c)) ∈ (ι).range)
    (hs : residueSimple F A) (hx : D (ι a) = 1)
    (x y : L) (hd : D x = 1) (hz : R x = 0) :
    ∃ u v : A, R y = y * ι u + x * D y * ι v := by
  obtain ⟨c,hl⟩ := adapt hc hr hs hx
  obtain ⟨u,hu⟩ := hl y
  obtain ⟨v,hv⟩ := hl x
  rw [sub_apply,smul_apply,smul_eq_mul,hz,hd,mul_one,zero_sub] at hv
  rw [sub_apply,smul_apply,smul_eq_mul] at hu
  refine ⟨u,-v,?_⟩
  rw [map_neg,sub_eq_iff_eq_add.mp hu,neg_eq_iff_eq_neg.mp hv]
  ring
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
variable {F E : Type*} [Field F] [Field E] [Algebra F E] {p : ℕ}
variable {x : E} {g : F[X]} {f : Polynomial (F[X])}
theorem sep_below [CharP F p] (hn : g ≠ 0) (hd : g.natDegree < p)
    (hh : aeval x g = 0) : IsSeparable F x := by
  have ha : IsAlgebraic F x := ⟨g,hn,hh⟩
  have hi := minpoly.irreducible (isAlgebraic_iff_isIntegral.mp ha)
  have hlt := (natDegree_le_of_dvd (minpoly.dvd F x hh) hn).trans_lt hd
  rcases separable_or p hi with he|⟨_,q,hq,he⟩
  · exact he
  rw [← he,natDegree_expand] at hlt
  exact False.elim ((not_le_of_gt hlt) (Nat.le_mul_of_pos_left _ hq.natDegree_pos))
theorem primitive_map (hp : f.IsPrimitive) (x : E) :
    f.map (aeval (R:=F) x).toRingHom ≠ 0 := by
  intro h
  apply minpoly.not_isUnit F x
  apply (isPrimitive_iff_isUnit_of_C_dvd.mp hp)
  apply (C_dvd_iff_dvd_coeff ..).mpr
  intro i
  apply minpoly.dvd
  have he := congrArg (fun q : E[X] => q.coeff i) h
  rw [coeff_map,coeff_zero] at he
  exact he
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
variable {F K L : Type*} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] {p : ℕ}
theorem inj_base (K : Type*) [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [IsScalarTower F[X] K L] :
    Function.Injective (algebraMap F[X] L) := by
  rw [IsScalarTower.algebraMap_eq F[X] K L]
  exact (algebraMap K L).injective.comp (IsFractionRing.injective F[X] K)
theorem primitive_relation (F : Type*) [Field F]
    [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra F[X] L] [IsScalarTower F[X] K L]
    (h : finrank K L < p) (y : L) :
    ∃ q : Polynomial (F[X]), q.IsPrimitive ∧ q.natDegree < p ∧ aeval y q = 0 := by
  let r := minpoly K y
  let S := nonZeroDivisors F[X]
  let q := IsLocalization.integerNormalization S r
  have hdeg : q.natDegree ≤ r.natDegree := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact (IsFractionRing.coeff_integerNormalization_eq_zero_iff r j).mpr
      (coeff_eq_zero_of_natDegree_lt hj)
  have hn : q ≠ 0 := fun he =>
    minpoly.ne_zero (IsIntegral.of_finite K y)
      (IsFractionRing.integerNormalization_eq_zero_iff.mp he)
  have hz : aeval y q = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero S r (minpoly.aeval K y)
  refine ⟨q.primPart,isPrimitive_primPart q,?_,?_⟩
  · rw [natDegree_primPart]
    exact hdeg.trans_lt ((minpoly.natDegree_le y).trans_lt h)
  rw [eq_C_content_mul_primPart q,map_mul,aeval_C] at hz
  exact (mul_eq_zero.mp hz).resolve_left (fun he =>
    hn (content_eq_zero_iff.mp ((map_eq_zero_iff _ (inj_base K)).mp he)))
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra F[X] A] [Algebra A L] [IsFractionRing A L] [IsScalarTower F[X] A L]
    [Algebra F A] [IsScalarTower F F[X] A] [Algebra F (IsLocalRing.ResidueField A)]
    [IsScalarTower F A (IsLocalRing.ResidueField A)]
open IsLocalRing
theorem read_at (A : Type*) [CommRing A] [IsLocalRing A]
    [Algebra F[X] A] [Algebra F A] [IsScalarTower F F[X] A]
    [Algebra F (ResidueField A)] [IsScalarTower F A (ResidueField A)] :
    (residue A).comp (algebraMap F[X] A) =
      (aeval (R:=F) (residue A (algebraMap F[X] A X))).toRingHom := by
  apply RingHom.ext
  intro q
  let τ := IsScalarTower.toAlgHom F F[X] A
  let ρ := IsScalarTower.toAlgHom F A (ResidueField A)
  change ρ (τ q) = aeval (ρ (τ X)) q
  rw [aeval_algHom_apply,aeval_algHom_apply,aeval_X_left_apply]
end Koala73.Polar
end
end
