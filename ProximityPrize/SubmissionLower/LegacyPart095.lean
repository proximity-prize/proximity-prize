-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart094
import Mathlib.RingTheory.Polynomial.GaussLemma

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 70000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {R L : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R] [Field L] [Algebra R L] [IsFractionRing R L]
local notation "η" => algebraMap R L
local notation "Bi" => Polynomial R
local notation "Aj" => Polynomial (Polynomial R)
local notation "π₁" => (mapRingHom η)
theorem clear_factor {p : L[X]} (hp : p ≠ 0) :
    ∃ q : Bi, q.IsPrimitive ∧ Associated (q.map η) p := by
  let S := nonZeroDivisors R
  let q := IsLocalization.integerNormalization S p
  have hq : q ≠ 0 := fun he => hp (IsFractionRing.integerNormalization_eq_zero_iff.mp he)
  obtain ⟨b,hb,h⟩ := IsLocalization.integerNormalization_spec S p
  have hu : IsUnit (η b) := IsLocalization.map_units L (⟨b,hb⟩ : S)
  have hv : IsUnit (η q.content) := isUnit_iff_ne_zero.mpr (fun he =>
    hq (content_eq_zero_iff.mp ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp he)))
  have h' : q.map η = C (η b) * p := by
    change Polynomial.map η (IsLocalization.integerNormalization S p) = _
    rw [h, C_mul',algebraMap_smul]
  rw [eq_C_content_mul_primPart q,Polynomial.map_mul,map_C] at h'
  refine ⟨q.primPart,isPrimitive_primPart _,?_⟩
  apply (associated_mul_unit_right (q.primPart.map η) _ (isUnit_C.mpr hv)).trans
  rw [mul_comm,h',mul_comm]
  exact associated_mul_unit_left p _ (isUnit_C.mpr hu)
theorem primitive_over {P : Aj} (hp : P.IsPrimitive) : (P.map π₁).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd] at *
  intro p hd
  have hn : (P.map π₁) ≠ 0 := by
    intro hh
    apply (isPrimitive_iff_isUnit_of_C_dvd.mpr hp).ne_zero
    apply Polynomial.map_injective π₁ (Polynomial.map_injective η (IsFractionRing.injective _ _))
    rw [hh,Polynomial.map_zero]
  obtain ⟨q,hq,he⟩ := clear_factor (R:=R) (show p ≠ 0 from fun h =>
    hn (by rw [h,map_zero,zero_dvd_iff] at hd; exact hd))
  have hu : IsUnit q := by
    apply hp
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply hq.dvd_of_fraction_map_dvd_fraction_map (K:=L)
    apply he.dvd_iff_dvd_left.mpr
    have hi := (C_dvd_iff_dvd_coeff _ _).mp hd i
    rw [coeff_map] at hi
    exact hi
  exact he.isUnit_iff.mp (hu.map π₁)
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
variable {F K : Type*} [Field F] [Fintype F] [Field K]
theorem avoid_roots (ι : F →+* K) (P : Polynomial K[X]) (R : K[X])
    (hp : P.IsPrimitive) (hr : R ≠ 0)
    (h : R.natDegree*P.natDegree < Fintype.card F) :
    ∃ c : F, IsCoprime R (P.eval (C (ι c))) := by
  let L := AlgebraicClosure K
  let ρ := algebraMap K L
  let T := (R.aroots L).toFinset
  let Q := fun x : L => P.map (aeval (R:=K) x).toRingHom
  let U := T.biUnion (fun x => (Q x).roots.toFinset)
  have hU : U.card < (univ.image (ρ.comp ι)).card := by
    rw [card_image_of_injective _ (ρ.comp ι).injective,card_univ]
    refine lt_of_le_of_lt (card_biUnion_le.trans ?_) h
    have ht : T.card ≤ R.natDegree :=
      (Multiset.toFinset_card_le _).trans ((card_roots' (R.map ρ)).trans natDegree_map_le)
    apply le_trans _ (Nat.mul_le_mul_right _ ht)
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun x _ => (Multiset.toFinset_card_le _).trans
      ((card_roots' (Q x)).trans natDegree_map_le)
  obtain ⟨w,hw,hn⟩ := Finset.not_subset.mp (mt card_le_card (not_le_of_gt hU))
  obtain ⟨c,_,rfl⟩ := mem_image.mp hw
  refine ⟨c,(isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr ?_⟩
  intro x
  refine or_iff_not_imp_left.mpr fun hrx hx => hn ?_
  have ht : x ∈ T := Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hr,not_not.mp hrx⟩)
  have hnq : Q x ≠ 0 := by
    intro he
    apply minpoly.not_isUnit K x
    apply (isPrimitive_iff_isUnit_of_C_dvd.mp hp)
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply minpoly.dvd
    have hh := congrArg (fun p : L[X] => p.coeff i) he
    dsimp [Q] at hh
    rw [coeff_map] at hh
    exact hh
  refine mem_biUnion.mpr ⟨x,ht,Multiset.mem_toFinset.mpr ((mem_roots hnq).mpr ?_)⟩
  change (Q x).eval (algebraMap K L (ι c)) = 0
  rw [← aeval_C x,show Q x = P.map (aeval (R:=K) x).toRingHom from rfl,eval_map]
  exact (eval₂_at_apply (p:=P) (aeval (R:=K) x).toRingHom (C (ι c))).trans hx
end Koala73.Polar
end
end
