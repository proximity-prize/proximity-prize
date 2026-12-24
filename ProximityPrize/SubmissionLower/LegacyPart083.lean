-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart082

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
open IsLocalRing
variable {F L A : Type*} [Field F] [Field L] [CommRing A] [IsDomain A]
    [Algebra F[X] L] [Algebra F[X] A] [Algebra A L] [IsScalarTower F[X] A L]
    [IsLocalRing A]
local notation "ρ" => algebraMap F[X] L
local notation "φ" => algebraMap F[X] A
local notation "ι" => algebraMap A L
variable {S : Finset F} {U : F[X]} {D R : Derivation ℤ L L}
def nodes (S : Finset F) := ∏ i ∈ S, (X - C i)
theorem one_vanish (h : ¬IsUnit (φ (nodes S))) :
    ∃ i ∈ S, φ (nodes S) ∣ φ (X - C i) := by
  let f := (residue A).comp φ
  have hz : f (nodes S) = 0 :=
    not_not.mp (mt (residue_ne_zero_iff_isUnit _).mp h)
  rw [nodes,map_prod] at hz
  obtain ⟨i,hi,he⟩ := prod_eq_zero_iff.mp hz
  let Z := ∏ j ∈ S.erase i, (X - C j)
  have hu : IsUnit (φ Z) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    change f Z ≠ 0
    unfold Z
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj hh
    rw [map_sub,sub_eq_zero] at hh he
    exact (mem_erase.mp hj).1 ((f.comp C).injective (hh.symm.trans he))
  refine ⟨i,hi,?_⟩
  have hZ : nodes S = (X - C i) * Z := (mul_prod_erase _ (fun j => X - C j) hi).symm
  rw [hZ,map_mul]
  obtain ⟨t,ht⟩ := (show φ Z ∣ 1 from hu.dvd)
  exact ⟨t,by rw [mul_assoc,← ht,mul_one]⟩
def fixedSites (R : Derivation ℤ L L) (S : Finset F) (U : F[X]) : Prop :=
  ∀ i ∈ S, R (ρ (C i)) = 0 ∧ R (ρ (C (U.eval i))) = 0
omit [Algebra A L] [IsScalarTower F[X] A L] in
theorem pick_center (hs : fixedSites R S U) :
    ∃ i r : F, R (ρ (C i)) = 0 ∧ R (ρ (C r)) = 0 ∧
      φ (nodes S) ∣ φ (X - C i) ∧ φ (nodes S) ∣ φ (U - C r) := by
  by_cases hh : IsUnit (φ (nodes S))
  · exact ⟨0,0,by rw [map_zero,map_zero,map_zero],by rw [map_zero,map_zero,map_zero],
      hh.dvd,hh.dvd⟩
  obtain ⟨i,hi,h⟩ := one_vanish hh
  exact ⟨i,_,(hs i hi).1,(hs i hi).2,h,h.trans
    (map_dvd φ X_sub_C_dvd_sub_C_eval)⟩
end Koala73.Polar
end
end
