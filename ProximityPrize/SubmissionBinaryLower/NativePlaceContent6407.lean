import ProximityPrize.SubmissionBinaryLower.NativePlaceDegree6407
import ProximityPrize.SubmissionBinaryLower.P0Profile6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative B6407P0Resultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false

local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X

variable {L : Type*} [Field L]

private theorem common_dvd_mapped_gcd (f : K →+* L) (p q : K[X]) (s : L[X])
    (h₁ : s ∣ p.map f) (h₂ : s ∣ q.map f) : s ∣ (EuclideanDomain.gcd p q).map f := by
  have h := congrArg (Polynomial.map f) (EuclideanDomain.gcd_eq_gcd_ab p q)
  simp only [Polynomial.map_add, Polynomial.map_mul] at h
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)

/-- Spatial content is invariant under translation by a polynomial ordinate,
and its fifth power divides the native padded ordinate resultant. -/
theorem native_content_valuation (D : KerD45Data) (f : K →+* L) (x : L) (liftY : L[X]) :
    let a := (D.gj 2).map f
    let b := (D.gj 1).map f
    let c := a*liftY^4+b*liftY^2+(D.gj 0).map f
    let m := min (a.rootMultiplicity x) (min (b.rootMultiplicity x) (c.rootMultiplicity x))
    m ≤ ((spatialContent D).map f).rootMultiplicity x ∧
      5*m ≤ (D.ResY.map f).rootMultiplicity x := by
  dsimp only
  let a := (D.gj 2).map f
  let b := (D.gj 1).map f
  let c := a*liftY^4+b*liftY^2+(D.gj 0).map f
  let m := min (a.rootMultiplicity x) (min (b.rootMultiplicity x) (c.rootMultiplicity x))
  let z := X-C x
  have hA : z^m ∣ a := (pow_dvd_pow z (min_le_left _ _)).trans (pow_rootMultiplicity_dvd a x)
  have hB : z^m ∣ b := (pow_dvd_pow z ((min_le_right _ _).trans (min_le_left _ _))).trans
    (pow_rootMultiplicity_dvd b x)
  have hC : z^m ∣ c := (pow_dvd_pow z ((min_le_right _ _).trans (min_le_right _ _))).trans
    (pow_rootMultiplicity_dvd c x)
  have hC' : z^m ∣ (D.gj 0).map f := by
    have dd := dvd_sub hC (dvd_add (dvd_mul_of_dvd_left hA (liftY^4)) (dvd_mul_of_dvd_left hB (liftY^2)))
    change z^m ∣ _
    simpa only [c, add_sub_cancel_left] using dd
  have hcontent : z^m ∣ (spatialContent D).map f :=
    common_dvd_mapped_gcd f _ _ _ hA (common_dvd_mapped_gcd f _ _ _ hB hC')
  have cn := (Polynomial.map_ne_zero_iff f.injective).mpr (content_ne D)
  have rn := (Polynomial.map_ne_zero_iff f.injective).mpr D.ResY_ne_zero
  have content5 : ((spatialContent D).map f)^5 ∣ D.ResY.map f := by
    simpa only [coe_mapRingHom, Polynomial.map_pow] using
      _root_.map_dvd (mapRingHom f) (content_resultant_dvd D)
  refine ⟨(le_rootMultiplicity_iff cn).mpr hcontent, (le_rootMultiplicity_iff rn).mpr ?_⟩
  rw [mul_comm, pow_mul]
  exact (pow_dvd_pow_of_dvd hcontent _).trans content5


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
