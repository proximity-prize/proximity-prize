import ProximityPrize.SubmissionLower.Tri110
import ProximityPrize.SubmissionLower.Oct86Aux
import ProximityPrize.SubmissionLower.SourceW110
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option maxSynthPendingDepth 24
namespace Oct86.Physical110
noncomputable section
open Finset Polynomial
open K1 (I)
open K1_14 (L FX Jet Seeds Shape)
open K1_14_1
open Research6966
open Research6966.PhysicalPrimitiveCoeffs (phys)
open scoped Polynomial
local notation (priority := high) "X" => Polynomial.X
abbrev S := Polynomial SeedPoly
abbrev Plane := Polynomial S
def shift (x : L) : S →+* S := eval₂RingHom (C : SeedPoly →+* S) (X+C (MvPolynomial.C x))
def project : Source →+* Plane :=
  eval₂RingHom (eval₂RingHom (C : S →+* Plane) (-C (X : S) * (X : Plane))) X
def atFixed (x r : L) : Source →+* Plane :=
  mapRingHom (eval₂RingHom (shift x) (C (MvPolynomial.C r)))

theorem physicalScalar (x r : L) (P : S) :
    atPhysical x r (jetConstant P) = jetConstant (shift x P) := by
  change Polynomial.eval₂ _ _ (C (C P)) = _
  rw [eval₂_C]
  change Polynomial.eval₂ _ _ (C P) = _
  rw [eval₂_C]
  rfl

theorem projectScalar (P : S) : project (jetConstant P) = C P := by
  simp [project,jetConstant]

theorem proj_id (x r : L) :
    project.comp (atPhysical x r).toRingHom = atFixed x r := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro a
      change project (atPhysical x r (jetConstant a)) = _
      rw [physicalScalar,projectScalar]
      simp [atFixed]
    · change project (atPhysical x r K1_14_1_6.sy) = _
      rw [K1_14_1_6.physical_y]
      change project (C (X : Plane) + jetConstant (X : S) * X +
        jetConstant (C (MvPolynomial.C r))) = _
      simp [map_add,map_mul,projectScalar,project,atFixed,jetConstant]
  · change project (atPhysical x r K1_14_1_6.sv) = _
    rw [K1_14_1_6.physical_v]
    simp [project,K1_14_1_6.sv,atFixed]

theorem project_dvd (k : ℕ) (Q : Source)
    (low : ∀ j b a : ℕ, a+2*b < k → ((Q.coeff j).coeff b).coeff a = 0) :
    (C (X : S) : Plane)^((k+1)/2) ∣ project Q := by
  rw [Q.as_sum_range_C_mul_X_pow, map_sum]
  apply Finset.dvd_sum
  intro j hj
  rw [map_mul]
  apply dvd_mul_of_dvd_left
  rw [(Q.coeff j).as_sum_range_C_mul_X_pow, map_sum,map_sum]
  apply Finset.dvd_sum
  intro b hb
  rw [map_mul,map_mul,map_pow,map_pow]
  change (C (X : S) : Plane)^((k+1)/2) ∣
    project (jetConstant ((Q.coeff j).coeff b)) * project (C X)^b
  rw [projectScalar, show project (C X) = -C X * X by simp [project]]
  have ha : (X : S)^(((k+1)/2)-b) ∣ (Q.coeff j).coeff b := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro a h
    exact low j b a (by omega)
  apply dvd_trans (pow_dvd_pow _ (show (k+1)/2 ≤ ((k+1)/2-b)+b by omega))
  rw [pow_add]
  apply mul_dvd_mul
  · simpa only [map_pow] using (map_dvd (C : S →+* Plane) ha)
  · exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (dvd_neg.mpr dvd_rfl) _) _

end
end Oct86.Physical110

