-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart090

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
variable {F : Type*} [Field F]
local notation "η" => algebraMap F[X] (FractionRing F[X])
variable {m n d : ℕ} {U G f : F[X]} {q P r : Polynomial F[X]} {S H : Finset F}
theorem meter {t h u : F[X]} {B T : Polynomial F[X]}
    (hg : G ≠ 0) (hp : P ≠ 0)
    (he : C G * P = B * T)
    (hh : t*h ∣ B.content)
    (hc : G ∣ u*T.content)
    (hu : u ≠ 0) (hd : u.natDegree ≤ h.natDegree + d) :
    t.natDegree ≤ P.content.natDegree + d := by
  have hx : B ≠ 0 ∧ T ≠ 0 := by
    apply mul_ne_zero_iff.mp
    rw [← he]
    exact mul_ne_zero (C_ne_zero.mpr hg) hp
  have hB := mt content_eq_zero_iff.mp hx.1
  have hT := mt content_eq_zero_iff.mp hx.2
  have hP := mt content_eq_zero_iff.mp hp
  have ht : t*h ≠ 0 := ne_zero_of_dvd_ne_zero hB hh
  have h1 := natDegree_le_of_dvd hh hB
  have h2 := natDegree_le_of_dvd hc (mul_ne_zero hu hT)
  rw [natDegree_mul (mul_ne_zero_iff.mp ht).1 (mul_ne_zero_iff.mp ht).2] at h1
  rw [natDegree_mul hu hT] at h2
  have h3 := congrArg (fun x : Polynomial (F[X]) => x.content.natDegree) he
  rw [content_C_mul,content_mul,natDegree_mul hB hT,
    natDegree_mul (by simpa using hg : normalize G ≠ 0) hP,natDegree_normalize] at h3
  omega
end Koala73.Polar
end
end
