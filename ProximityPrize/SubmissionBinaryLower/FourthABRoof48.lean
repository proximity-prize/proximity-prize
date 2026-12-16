import ProximityPrize.SubmissionBinaryLower.FourthABHigh48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s : KerD45Syzygy D} {t:K[X]}

open Family47.LinearJet.Pencil.Reduced.Roof47 B6407Prefix.Sphere47

theorem over_le (s:KerD45Syzygy D) : (over47 s:ℤ) ≤ max 0 (spatialDegree (planeValue s)-wY) := by
  by_cases z:s.R=0
  · simp [over47,z]
  have nz (p:K[X]) (h:p≠0) : planeMap p≠0 :=
    fun e=>h ((IsFractionRing.injective K[X] RatK) (by simpa [planeMap] using e))
  unfold over47
  rw [planeValue,←show delta s=s.p.comp (X^2) from rfl,spatialDegree_div (nz _ z) (nz _ (delta_nonzero s)),
    spatialDegree_algebraMap,spatialDegree_algebraMap]
  omega

theorem roof_sum (f:Twin s) {ix:ℕ} (H:JetRoof48 D ix) :
    (f.E.natDegree:ℤ)+2*f.C0.natDegree +14*ix+2*HeightSlack47 D ix ≤
      7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1) := by
  have n:f.p^2+f.q*f.r≠0:=by
    rw [f.ck]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (delta_nonzero s)
      (pow_ne_zero _ (loc_nonzero _))) (pow_ne_zero _ (loc_nonzero _))) f.cn
  have h:=native_wronskian_sum_cap48 s H n f.p2 f.q2 f.r2
  rw [f.ck,natDegree_mul (mul_ne_zero (mul_ne_zero (delta_nonzero s)
    (pow_ne_zero _ (loc_nonzero _))) (pow_ne_zero _ (loc_nonzero _))) f.cn,
    natDegree_mul (mul_ne_zero (delta_nonzero s) (pow_ne_zero _ (loc_nonzero _)))
    (pow_ne_zero _ (loc_nonzero _)),natDegree_mul (delta_nonzero s)
    (pow_ne_zero _ (loc_nonzero _)),natDegree_pow,natDegree_pow,loc_deg,loc_deg] at h
  have ov:=over_le s
  have sl:=f.slack
  have de : HeightSlack47 D ix≤ D.W_F-((D.gj 2).natDegree+4*ix+5242874) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have ls:=loc_sum s
  have ha:=H.1
  unfold cost at *
  rw [loc_deg,loc_deg,low_card] at sl
  rw [low_card] at ls
  rw [show wY=1048575 from rfl] at h ov sl ⊢
  omega

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
