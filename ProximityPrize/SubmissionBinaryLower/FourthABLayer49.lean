import ProximityPrize.SubmissionBinaryLower.FourthTagPrice48
import ProximityPrize.SubmissionBinaryLower.FourthABLedger48
import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s:KerD45Syzygy D} {t:K[X]}

open B6407Prefix.Sphere47
private theorem half_cost (t n m v l:ℤ) (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
    (big:2097163+11*v≤7*t+8*(n+m))
    (small:1000*t+1310*(2*n+m)≤301747000+1195*v) (h:2*l≤ n):
    325223020740072-1085524375*t-3104700318*n-1214000000*m+
      1302626789*v+7000000*(n+m+v)+8451200000*(l+240)≤4270000000000+892780000*(2*l):=by
  linarith

theorem half (unpaid:AbInput47 s) (l:ℕ) (hl:2*l≤ D.n0):LayerBudget47 D 7 (l+240) (2*l):=by
  obtain ⟨_,_,_,high,short,_,_⟩:=unpaid
  have lo:=D.hWF_lo
  unfold cost at high short
  norm_num [wY] at high short lo
  unfold LayerBudget47
  rw [show LayerCap47 7=427 by decide]
  push_cast
  exact half_cost _ _ _ _ _ (by lia) (by lia) (by lia)
    (by lia) (by lia) (by lia)

private theorem third_cost (t n m v l:ℤ) (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
    (big:2097163+11*v≤7*t+8*(n+m))
    (small:1000*t+1310*(2*n+m)≤301747000+1195*v) (h:3*l≤ n):
    325223020740072-1085524375*t-3104700318*n-1214000000*m+
      1302626789*v+7000000*(n+m+v)+8451200000*(l+240)≤2770000000000+892780000*(3*l):=by
  linarith

theorem third (unpaid:AbInput47 s) (l:ℕ) (hl:3*l≤ D.n0):LayerBudget47 D 12 (l+240) (3*l):=by
  obtain ⟨_,_,_,high,short,_,_⟩:=unpaid
  have lo:=D.hWF_lo
  unfold cost at high short
  norm_num [wY] at high short lo
  unfold LayerBudget47
  rw [show LayerCap47 12=277 by decide]
  push_cast
  exact third_cost _ _ _ _ _ (by lia) (by lia) (by lia)
    (by lia) (by lia) (by lia)

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
