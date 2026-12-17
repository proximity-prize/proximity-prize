import ProximityPrize.SubmissionBinaryLower.G48Ledger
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

open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6430StrongFourthGates.Motion48 (Pressure)

/-- Sharp population and sufficient room for the retuned short gate. -/
theorem limits6451 (t n m v b u z i a J:ℤ)
    (pn:0 ≤ n) (pm:0 ≤ m) (pv:0 ≤ v) (pb:0 ≤ b) (pu:0 ≤ u)
    (pz:0 ≤ z) (pi:0 ≤ i) (pa:0 ≤ a) (pj:0 ≤ J)
    (short:1000*t+1310*(2*n+m)≤302400759+1195*v)
    (cap:12*b+3*u+18*z+18*i+2*a+11*v+5*J≤7*t-2097166+8*(n+m)):
    n+m+v≤16785 ∧ b+z+i≤1636 ∧ n+z≤1899:=by
  have total:10340*n+1170*m+2635*v+12000*b+3000*u+18000*z+18000*i+
      2000*a+5000*J≤19639313:=by linarith
  omega

theorem limits49 (t n m v e b u z i a J:ℤ)
    (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
    (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
    (jp:0≤ J) (jn:J≤ m) (jt:J≤ z)
    (big:2097163+11*v≤ 7*t+8*(n+m))
    (small:1000*t+1310*(2*n+m)≤ 301747000+1195*v)
    (cap:12*b+3*u+18*z+18*i+2*a+11*v+5*J≤7*t-2097166+8*(n+m)):
    n+m+v≤ 13000∧b+z+i≤ 1256 ∧
    9176*1478821+312*(2097152-n-m-v-e)+2556*v+10346*J-1+8288*z+7624*n+6640*b+
      2072*(4194300+t) ≤23573000000 ∧
    9176*1478821+312*(2097152-n-m-v-e)+2556*v+10346*J-1+8288*z+7624*n+6640*b+
      2072*(4194300+t) +15392*(n+m+v) ≤23571000000+15392*11400:=by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem toll50 (t n m v e b u z i a J:ℤ)
    (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
    (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
    (jp:0≤ J) (jn:J≤ m) (jt:J≤ z)
    (big:2097163+11*v≤ 7*t+8*(n+m))
    (small:1000*t+1310*(2*n+m)≤ 301747000+1195*v)
    (cap:12*b+3*u+18*z+18*i+2*a+11*v+5*J≤7*t-2097166+8*(n+m))
    (bad:5100000000000+2783000000*J ≤
      325223020740072-1085524375*t-3104700318*n-1214000000*m+1302626789*v+
      7000000*(n+m+v)+8223387500*b+9665000000*z+8578710000*i+1086000000*u+
      8451200000*(240+n+J)):
    2072*(t+4*n+2*m)+0*n+8288*z≤2072*(242163+2*v)+138824000 ∧
    30172200000000+120220000*v+5050000000+415600000*b+1 ≤
      100000000*t+92870000*n+130230000*m+139000000*z+
      84298*(2072*(242163+2*v)+138824000-(2072*(t+4*n+2*m)+0*n+8288*z)):=by
  constructor <;> linarith

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
