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

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s : KerD45Syzygy D} {t:K[X]}

open B6407Prefix.Sphere47

open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6430StrongFourthGates.Motion48 (Pressure)
theorem price49 (t n m v e b u z i a J l gap:ℤ)
    (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
    (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a) (hm:a≤ i)
    (jp:0≤ J) (jn:J≤ m) (jt:J≤ z) (ln:0≤ l) (lm:l≤ n) (gn:0≤ gap)
    (big:2097163+11*v≤ 7*t+8*(n+m))
    (small:1000*t+1310*(2*n+m)≤ 301115000+1195*v)
    (cap:12*b+3*u+16*z+18*i+2*a+11*v+max 0 (4*J-2*z) ≤ 7*t-2097166+8*(n+m))
    (gate:(100000000*t+193080000*n+130230000*m+212460000*J+124180000*z+84298*(4200*l)≤ 
      30112930000000+120220000*v ∧ (b≤ 36 ∨ gap=b)) ∨
      (36≤ b ∧ 100000000*t+193080000*n+130230000*m+212460000*J+124180000*z+
      84298*(4200*l+6640*b-5312*gap)≤ 30112930000000+120220000*v+5050000000+415600000*b)):
    325223020740072-1085524375*t-3104700318*n-1214000000*m+1302626789*v+
      7000000*(n+m+v)+8223387500*b+9665000000*z+8580000000*i+1086000000*(a+u)+
      8451200000*(160+l+J)≤ 5100000000000+12460000000*gap+2783000000*J := by
  have a1:=le_max_left (0:ℤ) (4*J-2*z)
  have a2:=le_max_right (0:ℤ) (4*J-2*z)
  rcases gate with ⟨g,h|h⟩|⟨h,g⟩ <;> linarith

theorem limits49 (t n m v e b u z i a J:ℤ)
    (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
    (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
    (jp:0≤ J) (jn:J≤ m) (jt:J≤ z)
    (big:2097163+11*v≤ 7*t+8*(n+m))
    (small:1000*t+1310*(2*n+m)≤ 301115000+1195*v)
    (cap:12*b+3*u+16*z+18*i+2*a+11*v+max 0 (4*J-2*z) ≤ 7*t-2097166+8*(n+m)):
    n+m+v≤ 9094 ∧ b+z+i≤ 887 ∧
    2072*(t+4*n+2*m)+416*n+8288*z+4200*n+6640*b≤ 2072*(242643+2*v)+138824000 ∧
    9176*1478981+312*(2097152-n-m-v-e)+2556*v+10346*J-1+8288*z+4200*n+6640*b+
      2072*(4194300+t)≤ 23570500000 := by
  have a1:=le_max_left (0:ℤ) (4*J-2*z)
  have a2:=le_max_right (0:ℤ) (4*J-2*z)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
