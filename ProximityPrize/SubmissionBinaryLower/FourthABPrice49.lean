import ProximityPrize.SubmissionBinaryLower.G48Ledger
import ProximityPrize.SubmissionBinaryLower.FourthRoofArea49
import ProximityPrize.SubmissionBinaryLower.FourthABForce48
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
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
theorem limits49 (t n m v e b u z i a J:ℤ)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
  (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
  (jp:0≤ J) (jn:J≤ m) (jt:J≤ z)
  (big:2097163+11*v≤ 7*t+8*(n+m))
  (small:1000*t+1310*(2*n+m)≤ 304300000+1195*v)
  (cap:12*b+3*u+18*z+18*i+2*a+11*v+5*J≤7*t-2097166+8*(n+m)):
  n+m+v≤28150∧b+z+i≤3040∧100*b+135*z≤304000∧n+z≤5760:=by
 refine ⟨?_,?_,?_,?_⟩<;>linarith
theorem toll50 (t n m v e b u z i a J:ℤ)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
  (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
  (jp:0≤ J) (jn:J≤ m) (jt:J≤ z)
  (big:2097163+11*v≤ 7*t+8*(n+m))
  (small:1000*t+1310*(2*n+m)≤ 304300000+1195*v)
  (cap:12*b+3*u+18*z+18*i+2*a+11*v+5*J≤7*t-2097166+8*(n+m))
  (τ c:ℤ) (de:τ≤t) (ec:e≤c)
  (tail:1000000*t+2417031*n+1208394*m-1109437*v-74473*τ+29000*(c-v)<281706000000)
  (bad:5100000000000+2783000000*J ≤
   325223020740072-1085524375*t-3997480318*n-1330000000*m+1302626789*v+
   7000000*(n+m+v)+8223387500*b+9665000000*z+8578710000*i+1086000000*u+
   8451200000*(560+n+J)):
  (∀B:ℤ,0≤ B →
   30417500000000+120076100*v≤100000000*t+136862000*n+130236400*m+392924000*z+
    165600000*i+84298*B → 320*(n+m+v+e)≤320*135000+B+8288*z) ∧
  8288*z≤21304800 ∧
  30417500000000+120076100*v+3051000000+415500000*b+1+84298*(8288*z) ≤
   100000000*t+136862000*n+130236400*m+139074000*z+84298*21304800 ∧
  9176*1478581+320*(2097152-n-m-v-e)+2300*v+10346*J-1+8288*z+6224*n+6640*b+
   2072*(4194300+t)≤23620000000 ∧
  9176*1478581+320*(2097152-n-m-v-e)+2300*v+10346*J-1+8288*z+6224*n+6640*b+
   2072*(4194300+t)+5000*(n+m+v)≤23618000000+5000*13000 ∧
  9176*1478581+320*(2097152-n-m-v-e)+2300*v+10346*J-1+8288*z+6224*n+6640*b+
   2072*(4194300+t)+15392*(n+m+v)≤23715000000+15392*13000:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 ·intro B bp hp
  linarith
 all_goals linarith
end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
set_option maxHeartbeats 25000000
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51
theorem tightPrice44 (t n m v e b u z i a J l gap hG limit ℓ:ℤ)
  (ql:ℓ≤l+9) (gs:gap≤limit) (gb:limit≤b)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
  (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a) (hm:a≤ i)
  (jp:0≤ J) (jn:J≤ m) (jt:J≤ z) (ln:0≤ l) (lm:l≤ n) (gn:0≤ gap)
  (big:2097163+11*v≤ 7*t+8*(n+m))
  (small:1000*t+1310*(2*n+m)≤ 304300000+1195*v)
  (cap:12*b+3*u+18*z+18*i+2*a+11*v+5*J+5*hG≤7*t-2097166+8*(n+m))
  (off:ℤ) (op:0≤ off)
  (wide:12*b+3*u+18*z+18*i+2*a+10*v+off+5*J+5*hG≤7*t-2097166+8*(n+m))
  (du:u≤ b) (jG:J≤ hG) (gT:hG≤ z)
  (τ E tags:ℤ)
  (tl:1000000*t+2417031*n+1208394*m-1109437*v-74473*τ+29000*(tags-v)<281706000000)
  (dτ:τ+4*z+4*i+a≤ t) (dE:E≤7*t-2097166+8*(n+m)-8*v) (hE:3*v≤ E)
  (t0:0≤ tags) (foldcredit:274000≤ t→t≤313600→b≤2750→z≤1160→i≤1160→b+z≤2750 →
    616689724+4800*v+336*off+26258*i+19860*b+4514*u+37062*z+5234*hG+17952*ℓ+18244*J <
     2208*t+868*m+13872*limit+3988*n →
    22*(ℓ+J)+8*(u+z)+z+5≤36800 →
    22*(ℓ+J)+8*(u+z)+z+5+t+4*n+2*m+2*J+4*b+u+35*z≤120000+241443 →
    10*n+6*m+10*J≤138000 →
    b+z-limit≤1700 →
    24*t+80*n+92*m+128*(b+z-limit)+104*i+80*J≤9190688 →
    2400*t+36200*ℓ+4800*m+51042*(b+z-limit)+30281*i+36200*J<801003425+10000*n+9960*b →
    4800*t+34200*n+14480*m+63842*(b+z-limit)+40681*i+44200*J<1720072225 →
    9600*t+156400*ℓ+19200*m+243202*(b+z-limit)+138321*i+156400*J<3331241025+40000*n+43320*b →
    4800*t+38000*n+16000*m+76800*(b+z-limit)+46400*i+48000*J<1801950800 →
    76970*t+155479*n+100694*m+2000*tags+9417*b+127320*J <
     23435337146+68750*hG+123250*v+149666*limit+36833*z+49226*i →
    83966*t+155479*n+100694*m+1000*tags+9417*b+127320*J <
     25531049102+68750*hG+123250*v+149666*limit+36833*z+51225*i →
    False)
  (gate:(100000000*t+136862000*n+130236400*m+242650000*J+150274000*z+165600000*i+84298*(6224*l)≤
   30417500000000+120076100*v∧b≤36) ∨
   (100000000*t+136862000*n+130236400*m+213850000*J+139074000*z+149000000*i+84298*(6224*l)≤
   30417500000000+120076100*v∧gap=b) ∨
   (36≤ b∧100000000*t+136862000*n+130236400*m+242650000*J+150274000*z+165600000*i+
   84298*(6224*l+4000*b-3200*gap)≤ 30417500000000+120076100*v+3466500000+234342000*b)):
  325223020740072-1085524375*t-3997480318*n-1330000000*m+1302626789*v+
   7000000*(n+m+v)+8223387500*b+9665000000*z+8578710000*i+1086000000*u+
   8451200000*(560+l+J)≤ 1352000000*(z-hG)+5100000000000+12460000000*gap+2783000000*J:=by
 by_contra bad
 rcases gate with ⟨g,h⟩|⟨g,h⟩|⟨h,g⟩
 all_goals apply foldcredit<;>linarith
