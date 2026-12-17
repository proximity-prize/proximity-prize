import ProximityPrize.SubmissionBinaryLower.G48Ledger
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

theorem limits49 (t n m v e b u z i a J:ℤ)
    (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
    (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
    (jp:0≤ J) (jn:J≤ m) (jt:J≤ z)
    (big:2097163+11*v≤ 7*t+8*(n+m))
    (small:1000*t+1310*(2*n+m)≤ 303070000+1195*v)
    (cap:12*b+3*u+18*z+18*i+2*a+11*v+5*J≤7*t-2097166+8*(n+m)):
    n+m+v≤20790 ∧ b+z+i≤2490 ∧ 100*b+117*z≤234000 ∧ n+z≤4300:=by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem toll50 (t n m v e b u z i a J:ℤ)
    (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
    (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
    (jp:0≤ J) (jn:J≤ m) (jt:J≤ z)
    (big:2097163+11*v≤ 7*t+8*(n+m))
    (small:1000*t+1310*(2*n+m)≤ 303070000+1195*v)
    (cap:12*b+3*u+18*z+18*i+2*a+11*v+5*J≤7*t-2097166+8*(n+m))
    (τ c:ℤ) (de:τ≤t) (ec:e≤c)
    (tail:1000000*t+2417031*n+1208394*m-1109437*v-74473*τ+29000*(c-v)<280550000000)
    (bad:5100000000000+2783000000*J ≤
      325223020740072-1085524375*t-3997480318*n-1330000000*m+1302626789*v+
      7000000*(n+m+v)+8223387500*b+9665000000*z+8578710000*i+1086000000*u+
      8451200000*(400+n+J)):
    (∀B:ℤ,0≤ B →
      30293500000000+120076010*v≤100000000*t+136891850*n+130236400*m+393094910*z+
        165600000*i+84298*B → 312*(n+m+v+e)≤312*90000+B+8288*z) ∧
    8288*z≤12448800 ∧
    30293500000000+120076010*v+2783000000+415500000*b+1+84298*(8288*z) ≤
      100000000*t+136891850*n+130236400*m+139079610*z+84298*12448800 ∧
    9176*1478741+312*(2097152-n-m-v-e)+2300*v+10346*J-1+8288*z+6224*n+6640*b+
      2072*(4194300+t)≤23579500000 ∧
    9176*1478741+312*(2097152-n-m-v-e)+2300*v+10346*J-1+8288*z+6224*n+6640*b+
      2072*(4194300+t)+5000*(n+m+v)≤23572000000+5000*13000 ∧
    9176*1478741+312*(2097152-n-m-v-e)+2300*v+10346*J-1+8288*z+6224*n+6640*b+
      2072*(4194300+t)+15392*(n+m+v)≤23615000000+15392*13000:=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro B bp hp
    linarith
  all_goals linarith

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 25000000
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51
theorem tightPrice44 (t n m v e b u z i a J l gap hG limit:ℤ)
    (gs:gap≤limit) (gb:limit≤b)
    (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
    (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a) (hm:a≤ i)
    (jp:0≤ J) (jn:J≤ m) (jt:J≤ z) (ln:0≤ l) (lm:l≤ n) (gn:0≤ gap)
    (big:2097163+11*v≤ 7*t+8*(n+m))
    (small:1000*t+1310*(2*n+m)≤ 303070000+1195*v)
    (cap:12*b+3*u+18*z+18*i+2*a+11*v+5*J+5*hG≤7*t-2097166+8*(n+m))
    (off:ℤ) (op:0≤ off)
    (wide:12*b+3*u+18*z+18*i+2*a+10*v+off+5*J+5*hG≤7*t-2097166+8*(n+m))
    (du:u≤ b) (jG:J≤ hG) (gT:hG≤ z)
    (τ E tags:ℤ)
    (tl:1000000*t+2417031*n+1208394*m-1109437*v-74473*τ+29000*(tags-v)<280550000000)
    (dτ:τ+4*z+4*i+a≤ t) (dE:E≤7*t-2097166+8*(n+m)-8*v) (hE:3*v≤ E)
    (t0:0≤ tags) (foldcredit:285900≤ t→t≤308000→b≤2030→z≤1000→i≤1000→b+z≤2030 →
       613947644+4800*v+2800*off+26258*i+19860*b+4514*u+46806*z+5234*hG+13964*n+18244*J <
         2208*t+868*m+8160*limit →
       22*(n+J)+8*(u+z)+z+5≤36800 →
       22*(n+J)+8*(u+z)+z+5+t+4*n+2*m+2*J+4*b+u+35*z≤120000+241923 →
       10*n+6*m+10*J≤76000 →
       2400*t+26200*n+6840*m+51042*(b+z-limit)+30281*i+36200*J<806795425 →
       2400*t+26200*n+13320*m+51042*(b+z-limit)+30281*i+36200*J<879795425 →
       9600*t+116400*n+29680*m+243202*(b+z-limit)+138321*i+156400*J<3371089025 →
       2400*t+30000*n+15600*m+64000*(b+z-limit)+36000*i+40000*J<969064800 →
       98000*t+155720*n+128003*m+2000*tags+43435*J <
         29663472600+148000*v+78500*b+129500*z+120250*i →
       101390*t+165208*n+130938*m+2000*tags+82540*J <
         30702298400+148000*v+50000*b+101000*z+113795*i →
       False)
    (gate:(100000000*t+136891850*n+130236400*m+242815300*J+150279610*z+165600000*i+84298*(6224*l)≤
      30293500000000+120076010*v∧b≤36) ∨
      (100000000*t+136891850*n+130236400*m+214015300*J+139079610*z+149000000*i+84298*(6224*l)≤
      30293500000000+120076010*v∧gap=b) ∨
      (36≤ b∧100000000*t+136891850*n+130236400*m+242815300*J+150279610*z+165600000*i+
      84298*(6224*l+6640*b-5312*gap)≤ 30293500000000+120076010*v+2783000000+415500000*b)):
    325223020740072-1085524375*t-3997480318*n-1330000000*m+1302626789*v+
      7000000*(n+m+v)+8223387500*b+9665000000*z+8578710000*i+1086000000*u+
      8451200000*(400+l+J)≤ 1352000000*(z-hG)+5100000000000+12460000000*gap+2783000000*J:=by
  by_contra bad
  rcases gate with ⟨g,h⟩|⟨g,h⟩|⟨h,g⟩
  all_goals apply foldcredit <;> linarith
#print axioms tightPrice44
end ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51
end
