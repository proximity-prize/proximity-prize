import ProximityPrize.SubmissionBinaryLower.HotBase73
import ProximityPrize.SubmissionBinaryLower.FlexActive60
import ProximityPrize.SubmissionBinaryLower.GainShape68
set_option Elab.async false
set_option linter.all false
section UnitLedgerShape68
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
open ub2
open ucD.uc3
open ucu (nativeExceptional)
def ukD (D:ubN) (t:K[X]) (gain o d i β:ℕ):Prop:=
 ueX.uiv.Exc73.ugR (D.W_F-5242874) D.n0 D.n1 D.n3 0 (ucL D t) t.natDegree gain o d i β (nativeExceptional D)
def kWu (D:ubN) (t:K[X]) (db ix:ℕ):Prop:=
 806967*D.n0+855000*D.n3+223172622531<=704295*(D.W_F-5242874)+711783*D.n1+2568375*db+921600*t.natDegree+544410*ix+1753830*ucL D t+3868830*D.n0
def kWw (D:ubN) (t:K[X]) (db ix:ℕ) (lite:Bool) (loss gap:ℕ):Prop:=
 ¬ukD D t (5580*loss+(5*ub7.ufN.ufI lite*db-4*ub7.ufN.ufI lite*gap)) 1 (ub7.ufN.ue2 lite db) ix 0
structure Bound68 (D:ubN) (t:K[X]) (db ix:ℕ) (lite:Bool):Prop where
 fee:382*nativeExceptional D+8800*t.natDegree+5580*D.n0+10210*db<=212900000
 counts73:D.n0+D.n1+D.n3<=102047/\nativeExceptional D<=397000
 eff:7200*1476900+382*2097152+1400*D.n3+12322*ucL D t+8800*t.natDegree+
  5580*D.n0+10210*db+2200*(D.W_F-1048574)<=21805000000+1+382*(D.n0+D.n1+D.n3)
 mid:7200*1476900+382*2097152+1400*D.n3+12322*ucL D t+8800*t.natDegree+
  5580*D.n0+10210*db+2200*(D.W_F-1048574)+4000*(D.n0+D.n1+D.n3)<=
  21980000000+1+382*(D.n0+D.n1+D.n3)+4000*13000
 blend:7200*1476900+382*2097152+1400*D.n3+12322*ucL D t+8800*t.natDegree+
  5580*D.n0+10210*db+2200*(D.W_F-1048574)+13028*(D.n0+D.n1+D.n3)<=
  22225000000+1+382*(D.n0+D.n1+D.n3)+13028*13000
def kWx (D:ubN) (t:K[X]) (db ix:ℕ) (cut U:K[X]) (lite:Bool) (packet:ℕ->ℕ->Prop) (loss gap:ℕ):Prop:=
 (36<db/\kWu D t db ix)/\gap<db/\ukD D t (5580*loss+((5*ub7.ufN.ufI lite+1960)*db-(4*ub7.ufN.ufI lite+1960)*gap)) 4 (ub7.ufN.ue2 lite db) ix 0/\
 ∀l c:ℕ,l<=D.n0->c<=db-> ¬udI.Ledger.uij D cut t U ix (2161+l+ucL D t) c 502 →
 ¬ukD D t (5580*l+(5*ub7.ufN.ufI lite*db-4*ub7.ufN.ufI lite*c)) 4 (ub7.ufN.ue2 lite db) ix 0 →
 ∀c₀ l₀:ℕ,c₀<=c-> ¬ukD D t (5580*l₀+(5*ub7.ufN.ufI lite*db-4*ub7.ufN.ufI lite*c₀)) 4 (ub7.ufN.ue2 lite db) ix 0 →
 packet c₀ ((5*(D.n0-l)+8*(c-c₀))/8)/\(ukD D t (5580*l+(5*ub7.ufN.ufI lite*db-4*ub7.ufN.ufI lite*c)) 1 (ub7.ufN.ue2 lite db) ix 0->6245332526+18050038*db+180214160*c<=180214160*db)
structure Ledger68 (D:ubN) (t:K[X]) (db du ix:ℕ) (cut U:K[X]) (eligible:ℕ->ℕ->Prop) (lite:Bool) (packet:ℕ->ℕ->Prop):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)<=29900
 small:100*db+150*t.natDegree<=970000/\t.natDegree<=5900
 few:D.n0+t.natDegree<=11800
 active:∀ (loss gap:ℕ),loss<=D.n0 →
  ¬udI.Ledger.uij D cut t U ix (2161+loss+ucL D t) gap 502->Bound68 D t db ix lite
 offer:∀ (loss gap:ℕ),loss<=D.n0->eligible loss gap →
  ((¬ukD D t (5580*loss) 0 0 ix 0)/\db<=36\/
   (¬ukD D t (5580*loss) 0 0 ix 1)/\gap=db\/
   (36<=db/\kWw D t db ix lite loss gap)) →
  udI.Ledger.uij D cut t U ix (2161+loss+ucL D t) gap 502\/
  kWx D t db ix cut U lite packet loss gap
structure JoinedLedger68 (D:ubN) (t:K[X]) (db du ix:ℕ) (cut U:K[X]) (eligible:ℕ->ℕ->Prop) (lite:Bool) (packet:ℕ->ℕ->Prop):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)<=29900
 small:100*db+150*t.natDegree<=970000/\t.natDegree<=5900
 few:D.n0+t.natDegree<=11800
 branch:Ledger52 D t db du ix cut U eligible (decide (db+D.n0<=32)) packet\/Ledger68 D t db du ix cut U eligible lite packet
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitLedgerShape68
section UnitActiveShape68
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem aZ (t n m v e b u z i a J τ c:ℤ)
  (width:1000*t+1278*(2*n+m)<=316179000+1210*v) (ct:n+m+v<=102047)
  (pn:0<=n) (pm:0<=m) (pv:0<=v)
  (hn:0<=e) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
  (jp:0<=J) (jn:J<=m) (jt:J<=z)
  (big:2097163+11*v<=7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)<=317102000+1197*v)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J<=7*t-2097166+8*(n+m))
  (de:τ+4*z+4*i+a<=t) (ec:e<=c)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<289730000000)
  (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<294060000000)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<294127000000):
  n+m+v<=102047/\3*(b+z+i)+2*(n+z)<=29900/\100*b+150*z<=970000/\n+z<=11800:=by
 refine ⟨?_,?_,?_,?_⟩<;>linarith
theorem aY (t n m v e b u z i a J:ℤ)
  (pn:0<=n) (pm:0<=m) (pv:0<=v)
  (hn:0<=e) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
  (jp:0<=J) (jn:J<=m) (jt:J<=z)
  (upz:1000*t+1278*(2*n+m)<=316179000+1210*v)
  (big:2097163+11*v<=7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)<=317102000+1197*v)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J<=7*t-2097166+8*(n+m))
  (τ c:ℤ) (hot:30300000+14*c+46*v<=100*t+430*b+400*(z+i)) (ct:n+m+v<=102047) (de:τ+4*z+4*i+a<=t) (ec:e<=c)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<289730000000)
  (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<294060000000)
  (ra:1000000*t+2475327*n+1237537*m-1099190*v-63112*τ+48622*(c-v)<299964829916)
  (rb:1000000*t+2449384*n+1224559*m-1102810*v-68473*τ+40456*(c-v)<296958527100)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<294127000000):
  e<=397000/\z<=5900/\382*e+8800*z+5580*n+10210*b<=212900000/\
  7200*1476900+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10210*b+
   2200*(4194300+t)<=21805000000/\
  7200*1476900+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10210*b+
   2200*(4194300+t)+4000*(n+m+v)<=21980000000+4000*13000/\
  (820250000*n+5020000000000+2580250000*J<=
    330408028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+8100000000*(2161+n+J) →
  7200*1476900+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10210*b+
   2200*(4194300+t)+13028*(n+m+v)<=22225000000+13028*13000):=by
 refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
 intro unpaid
 linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ubr ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2000000
variable {s:ubh D} {t:K[X]}
section
open ucD.uc3 ubr.LinearJet.Pencil.Reduced.uez
open ucl
open ucu (nativeExceptional)
theorem kWy (unpaid:ui1 s) (tp:uh7 D t)
  (r U:K[X]) (i:ℕ) (a8:30300000+14*(YP9 D).card+46*D.n3<=100*cost D+430*r.natDegree+400*(t.natDegree+i)) (jG:ucL D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:uj3 D i)
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(ucL D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
  D.n0+D.n1+D.n3<=102047/\
  3*(r.natDegree+t.natDegree+i)+2*(D.n0+t.natDegree)<=29900/\
  (100*r.natDegree+150*t.natDegree<=970000/\t.natDegree<=5900)/\D.n0+t.natDegree<=11800/\
  (∀loss gap:ℕ,loss<=D.n0→
   ¬udI.Ledger.uij D r t U i (2161+loss+ucL D t) gap 502→
   Bound68 D t r.natDegree i false):=by
 have mp:=unpaid.mu63
 have ct:=unpaid.all60.2.1
 obtain ⟨fr,_,bad,high,short,_,wd,tail,ra,rb,_⟩:=unpaid
 unfold cost wY at wd mp
 have bonus:1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<294060000000:=by
  by_contra! paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  right
  left
  omega
 have en:=err_le D
 rw[err_eq] at en
 have lo:=D.hWF_lo
 have jn:=unK D t
 have jt:=ulf D tp.tn
 unfold cost at high short cap a8
 rw[show wY=1048575 from rfl] at high short lo cap a8
 have hi:2097163+11*(D.n3:ℤ)<=7*((D.W_F:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1):=by clear * - high lo;lia
 have sh:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+D.n1)<=317102000+1197*(D.n3:ℤ):=by clear * - short lo;lia
 have cp:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(ucL D t:ℤ)<=7*((D.W_F:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear * - cap lo jG;lia
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.charges
 have ht:=ubr.LinearJet.Pencil.u7o (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 obtain ⟨_,rm,sm,few⟩:=aZ ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t) (denominator (D.gj 2)).natDegree (YP9 D).card
  (by clear * - wd lo;omega) (by clear * - ct;omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  hi sh cp
  (by clear * - ht rt;unfold uhK;lia) (by exact_mod_cast en) (by clear * - mp lo;lia) bonus (by clear * - tail;omega)
 obtain ⟨a9,zt,fee,eff,mid,blend⟩:=aY ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  (by clear * - wd lo;lia) hi sh cp (denominator (D.gj 2)).natDegree (YP9 D).card
  (by clear * - a8 lo;lia) (by clear * - ct;omega)
  (by clear * - ht rt;unfold uhK;lia) (by exact_mod_cast en) (by clear * - mp lo;lia) bonus (by clear * - ra;omega) (by clear * - rb;omega) (by clear * - tail;omega)
 refine ⟨by clear * - ct;omega,by clear * - rm;lia,by clear * - sm zt;lia,by clear * - few;lia,?_⟩
 intro loss gap hl unpaid65
 have a7:820250000*(D.n0:ℤ)+5020000000000+2580250000*ucL D t<=
    330408028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*D.n0-1420000000*D.n1+1329750000*D.n3+
    7000000*((D.n0:ℤ)+D.n1+D.n3)+8000000000*r.natDegree+9500000000*t.natDegree+
    8400000000*i+1100000000*U.natDegree+8100000000*(2161+(D.n0:ℤ)+ucL D t):=by
  unfold udI.Ledger.uij at unpaid65
  clear * - unpaid65 hl
  lia
 specialize blend a7
 refine ⟨by exact_mod_cast fee,by clear * - ct a9;omega,by clear * - lo eff;lia,
  by clear * - lo mid;lia,by clear * - lo blend;lia⟩
end
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitActiveShape68
