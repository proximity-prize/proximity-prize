import ProximityPrize.SubmissionBinaryLower.HotBase73
import ProximityPrize.SubmissionBinaryLower.FlexActive60
import ProximityPrize.SubmissionBinaryLower.GainShape68
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
section UnitLedgerShape68
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
open ub2
open ucD.uc3
open ueX.uiv (ugR)
open ucu (sK)
def ukD (D:Mt) (t:K[X]) (APy o d i β:ℕ):Prop:=
 ugR (D.Mg-5242874) D.n0 D.n1 D.n3 0 (YX D t) t.natDegree APy o d i β
def DUS (D:Mt) (t:K[X]) (APy o d i β:ℕ):Prop:=
 ueX.uiv.Exc73.ugR (D.Mg-5242874) D.n0 D.n1 D.n3 0 (YX D t) t.natDegree APy o d i β (sK D)
def GXL (D:Mt) (t:K[X]) (APy o d i β:ℕ):Prop:=
 ukD D t APy o d i β \/o<=1/\ (DUS D t APy o d i β \/ukD D t 0 0 0 i β)
def GXl (D:Mt) (t:K[X]) (db ix:ℕ):Prop:=
 681732*D.n0+878625*D.n3+227505235041<=723240*(D.Mg-5242874)+758268*D.n1+2297025*db+675900*t.natDegree+399870*ix+1575585*YX D t+3617460*D.n0
def JsP (D:Mt) (t:K[X]) (db ix:ℕ) (ABI:Bool) (XC O1:ℕ):Prop:=
 ¬ukD D t (5580*XC+(5*ub7.ufN.ufI ABI*db-4*ub7.ufN.ufI ABI*O1)) 1 (ub7.ufN.ue2 ABI db) ix 0/\
 (¬DUS D t (5580*XC+(5*ub7.ufN.ufI ABI*db-4*ub7.ufN.ufI ABI*O1)) 1 (ub7.ufN.ue2 ABI db) ix 0/\ ¬ukD D t 0 0 0 ix 0 \/
  GXl D t db ix/\ ¬ukD D t (5580*XC+((5*ub7.ufN.ufI ABI+2*ub7.Graph.k76 (db+2*D.n0))*db-(4*ub7.ufN.ufI ABI+2*ub7.Graph.k76 (db+2*D.n0))*O1)) 4 (ub7.ufN.ue2 ABI db) ix 0)
theorem ukD.uAnG {D:Mt} {t:K[X]} {B o d i β:ℕ}
  (h:ukD D t B o d i β) (tn:t≠0):
  31804755540176+121346493*D.n3<=
   100000000*(D.Mg-5242874)+130003752*D.n0+125922976*D.n1+478575429*t.natDegree+
   226996932*i+91946*B:=by
 have jt:=ulf D tn
 unfold ukD ugR at h
 split_ifs at h<;>omega
structure EXQ (D:Mt) (t:K[X]) (db ix:ℕ) (ABI:Bool):Prop where
 Ic6:db<=10664
 IuW:5506874<=D.Mg
 Au9:∀ B o d β:ℕ,ukD D t B o d ix β ->
  B<=5580*D.n0+10210*db+4000000 ->
  382*(D.n0+D.n1+D.n3+sK D)<=382*293000+B+8800*t.natDegree
 B3F:8800*t.natDegree<=65300000 \/
  2200*(D.Mg-5242874+4*D.n0+2*D.n1)+8800*t.natDegree<=2200*(235680+2*D.n3)+248000000
 pass:31804755540176+121346493*D.n3+175000000000+545000000*db+1+91946*(8800*t.natDegree)<=
   100000000*(D.Mg-5242874)+130003752*D.n0+125922976*D.n1+190561562*t.natDegree+91946*65300000 \/
   31804755540176+121346493*D.n3+175000000000+545000000*db+1+91946*(8800*t.natDegree)+91946*(2200*(D.Mg-5242874+4*D.n0+2*D.n1))<=
   100000000*(D.Mg-5242874)+130003752*D.n0+125922976*D.n1+190561562*t.natDegree+91946*(2200*(235680+2*D.n3)+248000000)
 GUQ:D.n0+D.n1+D.n3<=112051/\ sK D<=300000
 eff:7200*1476660+382*2097152+1400*D.n3+12322*YX D t+8800*t.natDegree+
  5580*D.n0+10210*db+4000000+2200*(D.Mg-1048574)<=21805000000+1+382*(D.n0+D.n1+D.n3)
 mid:7200*1476660+382*2097152+1400*D.n3+12322*YX D t+8800*t.natDegree+
  5580*D.n0+10210*db+4000000+2200*(D.Mg-1048574)+4000*(D.n0+D.n1+D.n3)<=
  21980000000+1+382*(D.n0+D.n1+D.n3)+4000*13000
 Bme:7200*1476660+382*2097152+1400*D.n3+12322*YX D t+8800*t.natDegree+
  5580*D.n0+10210*db+4000000+2200*(D.Mg-1048574)+13028*(D.n0+D.n1+D.n3)<=
  22225000000+1+382*(D.n0+D.n1+D.n3)+13028*13000
theorem LJW (d n db:ℕ) (ABI:Bool) (dd:d<=db) (Kw:db<=10664):
   ueX.uiv.DoD (ub7.ufN.ue2 ABI d) n<=175000000000+545000000*db/\
   ub7.ufN.ue2 ABI d<=db:=by
 have e:ub7.ufN.ue2 ABI d=d:=by unfold ub7.ufN.ue2;split_ifs<;>omega
 rw[e]
 refine ⟨?_,dd⟩
 unfold ueX.uiv.DoD
 split_ifs<;>omega
theorem EXQ.reduce {D:Mt} {t:K[X]} {db B o d i β:ℕ} {ABI:Bool}
  (h:EXQ D t db i ABI) (ps:ukD D t B o (ub7.ufN.ue2 ABI d) i β)
  (op:o<=4) (dd:d<=db):
  ∃C:ℕ,C<=B/\ukD D t C o (ub7.ufN.ue2 ABI d) i β/\
   (8800*t.natDegree+C<=65300000 \/
    2200*(D.Mg-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+C<=2200*(235680+2*D.n3)+248000000):=by
 let DzM:=max 65300000 ((2200*(235680+2*D.n3)+248000000)-(2200*(D.Mg-5242874+4*D.n0+2*D.n1)))
 have hp:=h.pass
 have Kw:=h.Ic6
 have ht:=h.B3F
 by_cases ok:8800*t.natDegree+B<=DzM
 .exact ⟨B,le_rfl,ps,by unfold DzM at*;omega⟩
 refine ⟨DzM-8800*t.natDegree,by omega,?_,by unfold DzM at*;omega⟩
 unfold DzM at*
 obtain ⟨Itu,dd77⟩:=LJW d D.n0 db ABI dd Kw
 unfold ukD ugR
 split_ifs<;>omega
theorem EXQ.refused {D:Mt} {t:K[X]} {db B o d i β:ℕ} {ABI:Bool}
  (h:EXQ D t db i ABI) (ps:¬ukD D t B o (ub7.ufN.ue2 ABI d) i β)
  (op:o<=4) (dd:d<=db):
   (8800*t.natDegree+B<=65300000 \/
    2200*(D.Mg-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+B<=2200*(235680+2*D.n3)+248000000):=by
 have hp:=h.pass
 have Kw:=h.Ic6
 obtain ⟨Itu,dd77⟩:=LJW d D.n0 db ABI dd Kw
 unfold ukD ugR at ps
 split_ifs at hp ps<;>omega
def JiH (D:Mt) (t:K[X]) (db ix:ℕ) (MG U:K[X]) (ABI:Bool) (AK2:ℕ->ℕ->Prop) (XC O1:ℕ):Prop:=
 (36<db/\ GXl D t db ix)/\ O1<db/\ ukD D t (5580*XC+((5*ub7.ufN.ufI ABI+2*ub7.Graph.k76 (db+2*D.n0))*db-(4*ub7.ufN.ufI ABI+2*ub7.Graph.k76 (db+2*D.n0))*O1)) 4 (ub7.ufN.ue2 ABI db) ix 0/\
 ∀l c:ℕ,l<=D.n0 ->c<=db->¬udI.AOj.uij D MG t U ix (2401+l+YX D t) c 504 ->
 ¬ukD D t (5580*l+(5*ub7.ufN.ufI ABI*db-4*ub7.ufN.ufI ABI*c)) 4 (ub7.ufN.ue2 ABI db) ix 0 ->
 ∀AF5 l₀:ℕ,AF5<=c->¬ukD D t (5580*l₀+(5*ub7.ufN.ufI ABI*db-4*ub7.ufN.ufI ABI*AF5)) 4 (ub7.ufN.ue2 ABI db) ix 0 ->
 AK2 AF5 ((5*(D.n0-l)+8*(c-AF5))/8)/\ (ukD D t (5580*l+(5*ub7.ufN.ufI ABI*db-4*ub7.ufN.ufI ABI*c)) 1 (ub7.ufN.ue2 ABI db) ix 0 ->ueX.uiv.DoD db D.n0+91946*(2*ub7.Graph.k76 (db+2*D.n0))*c<5571797544+542502890*db+91946*(2*ub7.Graph.k76 (db+2*D.n0))*db)
def Ihr (D:Mt) (t:K[X]) (db ix:ℕ) (MG U:K[X]) (eligible:ℕ->ℕ->Prop):Prop:=
 ∃l₁ c₁:ℕ,l₁<=D.n0/\eligible l₁ c₁/\
  ¬udI.AOj.uij D MG t U ix (2401+l₁+YX D t) c₁ 504/\
  ¬ukD D t (5580*l₁+(5250*db-4200*c₁)) 1 (db*59/100+1) ix 0
structure Flk (D:Mt) (t:K[X]) (db du ix:ℕ) (MG U:K[X]) (eligible:ℕ->ℕ->Prop) (ABI:Bool) (AK2:ℕ->ℕ->Prop):Prop where
 vK:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)<=32706
 small:100*db+150*t.natDegree<=1066384/\t.natDegree<=6388
 few:D.n0+t.natDegree<=12937
 active:∀ (XC O1:ℕ),XC<=D.n0 ->
  ¬udI.AOj.uij D MG t U ix (2401+XC+YX D t) O1 504->EXQ D t db ix ABI
 CdF:∀ (XC O1:ℕ),XC<=D.n0 ->eligible XC O1 ->
  (36<db->O1<db->Ihr D t db ix MG U eligible)->
  ((¬ukD D t (5580*XC) 0 0 ix 0/\¬DUS D t (5580*XC) 0 0 ix 0)/\db<=36 \/
   (¬ukD D t (5580*XC) 0 0 ix 1/\¬DUS D t (5580*XC) 0 0 ix 1)/\O1=db \/
   (36<=db/\JsP D t db ix ABI XC O1/\(ABI=false ->DPW D t db XC O1))) ->
  udI.AOj.uij D MG t U ix (2401+XC+YX D t) O1 504 \/
  JiH D t db ix MG U ABI AK2 XC O1
structure IZy (D:Mt) (t:K[X]) (db du ix:ℕ) (MG U:K[X]) (eligible:ℕ->ℕ->Prop) (ABI:Bool) (AK2:ℕ->ℕ->Prop):Prop where
 vK:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)<=32706
 small:100*db+150*t.natDegree<=1066384/\t.natDegree<=6388
 few:D.n0+t.natDegree<=12937
 branch:Flj D t db du ix MG U eligible (decide (db+D.n0<=32)) AK2 \/Flk D t db du ix MG U eligible ABI AK2
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitLedgerShape68
section UnitActiveShape68
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem SOI (t n m v e b u z i a J τ c:ℤ)
  (width:1000*t+1278*(2*n+m)<=317876000+1210*v) (ct:n+m+v<=112051)
  (pn:0<=n) (pm:0<=m) (pv:0<=v)
  (hn:0<=e) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
  (jp:0<=J) (jn:J<=m) (jt:J<=z)
  (Qm:2097163+11*v<=7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)<=318958000+1197*v)
  (Kw:12*b+7*u+18*z+18*i+2*a+11*v+5*J<=7*t-2097166+8*(n+m))
  (de:τ+4*z+4*i+a<=t) (ec:e<=c)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<291180000000)
  (AB3:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<295767000000)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<295936000000):
  n+m+v<=112051/\3*(b+z+i)+2*(n+z)<=32706/\100*b+150*z<=1066384/\n+z<=12937:=by
 refine ⟨?_,?_,?_,?_⟩<;>linarith
theorem O4r (t n m v e b u z i a J:ℤ) (hot:264000<=t)
  (pn:0<=n) (pm:0<=m) (pv:0<=v)
  (hn:0<=e) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
  (jp:0<=J) (jn:J<=m) (jt:J<=z)
  (upz:1000*t+1278*(2*n+m)<=317876000+1210*v)
  (Qm:2097163+11*v<=7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)<=318958000+1197*v)
  (Kw:12*b+7*u+18*z+18*i+2*a+11*v+5*J<=7*t-2097166+8*(n+m))
  (τ c:ℤ) (de:τ+4*z+4*i+a<=t) (ec:e<=c)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<291180000000)
  (AB3:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<295767000000)
  (ra:1000000*t+2475327*n+1237537*m-1099190*v-63112*τ+48622*(c-v)<301950604977)
  (rb:1000000*t+2449384*n+1224559*m-1102810*v-68473*τ+40456*(c-v)<298882831443)
  (Ead:1000000*t+2703115*n+1351504*m+190079*v-13118*τ+514859*(c-v)<443540660125)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<295936000000):
  e<=300000/\ z<=6388/\ (∀B:ℤ,0<=B ->B<=5580*n+10210*b+4000000 ->
   31804755540176+121346493*v<=100000000*t+130003752*n+125922976*m+478575429*z+
    226996932*i+91946*B ->382*(n+m+v+e)<=382*293000+B+8800*z)/\
  (8800*z<=65300000 \/
   2200*(t+4*n+2*m)+8800*z<=2200*(235680+2*v)+248000000)/\
  (31804755540176+121346493*v+175000000000+545000000*b+1+91946*(8800*z)<=
   100000000*t+130003752*n+125922976*m+190561562*z+91946*65300000 \/
  31804755540176+121346493*v+175000000000+545000000*b+1+91946*(8800*z)+91946*(2200*(t+4*n+2*m))<=
   100000000*t+130003752*n+125922976*m+190561562*z+91946*(2200*(235680+2*v)+248000000))/\
  7200*1476660+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10210*b+4000000+
   2200*(4194300+t)<=21805000000/\
  7200*1476660+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10210*b+4000000+
   2200*(4194300+t)+4000*(n+m+v)<=21980000000+4000*13000/\
  (820250000*n+5040000000000+2580250000*J<=
    330408028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+8100000000*(2401+n+J) ->
  7200*1476660+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10210*b+4000000+
   2200*(4194300+t)+13028*(n+m+v)<=22225000000+13028*13000):=by
 refine ⟨by linarith,by linarith,?_,?_,?_,?_,?_,?_⟩
 .intro B bp Ex5 hp
  linarith
 .exact .inl (by linarith)
 .apply or_iff_not_imp_left.mpr
  intro neg
  linarith
 all_goals first | linarith | intro h;linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open Wz ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2000000
variable {s:Ra D} {t:K[X]}
section
open ucD.uc3 Wz.vP.AAA.Reduced.uez
open ucl
open ucu (sK)
theorem Rg3 (hot:264000<=cost D) (A9E:ui1 s) (tp:uh7 D t)
  (r U:K[X]) (i:ℕ) (jG:YX D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:uj3 D i)
  (Kw:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(YX D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
  D.n0+D.n1+D.n3<=112051/\
  3*(r.natDegree+t.natDegree+i)+2*(D.n0+t.natDegree)<=32706/\
  (100*r.natDegree+150*t.natDegree<=1066384/\t.natDegree<=6388)/\D.n0+t.natDegree<=12937/\
  (∀XC O1:ℕ,XC<=D.n0->
   ¬udI.AOj.uij D r t U i (2401+XC+YX D t) O1 504->
   EXQ D t r.natDegree i false):=by
 have mp:=A9E.C2Y
 have ct:=A9E.all60.2.1
 obtain ⟨fr,_,KG,high,short,_,wd,tail,ra,rb,_,_,_,Ead,_⟩:=A9E
 unfold cost wY at wd mp
 have AB3:1000000*((D.Mg:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((Px (D.gj 2)).natDegree:ℤ)<295767000000:=by
  by_contra! RA
  apply KG
  unfold ujH
  iterate 9 right
  left
  right
  left
  omega
 have en:=LWj D
 rw[Ik6] at en
 have lo:=D.ARc
 have jn:=unK D t
 have jt:=ulf D tp.tn
 unfold cost at high short Kw hot
 rw[show wY=1048575 from rfl] at high short lo Kw hot
 have hi:2097163+11*(D.n3:ℤ)<=7*((D.Mg:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1):=by clear * - high lo;lia
 have sh:1000*((D.Mg:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+D.n1)<=318958000+1197*(D.n3:ℤ):=by clear * - short lo;lia
 have cp:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(YX D t:ℤ)<=7*((D.Mg:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear * - Kw lo jG;lia
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.Au5
 have ht:=Wz.vP.AAA.u7o (D:=D) (tP:=t) ⟨a0,e0⟩
 have rt:=H.1
 obtain ⟨_,rm,sm,few⟩:=SOI ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 (sK D) r.natDegree U.natDegree t.natDegree i (uhK D i) (YX D t) (Px (D.gj 2)).natDegree (AYU D).card
  (by clear * - wd lo;omega) (OB ct)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  hi sh cp
  (by clear * - ht rt;unfold uhK;lia) (by exact_mod_cast en) (by clear * - mp lo;lia) AB3 (OB tail)
 obtain ⟨ne73,zt,ma,tl,ps,eff,mid,Bme⟩:=O4r ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 (sK D) r.natDegree U.natDegree t.natDegree i (uhK D i) (YX D t) (by clear * - hot lo;lia)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  (by clear * - wd lo;lia) hi sh cp (Px (D.gj 2)).natDegree (AYU D).card
  (by clear * - ht rt;unfold uhK;lia) (by exact_mod_cast en) (by clear * - mp lo;lia) AB3 ra rb Ead (OB tail)
 refine ⟨OB ct,by clear * - rm;lia,by clear * - sm zt;lia,by clear * - few;lia,?_⟩
 intro XC O1 hl unpaid65
 have Hab:820250000*(D.n0:ℤ)+5040000000000+2580250000*YX D t<=
    330408028000000-1100000000*((D.Mg:ℤ)-5242874)-3050000000*D.n0-1420000000*D.n1+1329750000*D.n3+
    7000000*((D.n0:ℤ)+D.n1+D.n3)+8000000000*r.natDegree+9500000000*t.natDegree+
    8400000000*i+1100000000*U.natDegree+8100000000*(2401+(D.n0:ℤ)+YX D t):=by
  unfold udI.AOj.uij at unpaid65
  have nb:(0:ℤ)<=udI.AOj.BNY D r t U i D.n0 11:=by unfold udI.AOj.BNY;split;exact le_rfl;exact le_max_left _ _
  clear * - unpaid65 hl nb
  lia
 specialize Bme Hab
 refine ⟨by clear * - sm;lia,by clear * - lo hot;lia,?_,by clear * - lo tl;lia,by clear * - lo ps;lia,by clear * - ct ne73;omega,by clear * - lo eff;lia,
  by clear * - lo mid;lia,by clear * - lo Bme;lia⟩
 intro B o d β pass Ex5
 have h:=pass.uAnG tp.tn
 specialize ma B (Int.natCast_nonneg _) (by exact_mod_cast Ex5) (by clear * - lo h;lia)
 exact_mod_cast ma
end
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitActiveShape68
