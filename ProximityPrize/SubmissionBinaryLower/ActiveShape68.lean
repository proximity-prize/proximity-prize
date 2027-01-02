import ProximityPrize.SubmissionBinaryLower.ChoiceJet80
import ProximityPrize.SubmissionBinaryLower.PayShape68
import ProximityPrize.SubmissionBinaryLower.HotBase73
import ProximityPrize.SubmissionBinaryLower.FlexActive60
set_option Elab.async false
set_option linter.all false
section UnitLedgerShape68
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl lY Fl ubQ
open ufC jZ BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
open ub2
open Ew.Ns
open ueX.uiv (ugR)
open Ef (HV)
def ukD(D:kA)(t:K[X])(axe o d i β:ℕ):Prop:=
 ugR (D.W_F-5242874) D.n0 D.n1 D.n3 0 (Df D t) t.natDegree axe o d i β
def bgI(D:kA)(t:K[X])(axe o d i β:ℕ):Prop:=
 ueX.uiv.aA3.ugR (D.W_F-5242874) D.n0 D.n1 D.n3 0 (Df D t) t.natDegree axe o d i β (HV D)
def cUc(D:kA)(t:K[X])(axe o d i β:ℕ):Prop:=
 ukD D t axe o d i β \/ o<=1/\(bgI D t axe o d i β \/ ukD D t 0 0 0 i β)
def cUT(D:kA)(t:K[X])(db ix:ℕ):Prop:=
 797967*D.n0+878625*D.n3+223678764711<=712170*(D.W_F-5242874)+720783*D.n1+2554875*db+901350*t.natDegree+524160*ix+1748205*Df D t+3868830*D.n0
noncomputable def aXc (D:kA)(t:K[X])(db ix:ℕ):ℕ:=
 Jet80.pick (↑(D.W_F-5242874:ℕ)) D.n0 D.n1 D.n3 db t.natDegree ix (Df D t)
def bAB(w db c:ℕ):ℕ:=5*Jet80.PI w*db-4*Jet80.PI w*c
def aZB(w db c:ℕ):ℕ:=(5*Jet80.PI w+2*Jet80.rate w)*db-(4*Jet80.PI w+2*Jet80.rate w)*c
def aXh(D:kA)(t:K[X])(db ix B:ℕ):Prop:=
 Jet80.pay (aXc D t db ix) (↑(D.W_F-5242874:ℕ)) D.n0 D.n1 D.n3 db t.natDegree ix (Df D t) B
def ery(D:kA)(t:K[X])(db ix:ℕ):Prop:=
 Jet80.ready (aXc D t db ix) (↑(D.W_F-5242874:ℕ)) D.n0 D.n1 D.n3 db t.natDegree ix (Df D t)
theorem aXh.mono{D:kA}{t:K[X]}{db ix B C:ℕ}
 (le:B<=C)(h:aXh D t db ix B):aXh D t db ix C:=by
 unfold aXh Jet80.pay at *
 split_ifs at *<;>omega
def fwD(D:kA)(t:K[X])(db ix:ℕ)(lite:Bool)(Di gap:ℕ):Prop:=
 ¬ukD D t (5580*Di+(5*DC.ufN.ufI lite*db-4*DC.ufN.ufI lite*gap)) 1 (DC.ufN.ue2 lite db) ix 0 /\
 (¬bgI D t (5580*Di+(5*DC.ufN.ufI lite*db-4*DC.ufN.ufI lite*gap)) 1 (DC.ufN.ue2 lite db) ix 0 /\ ¬ukD D t 0 0 0 ix 0 \/
  cUT D t db ix /\ ¬aXh D t db ix (5580*Di+aZB (aXc D t db ix) db gap))
theorem ukD.fwH{D:kA}{t:K[X]}{B o d i β:ℕ}
  (h:ukD D t B o d i β)(tn:t≠0):
  31962990000000+121346493*D.n3 <=
   100000000*(D.W_F-5242874)+130003752*D.n0+125922976*D.n1+478575429*t.natDegree+
   226996932*i+91946*B:=by
 have jt:=ulf D tn
 unfold ukD ugR at h
 split_ifs at h<;>omega
structure bGH (D:kA)(t:K[X])(db ix:ℕ)(lite:Bool):Prop where
 degreeMax:db<=11650
 hot76:5515374<=D.W_F
 aZL:∀ B o d β:ℕ,ukD D t B o d ix β ->
  B<=5580*D.n0+10710*db+5520000 ->
  382*(D.n0+D.n1+D.n3+HV D)<=382*293000+B+8800*t.natDegree
 bbW:8800*t.natDegree<=72100000 \/
  2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree<=2200*(234963+2*D.n3)+261100000
 pass:31962990000000+121346493*D.n3+175000000000+555000000*db+1+91946*(8800*t.natDegree) <=
   100000000*(D.W_F-5242874)+130003752*D.n0+125922976*D.n1+190561562*t.natDegree+91946*72100000 \/
   31962990000000+121346493*D.n3+175000000000+555000000*db+1+91946*(8800*t.natDegree)+91946*(2200*(D.W_F-5242874+4*D.n0+2*D.n1)) <=
   100000000*(D.W_F-5242874)+130003752*D.n0+125922976*D.n1+190561562*t.natDegree+91946*(2200*(234963+2*D.n3)+261100000)
 counts73:D.n0+D.n1+D.n3<=122083/\HV D<=300400
 eff:7200*1476421+382*2097152+1400*D.n3+12322*Df D t+8800*t.natDegree+
  5580*D.n0+10710*db+5520000+2200*(D.W_F-1048574)<=21805000000+1+382*(D.n0+D.n1+D.n3)
 mid:7200*1476421+382*2097152+1400*D.n3+12322*Df D t+8800*t.natDegree+
  5580*D.n0+10710*db+5520000+2200*(D.W_F-1048574)+4000*(D.n0+D.n1+D.n3)<=
  21800000000+1+382*(D.n0+D.n1+D.n3)+4000*13000
 blend:7200*1476421+382*2097152+1400*D.n3+12322*Df D t+8800*t.natDegree+
  5580*D.n0+10710*db+5520000+2200*(D.W_F-1048574)+13028*(D.n0+D.n1+D.n3)<=
  22281000000+1+382*(D.n0+D.n1+D.n3)+13028*13000
theorem bGH.reduce{D:kA}{t:K[X]}{db B o d i β:ℕ}{lite:Bool}
  (h:bGH D t db i lite)(ps:ukD D t B o (DC.ufN.ue2 lite d) i β)
  (op:o<=1)(dd:d<=db):
  ∃C:ℕ,C<=B/\ukD D t C o (DC.ufN.ue2 lite d) i β /\
   (8800*t.natDegree+C<=72100000 \/
    2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+C<=2200*(234963+2*D.n3)+261100000):=by
 let allowance68:=max 72100000 ((2200*(234963+2*D.n3)+261100000)-(2200*(D.W_F-5242874+4*D.n0+2*D.n1)))
 have hp:=h.pass
 have cap:=h.degreeMax
 have ht:=h.bbW
 by_cases ok:8800*t.natDegree+B<=allowance68
 ·exact⟨B,le_rfl,ps,by unfold allowance68 at *;omega⟩
 refine⟨allowance68-8800*t.natDegree,by omega,?_,by unfold allowance68 at *;omega⟩
 unfold allowance68 at *
 have dd77:DC.ufN.ue2 lite d<=db:=by unfold DC.ufN.ue2;split_ifs<;>omega
 unfold ukD ugR
 split_ifs<;>omega
theorem bGH.eyV{D:kA}{t:K[X]}{db B o d i β:ℕ}{lite:Bool}
  (h:bGH D t db i lite)(ps:¬ukD D t B o (DC.ufN.ue2 lite d) i β)
  (op:o<=1)(dd:d<=db):
   (8800*t.natDegree+B<=72100000 \/
    2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+B<=2200*(234963+2*D.n3)+261100000):=by
 have hp:=h.pass
 have cap:=h.degreeMax
 have dd77:DC.ufN.ue2 lite d<=db:=by unfold DC.ufN.ue2;split_ifs<;>omega
 unfold ukD ugR at ps
 split_ifs at hp ps<;>omega
def flW(D:kA)(t:K[X])(db ix:ℕ)(jS U:K[X])(lite:Bool)(abu:ℕ→ℕ->Prop)(Di gap:ℕ):Prop:=
 (36<db/\cUT D t db ix/\lite=false/\ery D t db ix)/\gap<db /\
 aXh D t db ix (5580*Di+aZB (aXc D t db ix) db gap) /\
 ∀l c:ℕ,l<=D.n0->c<=db-> ¬ME.UM.uij D jS t U ix (2560+l+Df D t) c (ME.UM.aCC D) ->
 ¬aXh D t db ix (5580*l+bAB (aXc D t db ix) db c) ->
 ∀c₀ l₀:ℕ,c₀<=c-> ¬aXh D t db ix (5580*l₀+bAB (aXc D t db ix) db c₀) ->
 abu c₀ ((5*(D.n0-l)+8*(c-c₀))/8)/\(ukD D t (5580*l+(5*DC.ufN.ufI lite*db-4*DC.ufN.ufI lite*c)) 1 (DC.ufN.ue2 lite db) ix 0 ->
 aXh D t db ix (5580*l+aZB (aXc D t db ix) db c))
def dCA(D:kA)(t:K[X])(db ix:ℕ)(jS U:K[X])(eligible:ℕ→ℕ->Prop):Prop:=
 ∀rate:Option Bool,∃l₁ c₁:ℕ,l₁<=D.n0/\eligible l₁ c₁/\
  ¬ME.UM.uij D jS t U ix (2560+l₁+Df D t) c₁ (ME.UM.aCC D) /\
  ¬ukD D t (5580*l₁+(5*DC.ufN.brq rate*db-4*DC.ufN.brq rate*c₁)) 1 (DC.ufN.bAE rate db) ix 0
structure cck (D:kA)(t:K[X])(db du ix:ℕ)(jS U:K[X])(eligible:ℕ→ℕ->Prop)(lite:Bool)(abu:ℕ→ℕ->Prop):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)<=35031
 small:100*db+150*t.natDegree<=1164500/\t.natDegree<=6755
 few:D.n0+t.natDegree<=14125
 active:∀ (Di gap:ℕ),Di<=D.n0 ->
  ¬ME.UM.uij D jS t U ix (2560+Di+Df D t) gap (ME.UM.aCC D)->bGH D t db ix lite
 bWO:∀ (Di gap:ℕ),Di<=D.n0->eligible Di gap ->
  (36<db->gap<db->dCA D t db ix jS U eligible)->
  ((¬ukD D t (5580*Di) 0 0 ix 0/\¬bgI D t (5580*Di) 0 0 ix 0)/\db<=36 \/
   (¬ukD D t (5580*Di) 0 0 ix 1/\¬bgI D t (5580*Di) 0 0 ix 1)/\gap=db \/
   (36<=db/\fwD D t db ix lite Di gap/\(lite=false->bh1 D t db Di gap))) ->
  ME.UM.uij D jS t U ix (2560+Di+Df D t) gap (ME.UM.aCC D) \/
  flW D t db ix jS U lite abu Di gap
structure emn (D:kA)(t:K[X])(db du ix:ℕ)(jS U:K[X])(eligible:ℕ→ℕ->Prop)(lite:Bool)(abu:ℕ→ℕ->Prop):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)<=35031
 small:100*db+150*t.natDegree<=1164500/\t.natDegree<=6755
 few:D.n0+t.natDegree<=14125
 branch:cup D t db du ix jS U eligible (decide (db+D.n0<=32)) abu\/cck D t db du ix jS U eligible lite abu
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitLedgerShape68
section UnitActiveShape68
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem l0l(t n m v e b u z i a J τ c:ℤ)
  (width:1000*t+1278*(2*n+m)<=319555000+1210*v)(ct:n+m+v<=122083)
  (pn:0<=n)(pm:0<=m)(pv:0<=v)
  (hn:0<=e)(hb:0<=b)(hu:0<=u)(hz:0<=z)(hi:0<=i)(ha:0<=a)
  (jp:0<=J)(jn:J<=m)(jt:J<=z)
  (EV:2097163+11*v<=7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)<=320796000+1197*v)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J<=7*t-2097166+8*(n+m))
  (de:τ+4*z+4*i+a<=t)(ec:e<=c)
  (cone78:1000000*t+2325379*n+1162566*m-1100485*v-89951*τ<290883000000)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<292512000000)
  (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<297478000000)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<297493000000):
  n+m+v<=122083/\3*(b+z+i)+2*(n+z)<=35031/\100*b+150*z<=1164500/\n+z<=14125:=by
 refine⟨?_,?_,?_,?_⟩<;>linarith
theorem jc5(t n m v e b u z i a J:ℤ)(hot:272500<=t)(piece81:275000<=t\/v<=10000)
  (pn:0<=n)(pm:0<=m)(pv:0<=v)
  (hn:0<=e)(hb:0<=b)(hu:0<=u)(hz:0<=z)(hi:0<=i)(ha:0<=a)
  (jp:0<=J)(jn:J<=m)(jt:J<=z)
  (upz:1000*t+1278*(2*n+m)<=319555000+1210*v)
  (EV:2097163+11*v<=7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)<=320796000+1197*v)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J<=7*t-2097166+8*(n+m))
  (τ c:ℤ)(de:τ+4*z+4*i+a<=t)(ec:e<=c)
  (cone78:1000000*t+2325379*n+1162566*m-1100485*v-89951*τ<290883000000)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<292512000000)
  (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<297478000000)
  (ra:1000000*t+2475327*n+1237537*m-1099190*v-63112*τ+48622*(c-v)<303681920112)
  (rb:1000000*t+2449384*n+1224559*m-1102810*v-68473*τ+40456*(c-v)<300476489651)
  (bSO:1000000*t+2703115*n+1351504*m+190079*v-13118*τ+514859*(c-v)<450325118832)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<297493000000):
  e<=300400/\z<=6755/\(∀B:ℤ,0<=B->B<=5580*n+10710*b+5520000 ->
   31962990000000+121346493*v<=100000000*t+130003752*n+125922976*m+478575429*z+
    226996932*i+91946*B->382*(n+m+v+e)<=382*293000+B+8800*z) /\
  (8800*z<=72100000 \/
   2200*(t+4*n+2*m)+8800*z<=2200*(234963+2*v)+261100000) /\
  (31962990000000+121346493*v+175000000000+555000000*b+1+91946*(8800*z) <=
   100000000*t+130003752*n+125922976*m+190561562*z+91946*72100000 \/
  31962990000000+121346493*v+175000000000+555000000*b+1+91946*(8800*z)+91946*(2200*(t+4*n+2*m)) <=
   100000000*t+130003752*n+125922976*m+190561562*z+91946*(2200*(234963+2*v)+261100000)) /\
  7200*1476421+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10710*b+5520000+
   2200*(4194300+t)<=21805000000 /\
  7200*1476421+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10710*b+5520000+
   2200*(4194300+t)+4000*(n+m+v)<=21800000000+4000*13000 /\
  (820250000*n+5000000000000+2580250000*J<=
    331056028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+8100000000*(2560+n+J) ->
  7200*1476421+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10710*b+5520000+
   2200*(4194300+t)+13028*(n+m+v)<=22281000000+13028*13000):=by
 refine⟨by linarith,by linarith,?_,?_,?_,?_,?_,?_⟩
 ·intro B bp capB hp
  linarith
 ·exact .inl (by linarith)
 ·apply or_iff_not_imp_left.mpr
  intro neg
  linarith
 all_goals first | linarith | intro h;rcases piece81 with hx81|hx81<;>linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ubr jZ
namespace uhr
noncomputable section
set_option maxHeartbeats 2000000
variable {s:pX D}{t:K[X]}
section
open Ew.Ns ubr.HE.Iu.NO.uez
open ucl
open Ef (HV)
theorem lgd(hot:272500<=cost D)(piece81:275000<=cost D\/D.n3<=10000)(unpaid:ui1 s)(tp:uh7 D t)
  (r U:K[X])(i:ℕ)(jG:Df D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:uj3 D i)
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(Df D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
  D.n0+D.n1+D.n3<=122083 /\
  3*(r.natDegree+t.natDegree+i)+2*(D.n0+t.natDegree)<=35031 /\
  (100*r.natDegree+150*t.natDegree<=1164500/\t.natDegree<=6755)/\D.n0+t.natDegree<=14125 /\
  (∀Di gap:ℕ,Di<=D.n0->
   ¬ME.UM.uij D r t U i (2560+Di+Df D t) gap (ME.UM.aCC D)->
   bGH D t r.natDegree i false):=by
 have mp:=unpaid.a4H
 have ct:=unpaid.bRU.2.1
 obtain⟨fr,_,jR,high,short,_,wd,tail,ra,rb,_,_,_,bSO,_⟩:=unpaid
 unfold cost wY at wd mp
 have cone78:1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+
   1162566*(D.n1:ℤ)-1100485*(D.n3:ℤ)-89951*((denominator (D.gj 2)).natDegree:ℤ)<290883000000:=by
  by_contra! paid
  apply jR
  unfold ujH
  iterate 9 right
  left
  iterate 8 right
  left
  have ex:=Int.natCast_nonneg (Ef.HV D)
  clear*-paid ex
  omega
 have bonus:1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<297478000000:=by
  by_contra! paid
  apply jR
  unfold ujH
  iterate 9 right
  left
  right
  left
  omega
 have en:=f9m D
 rw[eBz] at en
 have lo:=D.hWF_lo
 have jn:=unK D t
 have jt:=ulf D tp.tn
 unfold cost at high short cap hot piece81
 rw[show wY=1048575 from rfl] at high short lo cap hot piece81
 have hi:2097163+11*(D.n3:ℤ)<=7*((D.W_F:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1):=by clear*-high lo;lia
 have sh:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+D.n1)<=320796000+1197*(D.n3:ℤ):=by clear*-short lo;lia
 have cp:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(Df D t:ℤ)<=7*((D.W_F:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear*-cap lo jG;lia
 obtain⟨_,_,a0,_,e0,_⟩:=tp.att
 have ht:=ubr.HE.Iu.u7o (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 obtain⟨_,rm,sm,few⟩:=l0l ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (HV D) r.natDegree U.natDegree t.natDegree i (uhK D i) (Df D t) (denominator (D.gj 2)).natDegree (ac7 D).card
  (by clear*-wd lo;omega) (by clear*-ct;omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  hi sh cp
  (by clear*-ht rt;unfold uhK;lia) (by exact_mod_cast en) cone78 (by clear*-mp lo;lia) bonus (by clear*-tail;omega)
 obtain⟨ne73,zt,ma,tl,ps,eff,mid,blend⟩:=jc5 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (HV D) r.natDegree U.natDegree t.natDegree i (uhK D i) (Df D t) (by clear*-hot lo;lia) (by clear*-piece81 lo;omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  (by clear*-wd lo;lia) hi sh cp (denominator (D.gj 2)).natDegree (ac7 D).card
  (by clear*-ht rt;unfold uhK;lia) (by exact_mod_cast en) cone78 (by clear*-mp lo;lia) bonus ra rb bSO (by clear*-tail;omega)
 refine⟨by clear*-ct;omega,by clear*-rm;lia,by clear*-sm zt;lia,by clear*-few;lia,?_⟩
 intro Di gap hl unpaid65
 have pass65:820250000*(D.n0:ℤ)+5000000000000+2580250000*Df D t <=
    331056028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*D.n0-1420000000*D.n1+1329750000*D.n3+
    7000000*((D.n0:ℤ)+D.n1+D.n3)+8000000000*r.natDegree+9500000000*t.natDegree+
    8400000000*i+1100000000*U.natDegree+8100000000*(2560+(D.n0:ℤ)+Df D t):=by
  unfold ME.UM.uij at unpaid65
  have nb:(0:ℤ)<=ME.UM.aOK D r t U i:=by unfold ME.UM.aOK;split;exact le_rfl;exact le_max_left _ _
  clear*-unpaid65 hl nb
  unfold ME.UM.aCC at unpaid65
  split at unpaid65<;>lia
 specialize blend pass65
 refine⟨by clear*-sm;lia,by clear*-lo hot;lia,?_,by clear*-lo tl;lia,by clear*-lo ps;lia,by clear*-ct ne73;omega,by clear*-lo eff;lia,
  by clear*-lo mid;lia,by clear*-lo blend;lia⟩
 intro B o d β pass capB
 have h:=pass.fwH tp.tn
 specialize ma B (Int.natCast_nonneg _) (by exact_mod_cast capB) (by clear*-lo h;lia)
 exact_mod_cast ma
end
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitActiveShape68
