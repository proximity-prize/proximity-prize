import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ueX (uj1)
private theorem uow:
  oN 1048575 2176 12640 2176 =
   ![2368576,3434435200,0,3601261172622400,5875457603133445600,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uox:
  oN 1048575 2176 12640 12640 =
   ![25143472,172139474704,0,180501123197134768,1534167629295621606976,0,0,0]:=by
 apply Iq 1048575 2176 12640 2176 5232 0 2177 0 2176 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uoy:
  ae3 1048575 2176 12640 =
   (25143472,172139474704,180501123197134768,1534167629295621606976):=by
 rw[uj1,uox];rfl
private theorem uot:
  oN 1048575 2175 12635 2175 =
   ![2366400,3429702400,0,3596298479228800,5864663745002365600,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uou:
  oN 1048575 2175 12635 12635 =
   ![25122130,171924502570,0,180275708826317800,1531644001135859915350,0,0,0]:=by
 apply Iq 1048575 2175 12635 2175 5230 0 2176 0 2175 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uov:
  ae3 1048575 2175 12635 =
   (25122130,171924502570,180275708826317800,1531644001135859915350):=by
 rw[uj1,uou];rfl
theorem un8(W q T:ℕ)(h:1048575*12639<=W)(r:q*12639<=T+1):
  (aay 1048575 W 2176 q T 12639 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*25143472-q*172139474704) -
    (((T:ℤ)+1)*180501123197134768-q*1534167629295621606976):=by
 have ss:=ulF 1048575 W 2176 q T 12639 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
theorem un5(W WF q T H:ℕ)(hW:WF<=W)(hT:H<=T)
  (h:1048575*12634<=W-WF)(r:q*12634<=T-H+1):
  (aay 1048575 (W-WF) 2175 q (T-H) 12634 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*25122130-q*171924502570) -
    (((T:ℤ)-H+1)*180275708826317800-q*1531644001135859915350):=by
 have cs:=ulF 1048575 (W-WF) 2175 q (T-H) 12634 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
def agV(q:ℕ):aax:=
 ⟨true,1466,10650756074,139,92,427754,15076873324,(if q=1 then 25725532246 else 43913720527),0,0⟩
theorem aqQ(q:ℕ)(hq:q=1\/q=2):
  uhe.ail 4257 21343 23132347690 477135999 q (392791392*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem cK1:rankKerD 4257 2176=31086094577/\tH 4257 2176=112881595939168:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem cKZ:rankKerD 4256 2175=31058709296/\tH 4256 2175=112749608573120:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem cK0:rankKerD 4257 2175=31074865103/\tH 4257 2175=112828441452512:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem cKY:rankKerD 4255 2175=31042557840/\tH 4255 2175=112670812729440:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem cKW:rankKerD 6081 2176=67810980257/\tH 6081 2176=327229181571616:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem cKU:rankKerD 6079 2175=67736681760/\tH 6079 2175=326755856060320:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem cKV:rankKerD 6080 2175=67760769440/\tH 6080 2175=326916672779040:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem cK3:rankKerD 4446 2176=34218898097/\tH 4446 2176=128463093089086:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem cK2:rankKerD 4444 2175=34172482890/\tH 4444 2175=128230840360980:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem cKT:rankKerD 5255 2176=49385890140/\tH 5255 2176=211510450707600:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem cKS:rankKerD 5252 2175=49305857078/\tH 5252 2175=211051719512652:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.une
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def OO(n₀ n₁ n₃ E N:ℤ):ℤ:=
 13362971849-378*(n₀+n₁)+1618*n₃-378*E+3648*N
def LU(q T H m k:ℕ):ℤ:=
 (rankKerD m 2176:ℤ)*(T+1)-q*(tH m 2176) -
  ((rankKerD (m-k) 2175:ℤ)*((T:ℤ)-H+1)-q*(tH (m-k) 2175))
def afL(q h:ℕ)(W tau:ℤ):ℤ:=
 let T:ℤ:=392700000*q
 (W+1)*((T+1)*25143472-q*172139474704-h*0) -
  (T+1)*180501123197134768+q*1534167629295621606976+h*0 -
  tau*((T+1)*0-q*0-h*0)
def afK(q H h:ℕ)(W WF tau:ℤ):ℤ:=
 let T:ℤ:=392700000*q
 (W-WF+2)*((T-H+1)*25122130-q*171924502570-h*0) -
  (T-H+1)*180275708826317800+q*1531644001135859915350+h*0 -
  tau*((T-H+1)*0-q*0-h*0)
def aye(q H:ℕ)(n₀ n₁ n₃ nᵣ E N M zc:ℤ):ℤ:=
 let T:ℕ:=392700000*q
 n₀*LU q T H 4257 0 +
 (n₁-M)*LU q T H 4257 1 +
 M*LU q T H 6081 1 +
 M*(13797648*((T:ℤ)+2176*H+1)) +
 (E-N)*LU q T H 4257 2 +
 N*LU q T H 6081 2 +
 nᵣ*LU q T H 4446 2 +
 n₃*LU q T H 5255 3 +
 nᵣ*((MY 4446 2176 189 12639)*((T:ℤ)+2176*H+1)-21124009620*q) +
 N*(723775*((T:ℤ)+1)+5000000000000*q+4195200*((T:ℤ)+1)+82039279200*H)-zc*4195200*((T:ℤ)+1)
def cuf(q:ℕ)(de:ℤ):ℤ:=2257*5*(80*de*(393230670*q+1)+9653607176*(160*42*q))
def KX(q H h:ℕ)(t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=OO n₀ n₁ n₃ E (N+M)+160*de
 afL q h W tau-afK q H h W (t+5242874) tau -
  2*aye q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc-2*cuf q de
def MC(q:ℕ)(t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*12639+0*tau<=OO n₀ n₁ n₃ E (N+M)+160*de /\
 1048575*12634+0*tau<=OO n₀ n₁ n₃ E (N+M)+160*de-(t+5242874) /\
 0 < KX q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de /\
 0 < KX q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de /\
 0 < KX q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD tH in
theorem abt(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau N M zc de:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)(ht:0<=t)
  (ec:E+3*n₃<=299639)(mn:0<=M)(small:0<=N)(nt:N<=60000)(zn:0<=zc)(dn:0<=de)(mm:M<=60000)(dd:de<=434716)(mix73:3648*(N+M)+160*de<=290000000)
  (room:0<=((-3231118):ℤ)-t-0*tau+3648*(N+M)+160*de-378*n₀-378*n₁+2752*n₃)
  (row:319982065418<=1000000*t+2572029*n₀+1285841*n₁-1209858*n₃+0*tau+256814*N+183251*M+333990*zc+63952*de):
  MC q t n₀ n₁ n₃ E tau N M zc de:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·unfold OO;linarith only[mn,dn,room,ec,ht]
 ·unfold OO;linarith only[mn,dn,room,ec,hz]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[KX,cuf,OO,afL,afK,aye,LU,MY,
    cKV.1,cKV.2,cK1.1,cK1.2,cKZ.1,cKZ.2,cK0.1,cK0.2,cKY.1,cKY.2,cKW.1,cKW.2,cKU.1,cKU.2,cK3.1,cK3.2,cK2.1,cK2.2,cKT.1,cKT.2,cKS.1,cKS.2]<;>
   linarith only[ht,room,zn,dn,dd,mm,mix73,ec,mn,small,nt,row,hn0,hn1,hv,he,hz]
theorem ugr(q H h:ℕ)(hq:q=1\/q=2)
  (hlo:5*q<=H)(hhi:H<=42*q)(hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau N M zc de:ℤ)(pass:MC q t n₀ n₁ n₃ E tau N M zc de):
  0 < KX q H h t n₀ n₁ n₃ E tau N M zc de:=by
 obtain⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < KX q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c0
 have p1:0 < KX q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c1
 have p2:0 < KX q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=c2
 have eq:37*(q:ℤ)*KX q H h t n₀ n₁ n₃ E tau N M zc de =
   (42*(q:ℤ)-H)*KX q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   ((H:ℤ)-5*q-h)*KX q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   (h:ℤ)*KX q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=by
  unfold KX cuf afL afK aye LU;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! jR
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) jR
 rcases(show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
def bmc(q:ℕ)(de:ℤ):ℤ:=2415*5*(238*de*(393230670*q+1)+9653607176*(476*42*q))
def aHd(q H h:ℕ)(t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=OO n₀ n₁ n₃ E (N+M)+476*de
 afL q h W tau-afK q H h W (t+5242874) tau -
  2*aye q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc-2*bmc q de
def ch8(q:ℕ)(t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*12639+0*tau<=OO n₀ n₁ n₃ E (N+M)+476*de /\
 1048575*12634+0*tau<=OO n₀ n₁ n₃ E (N+M)+476*de-(t+5242874) /\
 0 < aHd q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de /\
 0 < aHd q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de /\
 0 < aHd q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD tH in
theorem dwE(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau N M zc de:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)(ht:0<=t)
  (ec:E+3*n₃<=299639)(mn:0<=M)(small:0<=N)(nt:N<=60000)(zn:0<=zc)(dn:0<=de)(mm:M<=60000)(dd:de<=434716)(dt77:de<=t)(mix73:3648*(N+M)+476*de<=290000000)
  (room:0<=((-3231118):ℤ)-t-0*tau+3648*(N+M)+476*de-378*n₀-378*n₁+2752*n₃)
  (row:320306096566<=1000000*t+2572029*n₀+1285841*n₁-1209858*n₃+0*tau+256814*N+183251*M+333990*zc+175269*de):
  ch8 q t n₀ n₁ n₃ E tau N M zc de:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·unfold OO;linarith only[mn,dn,room,ec,ht]
 ·unfold OO;linarith only[mn,dn,room,ec,hz]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[aHd,bmc,OO,afL,afK,aye,LU,MY,
    cKV.1,cKV.2,cK1.1,cK1.2,cKZ.1,cKZ.2,cK0.1,cK0.2,cKY.1,cKY.2,cKW.1,cKW.2,cKU.1,cKU.2,cK3.1,cK3.2,cK2.1,cK2.2,cKT.1,cKT.2,cKS.1,cKS.2]<;>
   linarith only[ht,room,zn,dn,dd,dt77,mm,mix73,ec,mn,small,nt,row,hn0,hn1,hv,he,hz]
theorem eOX(q H h:ℕ)(hq:q=1\/q=2)
  (hlo:5*q<=H)(hhi:H<=42*q)(hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau N M zc de:ℤ)(pass:ch8 q t n₀ n₁ n₃ E tau N M zc de):
  0 < aHd q H h t n₀ n₁ n₃ E tau N M zc de:=by
 obtain⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < aHd q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c0
 have p1:0 < aHd q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c1
 have p2:0 < aHd q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=c2
 have eq:37*(q:ℤ)*aHd q H h t n₀ n₁ n₃ E tau N M zc de =
   (42*(q:ℤ)-H)*aHd q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   ((H:ℤ)-5*q-h)*aHd q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   (h:ℤ)*aHd q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=by
  unfold aHd bmc afL afK aye LU;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! jR
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) jR
 rcases(show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
namespace cQu
def agV(q:ℕ):aax:=
 ⟨true,960,10808104599,136,131,427715,9869414254,(if q=1 then 20675421701 else 36417228657),0,0⟩
theorem aqQ(q:ℕ)(hq:q=1\/q=2):
  uhe.ail 4257 21343 22967347690 312135999 q (600098433*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
def afL(q h:ℕ)(W tau:ℤ):ℤ:=
 let T:ℤ:=600007041*q
 (W+1)*((T+1)*25143472-q*172139474704-h*0) -
  (T+1)*180501123197134768+q*1534167629295621606976+h*0 -
  tau*((T+1)*0-q*0-h*0)
def afK(q H h:ℕ)(W WF tau:ℤ):ℤ:=
 let T:ℤ:=600007041*q
 (W-WF+2)*((T-H+1)*25122130-q*171924502570-h*0) -
  (T-H+1)*180275708826317800+q*1531644001135859915350+h*0 -
  tau*((T-H+1)*0-q*0-h*0)
def aye(q H:ℕ)(n₀ n₁ n₃ nᵣ E N M zc:ℤ):ℤ:=
 let T:ℕ:=600007041*q
 n₀*LU q T H 4257 0 +
 (n₁-M)*LU q T H 4257 1 +
 M*LU q T H 6081 1 +
 M*(13797648*((T:ℤ)+2176*H+1)) +
 (E-N)*LU q T H 4257 2 +
 N*LU q T H 6081 2 +
 nᵣ*LU q T H 4446 2 +
 n₃*LU q T H 5255 3 +
 nᵣ*((MY 4446 2176 189 12639)*((T:ℤ)+2176*H+1)-21124009620*q) +
 N*(723775*((T:ℤ)+1)+5000000000000*q+4195200*((T:ℤ)+1)+82039279200*H)-zc*4195200*((T:ℤ)+1)
def bmc(q:ℕ)(de:ℤ):ℤ:=2852*5*(675*de*(600537711*q+1)+9571107176*(1350*42*q))
def aHd(q H h:ℕ)(t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=OO n₀ n₁ n₃ E (N+M)+1350*de
 afL q h W tau-afK q H h W (t+5242874) tau -
  2*aye q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc-2*bmc q de
def ch8(q:ℕ)(t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*12639+0*tau<=OO n₀ n₁ n₃ E (N+M)+1350*de /\
 1048575*12634+0*tau<=OO n₀ n₁ n₃ E (N+M)+1350*de-(t+5242874) /\
 0 < aHd q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de /\
 0 < aHd q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de /\
 0 < aHd q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD tH in
theorem dwE(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau N M zc de:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)(ht:0<=t)
  (ec:E+3*n₃<=299639)(mn:0<=M)(small:0<=N)(nt:N<=60000)(zn:0<=zc)(dn:0<=de)(mm:M<=60000)(dd:de<=434716)(dt77:de<=t)(mix73:3648*(N+M)+1350*de<=125000000)
  (room:0<=((-3231118):ℤ)-t-0*tau+3648*(N+M)+1350*de-378*n₀-378*n₁+2752*n₃)
  (row:320852202784<=1000000*t+2572025*n₀+1285839*n₁-1209855*n₃+0*tau+257419*N+183331*M+333988*zc+379887*de):
  ch8 q t n₀ n₁ n₃ E tau N M zc de:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·unfold OO;linarith only[mn,dn,room,ec,ht]
 ·unfold OO;linarith only[mn,dn,room,ec,hz]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[aHd,bmc,OO,afL,afK,aye,LU,MY,
    cKV.1,cKV.2,cK1.1,cK1.2,cKZ.1,cKZ.2,cK0.1,cK0.2,cKY.1,cKY.2,cKW.1,cKW.2,cKU.1,cKU.2,cK3.1,cK3.2,cK2.1,cK2.2,cKT.1,cKT.2,cKS.1,cKS.2]<;>
   linarith only[ht,room,zn,dn,dd,dt77,mm,mix73,ec,mn,small,nt,row,hn0,hn1,hv,he,hz]
theorem eOX(q H h:ℕ)(hq:q=1\/q=2)
  (hlo:5*q<=H)(hhi:H<=42*q)(hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau N M zc de:ℤ)(pass:ch8 q t n₀ n₁ n₃ E tau N M zc de):
  0 < aHd q H h t n₀ n₁ n₃ E tau N M zc de:=by
 obtain⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < aHd q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c0
 have p1:0 < aHd q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c1
 have p2:0 < aHd q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=c2
 have eq:37*(q:ℤ)*aHd q H h t n₀ n₁ n₃ E tau N M zc de =
   (42*(q:ℤ)-H)*aHd q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   ((H:ℤ)-5*q-h)*aHd q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   (h:ℤ)*aHd q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=by
  unfold aHd bmc afL afK aye LU;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! jR
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) jR
 rcases(show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
end cQu
end ProximityPrize.SubmissionBinaryLower.une
