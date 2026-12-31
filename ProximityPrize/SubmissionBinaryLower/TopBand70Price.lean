import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ueX (uj1)
private theorem uow:
  affineMoments 1048575 2176 12640 2176 =
   ![2368576,3434435200,0,3601261172622400,5875457603133445600,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox:
  affineMoments 1048575 2176 12640 12640 =
   ![25143472,172139474704,0,180501123197134768,1534167629295621606976,0,0,0]:=by
 apply udB 1048575 2176 12640 2176 5232 0 2177 0 2176 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uoy:
  moments 1048575 2176 12640 =
   (25143472,172139474704,180501123197134768,1534167629295621606976):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 2175 12635 2175 =
   ![2366400,3429702400,0,3596298479228800,5864663745002365600,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou:
  affineMoments 1048575 2175 12635 12635 =
   ![25122130,171924502570,0,180275708826317800,1531644001135859915350,0,0,0]:=by
 apply udB 1048575 2175 12635 2175 5230 0 2176 0 2175 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uov:
  moments 1048575 2175 12635 =
   (25122130,171924502570,180275708826317800,1531644001135859915350):=by
 rw[uj1,uou];rfl
theorem un8 (W q T:ℕ) (h:1048575*12639≤W) (r:q*12639≤T+1):
  (linearDimension 1048575 W 2176 q T 12639 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*25143472-q*172139474704) -
    (((T:ℤ)+1)*180501123197134768-q*1534167629295621606976):=by
 have ss:=ulF 1048575 W 2176 q T 12639 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
theorem un5 (W WF q T H:ℕ) (hW:WF≤W) (hT:H≤T)
  (h:1048575*12634≤W-WF) (r:q*12634≤T-H+1):
  (linearDimension 1048575 (W-WF) 2175 q (T-H) 12634 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*25122130-q*171924502570) -
    (((T:ℤ)-H+1)*180275708826317800-q*1531644001135859915350):=by
 have cs:=ulF 1048575 (W-WF) 2175 q (T-H) 12634 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1500,5380727708,275,108,427897,15408480350,(if q=1 then 20414691979 else 33312445920),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4257 21343 23120356796 474959999 q (385203024*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA8D:rankKerD 4257 2176=31086094577∧localMoment 4257 2176=112881595939168:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8B:rankKerD 4256 2175=31058709296∧localMoment 4256 2175=112749608573120:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8C:rankKerD 4257 2175=31074865103∧localMoment 4257 2175=112828441452512:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8A:rankKerD 4255 2175=31042557840∧localMoment 4255 2175=112670812729440:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA38:rankKerD 6081 2176=67810980257∧localMoment 6081 2176=327229181571616:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA36:rankKerD 6079 2175=67736681760∧localMoment 6079 2175=326755856060320:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA37:rankKerD 6080 2175=67760769440∧localMoment 6080 2175=326916672779040:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8H:rankKerD 4446 2176=34218898097∧localMoment 4446 2176=128463093089086:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8G:rankKerD 4444 2175=34172482890∧localMoment 4444 2175=128230840360980:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA35:rankKerD 5255 2176=49385890140∧localMoment 5255 2176=211510450707600:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA34:rankKerD 5252 2175=49305857078∧localMoment 5252 2175=211051719512652:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.une



namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def affineWeight (n₀ n₁ n₃ E N:ℤ):ℤ:=
 13364325575-378*(n₀+n₁)+1618*n₃-378*E+3648*N
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2176:ℤ)*(T+1)-q*(localMoment m 2176) -
  ((rankKerD (m-k) 2175:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2175))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=385111632*q
 (W+1)*((T+1)*25143472-q*172139474704-h*0) -
  (T+1)*180501123197134768+q*1534167629295621606976+h*0 -
  tau*((T+1)*0-q*0-h*0)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=385111632*q
 (W-WF+2)*((T-H+1)*25122130-q*171924502570-h*0) -
  (T-H+1)*180275708826317800+q*1531644001135859915350+h*0 -
  tau*((T-H+1)*0-q*0-h*0)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N M zc:ℤ):ℤ:=
 let T:ℕ:=385111632*q
 n₀*localCost q T H 4257 0 +
 (n₁-M)*localCost q T H 4257 1 +
 M*localCost q T H 6081 1 +
 M*(13797648*((T:ℤ)+2176*H+1)) +
 (E-N)*localCost q T H 4257 2 +
 N*localCost q T H 6081 2 +
 nᵣ*localCost q T H 4446 2 +
 n₃*localCost q T H 5255 3 +
 nᵣ*((feeRows 4446 2176 189 12639)*((T:ℤ)+2176*H+1)-21124009620*q) +
 N*(723775*((T:ℤ)+1)+5000000000000*q+4195200*((T:ℤ)+1)+82039279200*H)-zc*4195200*((T:ℤ)+1)
def outerCost (q:ℕ) (de:ℤ):ℤ:=2257*5*(80*de*(385642302*q+1)+9626834191*(160*42*q))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E (N+M)+160*de
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc - 2*outerCost q de
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*12639+0*tau≤affineWeight n₀ n₁ n₃ E (N+M)+160*de ∧
 1048575*12634+0*tau≤affineWeight n₀ n₁ n₃ E (N+M)+160*de-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau N M zc de:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau) (ht:0≤t)
  (ec:E+3*n₃≤292844) (mn:0≤M) (small:0≤N) (nt:N≤60000) (zn:0≤zc) (dn:0≤de) (mm:M≤60000) (dd:de≤430661) (mix73:3648*(N+M)+160*de≤290000000)
  (room:0≤(691118:ℤ)-t-0*tau+3648*(N+M)+160*de-378*n₀-378*n₁+2752*n₃)
  (row:318835003010≤1000000*t+2572029*n₀+1285841*n₁-1209858*n₃+0*tau+256814*N+183251*M+333990*zc+63952*de):
  udx q t n₀ n₁ n₃ E tau N M zc de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;linarith only[mn,dn,room,ec,ht]
 ·unfold affineWeight;linarith only[mn,dn,room,ec,hz]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,outerCost,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    uA37.1,uA37.2,uA8D.1,uA8D.2,uA8B.1,uA8B.2,uA8C.1,uA8C.2,uA8A.1,uA8A.2,uA38.1,uA38.2,uA36.1,uA36.2,uA8H.1,uA8H.2,uA8G.1,uA8G.2,uA35.1,uA35.2,uA34.1,uA34.2] <;>
   linarith only[zn,dn,dd,mm,mix73,ec,mn,small,nt,row,hn0,hn1,hv,he,hz]
theorem ugr (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau N M zc de:ℤ) (pass:udx q t n₀ n₁ n₃ E tau N M zc de):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau N M zc de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N M zc de =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=by
  unfold rawMargin outerCost sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega


def outerCost75 (q:ℕ) (de:ℤ):ℤ:=2415*5*(238*de*(385642302*q+1)+9626834191*(476*42*q))
def rawMargin75 (q H h:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E (N+M)+476*de
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc - 2*outerCost75 q de
def udx75 (q:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*12639+0*tau≤affineWeight n₀ n₁ n₃ E (N+M)+476*de ∧
 1048575*12634+0*tau≤affineWeight n₀ n₁ n₃ E (N+M)+476*de-(t+5242874) ∧
 0 < rawMargin75 q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de ∧
 0 < rawMargin75 q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de ∧
 0 < rawMargin75 q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass75 (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau N M zc de:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau) (ht:0≤t)
  (ec:E+3*n₃≤292844) (mn:0≤M) (small:0≤N) (nt:N≤60000) (zn:0≤zc) (dn:0≤de) (mm:M≤60000) (dd:de≤430661) (dt77:de≤t) (mix73:3648*(N+M)+476*de≤290000000)
  (room:0≤(691118:ℤ)-t-0*tau+3648*(N+M)+476*de-378*n₀-378*n₁+2752*n₃)
  (row:319164502724≤1000000*t+2572029*n₀+1285841*n₁-1209858*n₃+0*tau+256814*N+183251*M+333990*zc+175269*de):
  udx75 q t n₀ n₁ n₃ E tau N M zc de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;linarith only[mn,dn,room,ec,ht]
 ·unfold affineWeight;linarith only[mn,dn,room,ec,hz]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin75,outerCost75,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    uA37.1,uA37.2,uA8D.1,uA8D.2,uA8B.1,uA8B.2,uA8C.1,uA8C.2,uA8A.1,uA8A.2,uA38.1,uA38.2,uA36.1,uA36.2,uA8H.1,uA8H.2,uA8G.1,uA8G.2,uA35.1,uA35.2,uA34.1,uA34.2] <;>
   linarith only[zn,dn,dd,dt77,mm,mix73,ec,mn,small,nt,row,hn0,hn1,hv,he,hz]
theorem ugr75 (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau N M zc de:ℤ) (pass:udx75 q t n₀ n₁ n₃ E tau N M zc de):
  0 < rawMargin75 q H h t n₀ n₁ n₃ E tau N M zc de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin75 q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c0
 have p1:0 < rawMargin75 q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c1
 have p2:0 < rawMargin75 q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=c2
 have eq:37*(q:ℤ)*rawMargin75 q H h t n₀ n₁ n₃ E tau N M zc de =
   (42*(q:ℤ)-H)*rawMargin75 q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   ((H:ℤ)-5*q-h)*rawMargin75 q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   (h:ℤ)*rawMargin75 q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=by
  unfold rawMargin75 outerCost75 sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega


namespace LowCost77
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1500,5339974325,275,108,427897,15408479682,(if q=1 then 14839662156 else 24929524160),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4257 21343 22945356796 299959999 q (385210779*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=385119387*q
 (W+1)*((T+1)*25143472-q*172139474704-h*0) -
  (T+1)*180501123197134768+q*1534167629295621606976+h*0 -
  tau*((T+1)*0-q*0-h*0)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=385119387*q
 (W-WF+2)*((T-H+1)*25122130-q*171924502570-h*0) -
  (T-H+1)*180275708826317800+q*1531644001135859915350+h*0 -
  tau*((T-H+1)*0-q*0-h*0)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N M zc:ℤ):ℤ:=
 let T:ℕ:=385119387*q
 n₀*localCost q T H 4257 0 +
 (n₁-M)*localCost q T H 4257 1 +
 M*localCost q T H 6081 1 +
 M*(13797648*((T:ℤ)+2176*H+1)) +
 (E-N)*localCost q T H 4257 2 +
 N*localCost q T H 6081 2 +
 nᵣ*localCost q T H 4446 2 +
 n₃*localCost q T H 5255 3 +
 nᵣ*((feeRows 4446 2176 189 12639)*((T:ℤ)+2176*H+1)-21124009620*q) +
 N*(723775*((T:ℤ)+1)+5000000000000*q+4195200*((T:ℤ)+1)+82039279200*H)-zc*4195200*((T:ℤ)+1)
def outerCost75 (q:ℕ) (de:ℤ):ℤ:=2462*5*(285*de*(385650057*q+1)+9539334191*(570*42*q))
def rawMargin75 (q H h:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E (N+M)+570*de
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc - 2*outerCost75 q de
def udx75 (q:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*12639+0*tau≤affineWeight n₀ n₁ n₃ E (N+M)+570*de ∧
 1048575*12634+0*tau≤affineWeight n₀ n₁ n₃ E (N+M)+570*de-(t+5242874) ∧
 0 < rawMargin75 q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de ∧
 0 < rawMargin75 q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de ∧
 0 < rawMargin75 q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass75 (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau N M zc de:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau) (ht:0≤t)
  (ec:E+3*n₃≤292844) (mn:0≤M) (small:0≤N) (nt:N≤60000) (zn:0≤zc) (dn:0≤de) (mm:M≤60000) (dd:de≤430661) (dt77:de≤t) (mix73:3648*(N+M)+570*de≤115000000)
  (room:0≤(691118:ℤ)-t-0*tau+3648*(N+M)+570*de-378*n₀-378*n₁+2752*n₃)
  (row:319265228959≤1000000*t+2572029*n₀+1285841*n₁-1209858*n₃+0*tau+256814*N+183251*M+333990*zc+204541*de):
  udx75 q t n₀ n₁ n₃ E tau N M zc de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;linarith only[mn,dn,room,ec,ht]
 ·unfold affineWeight;linarith only[mn,dn,room,ec,hz]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin75,outerCost75,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    uA37.1,uA37.2,uA8D.1,uA8D.2,uA8B.1,uA8B.2,uA8C.1,uA8C.2,uA8A.1,uA8A.2,uA38.1,uA38.2,uA36.1,uA36.2,uA8H.1,uA8H.2,uA8G.1,uA8G.2,uA35.1,uA35.2,uA34.1,uA34.2] <;>
   linarith only[zn,dn,dd,dt77,mm,mix73,ec,mn,small,nt,row,hn0,hn1,hv,he,hz]
theorem ugr75 (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau N M zc de:ℤ) (pass:udx75 q t n₀ n₁ n₃ E tau N M zc de):
  0 < rawMargin75 q H h t n₀ n₁ n₃ E tau N M zc de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin75 q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c0
 have p1:0 < rawMargin75 q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c1
 have p2:0 < rawMargin75 q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=c2
 have eq:37*(q:ℤ)*rawMargin75 q H h t n₀ n₁ n₃ E tau N M zc de =
   (42*(q:ℤ)-H)*rawMargin75 q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   ((H:ℤ)-5*q-h)*rawMargin75 q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   (h:ℤ)*rawMargin75 q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=by
  unfold rawMargin75 outerCost75 sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega


end LowCost77
end ProximityPrize.SubmissionBinaryLower.une
