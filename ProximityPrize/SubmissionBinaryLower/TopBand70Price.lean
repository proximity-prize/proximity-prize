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
  affineMoments 1048575 4352 25372 4352 =
   ![9472128,27475485952,0,28810093944375424,94021741587469196224,0,0,0]:=
 uel' (by decide +kernel)
private theorem uox:
  affineMoments 1048575 4352 25372 25372 =
   ![100961678,1387147428022,0,1454527901542034634,24814607220199201409524,0,0,0]:=udB_m uow (by decide +kernel)
private theorem uoy:
  moments 1048575 4352 25372 =
   (100961678,1387147428022,1454527901542034634,24814607220199201409524):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 4351 25367 4351 =
   ![9467776,27456550400,0,28790238607404800,93935351016310011200,0,0,0]:=
 uel' (by decide +kernel)
private theorem uou:
  affineMoments 1048575 4351 25367 25367 =
   ![100918900,1386283071100,0,1453621558621347192,24794244569910333500836,0,0,0]:=udB_m uot (by decide +kernel)
private theorem uov:
  moments 1048575 4351 25367 =
   (100918900,1386283071100,1453621558621347192,24794244569910333500836):=by
 rw[uj1,uou];rfl
theorem un8 (W q T:ℕ) (h:1048575*25371<=W) (r:q*25371<=T+1):
  (linearDimension 1048575 W 4352 q T 25371 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*100961678-q*1387147428022) -
    (((T:ℤ)+1)*1454527901542034634-q*24814607220199201409524):=by
 have ss:=ulF 1048575 W 4352 q T 25371 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*25366<=W-WF) (r:q*25366<=T-H+1):
  (linearDimension 1048575 (W-WF) 4351 q (T-H) 25366 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*100918900-q*1386283071100) -
    (((T:ℤ)-H+1)*1453621558621347192-q*24794244569910333500836):=by
 have cs:=ulF 1048575 (W-WF) 4351 q (T-H) 25366 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,2960,10846716868,272,71,428014,30437505853,(if q=1 then 41282125569 else 67346634713),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 8514 42779 46098696184 812521600 q (194926920*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA8D:rankKerD 8514 4352=248633975459/\localMoment 8514 4352=1805826076138242:=
 ubt.ubs' (by decide +kernel)
theorem uA8B:rankKerD 8513 4351=248524434335/\localMoment 8513 4351=1804770067675072:=
 ubt.ubs' (by decide +kernel)
theorem uA8C:rankKerD 8514 4351=248589063901/\localMoment 8514 4351=1805400867815294:=
 ubt.ubs' (by decide +kernel)
theorem uA8A:rankKerD 8512 4351=248459813472/\localMoment 8512 4351=1804139415712128:=
 ubt.ubs' (by decide +kernel)
theorem uA38:rankKerD 12162 4352=542387404355/\localMoment 12162 4352=5234958984974146:=
 ubt.ubs' (by decide +kernel)
theorem uA36:rankKerD 12160 4351=542090191680/\localMoment 12160 4351=5231171724187200:=
 ubt.ubs' (by decide +kernel)
theorem uA37:rankKerD 12161 4351=542186561087/\localMoment 12161 4351=5232458713800256:=
 ubt.ubs' (by decide +kernel)
theorem uA8H:rankKerD 8892 4352=273692290790/\localMoment 8892 4352=2055097816662636:=
 ubt.ubs' (by decide +kernel)
theorem uA8G:rankKerD 8890 4351=273506614545/\localMoment 8890 4351=2053239375418950:=
 ubt.ubs' (by decide +kernel)
theorem uA35:rankKerD 10510 4352=395009007721/\localMoment 10510 4352=3383687597706830:=
 ubt.ubs' (by decide +kernel)
theorem uA34:rankKerD 10507 4351=394688832702/\localMoment 10507 4351=3380016658591368:=
 ubt.ubs' (by decide +kernel)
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
 26730013391-756*(n₀+n₁)+3236*n₃-756*E+7296*N
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 4352:ℤ)*(T+1)-q*(localMoment m 4352) -
  ((rankKerD (m-k) 4351:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 4351))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=194744136*q
 (W+1)*((T+1)*100961678-q*1387147428022-h*0) -
  (T+1)*1454527901542034634+q*24814607220199201409524+h*0 -
  tau*((T+1)*0-q*0-h*0)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=194744136*q
 (W-WF+2)*((T-H+1)*100918900-q*1386283071100-h*0) -
  (T-H+1)*1453621558621347192+q*24794244569910333500836+h*0 -
  tau*((T-H+1)*0-q*0-h*0)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N M zc:ℤ):ℤ:=
 let T:ℕ:=194744136*q
 n₀*localCost q T H 8514 0 +
 (n₁-M)*localCost q T H 8514 1 +
 M*localCost q T H 12162 1 +
 M*(55531680*((T:ℤ)+4352*H+1)) +
 (E-N)*localCost q T H 8514 2 +
 N*localCost q T H 12162 2 +
 nᵣ*localCost q T H 8892 2 +
 n₃*localCost q T H 10510 3 +
 nᵣ*((feeRows 8892 4352 378 25371)*((T:ℤ)+4352*H+1)-170492002317*q) +
 N*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H)-zc*16780800*((T:ℤ)+1)
def outerCost (q:ℕ) (de:ℤ):ℤ:=4672*5*(160*de*(195809550*q+1)+19182701481*(320*42*q))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E (N+M)+320*de
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc - 2*outerCost q de
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*25371+0*tau<=affineWeight n₀ n₁ n₃ E (N+M)+320*de /\
 1048575*25366+0*tau<=affineWeight n₀ n₁ n₃ E (N+M)+320*de-(t+5242874) /\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de /\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de /\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N M zc de:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
  (ec:E+3*n₃<=289412) (mn:0<=M) (small:0<=N) (nt:N<=51000) (zn:0<=zc) (dn:0<=de) (mm:M<=51000) (dd:de<=428636) (mix73:7296*(N+M)+320*de<=450000000)
  (room:0<=(126617066:ℤ)-t-0*tau+7296*(N+M)+320*de-756*n₀-756*n₁+3236*n₃-756*E)
  (row:318707560000<=1000000*t+2561525*n₀+1280677*n₁-1201551*n₃+0*tau+257936*N+181857*M+332583*zc+61167*de):
  udx q t n₀ n₁ n₃ E tau N M zc de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold affineWeight;linarith only[mn,dn,room,ec,ht]
 .unfold affineWeight;linarith only[mn,dn,room,ec,hz]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,outerCost,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    uA37.1,uA37.2,uA8D.1,uA8D.2,uA8B.1,uA8B.2,uA8C.1,uA8C.2,uA8A.1,uA8A.2,uA38.1,uA38.2,uA36.1,uA36.2,uA8H.1,uA8H.2,uA8G.1,uA8G.2,uA35.1,uA35.2,uA34.1,uA34.2] <;>
   linarith only[zn,dn,dd,mm,mix73,ec,mn,small,nt,row,hn0,hn1,hv,he,hz]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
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
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
def outerCost75 (q:ℕ) (de:ℤ):ℤ:=4952*5*(300*de*(195809550*q+1)+19182701481*(600*42*q))
def rawMargin75 (q H h:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E (N+M)+600*de
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc - 2*outerCost75 q de
def udx75 (q:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*25371+0*tau<=affineWeight n₀ n₁ n₃ E (N+M)+600*de /\
 1048575*25366+0*tau<=affineWeight n₀ n₁ n₃ E (N+M)+600*de-(t+5242874) /\
 0 < rawMargin75 q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de /\
 0 < rawMargin75 q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de /\
 0 < rawMargin75 q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass75 (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N M zc de:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
  (ec:E+3*n₃<=289412) (mn:0<=M) (small:0<=N) (nt:N<=51000) (zn:0<=zc) (dn:0<=de) (mm:M<=51000) (dd:de<=428636) (dt77:de<=t) (mix73:7296*(N+M)+600*de<=450000000)
  (room:0<=(126617066:ℤ)-t-0*tau+7296*(N+M)+600*de-756*n₀-756*n₁+3236*n₃-756*E)
  (row:319313490000<=1000000*t+2561525*n₀+1280677*n₁-1201551*n₃+0*tau+257936*N+181857*M+332583*zc+106319*de):
  udx75 q t n₀ n₁ n₃ E tau N M zc de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold affineWeight;linarith only[mn,dn,room,ec,ht]
 .unfold affineWeight;linarith only[mn,dn,room,ec,hz]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin75,outerCost75,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    uA37.1,uA37.2,uA8D.1,uA8D.2,uA8B.1,uA8B.2,uA8C.1,uA8C.2,uA8A.1,uA8A.2,uA38.1,uA38.2,uA36.1,uA36.2,uA8H.1,uA8H.2,uA8G.1,uA8G.2,uA35.1,uA35.2,uA34.1,uA34.2] <;>
   linarith only[zn,dn,dd,dt77,mm,mix73,ec,mn,small,nt,row,hn0,hn1,hv,he,hz]
theorem ugr75 (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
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
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
namespace LowCost77
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1942,10901074058,269,90,427995,19955742777,(if q=1 then 30854719683 else 51732703945),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 8514 42779 45818696184 532521600 q (297356091*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=297173307*q
 (W+1)*((T+1)*100961678-q*1387147428022-h*0) -
  (T+1)*1454527901542034634+q*24814607220199201409524+h*0 -
  tau*((T+1)*0-q*0-h*0)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=297173307*q
 (W-WF+2)*((T-H+1)*100918900-q*1386283071100-h*0) -
  (T-H+1)*1453621558621347192+q*24794244569910333500836+h*0 -
  tau*((T-H+1)*0-q*0-h*0)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N M zc:ℤ):ℤ:=
 let T:ℕ:=297173307*q
 n₀*localCost q T H 8514 0 +
 (n₁-M)*localCost q T H 8514 1 +
 M*localCost q T H 12162 1 +
 M*(55531680*((T:ℤ)+4352*H+1)) +
 (E-N)*localCost q T H 8514 2 +
 N*localCost q T H 12162 2 +
 nᵣ*localCost q T H 8892 2 +
 n₃*localCost q T H 10510 3 +
 nᵣ*((feeRows 8892 4352 378 25371)*((T:ℤ)+4352*H+1)-170492002317*q) +
 N*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H)-zc*16780800*((T:ℤ)+1)
def outerCost75 (q:ℕ) (de:ℤ):ℤ:=4952*5*(300*de*(298238721*q+1)+19042701481*(600*42*q))
def rawMargin75 (q H h:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E (N+M)+600*de
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc - 2*outerCost75 q de
def udx75 (q:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*25371+0*tau<=affineWeight n₀ n₁ n₃ E (N+M)+600*de /\
 1048575*25366+0*tau<=affineWeight n₀ n₁ n₃ E (N+M)+600*de-(t+5242874) /\
 0 < rawMargin75 q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de /\
 0 < rawMargin75 q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de /\
 0 < rawMargin75 q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass75 (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N M zc de:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
  (ec:E+3*n₃<=289412) (mn:0<=M) (small:0<=N) (nt:N<=51000) (zn:0<=zc) (dn:0<=de) (mm:M<=51000) (dd:de<=428636) (dt77:de<=t) (mix73:7296*(N+M)+600*de<=170000000)
  (room:0<=(126617066:ℤ)-t-0*tau+7296*(N+M)+600*de-756*n₀-756*n₁+3236*n₃-756*E)
  (row:318854400000<=1000000*t+2561506*n₀+1280667*n₁-1201541*n₃+0*tau+259001*N+182159*M+332575*zc+106598*de):
  udx75 q t n₀ n₁ n₃ E tau N M zc de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold affineWeight;linarith only[mn,dn,room,ec,ht]
 .unfold affineWeight;linarith only[mn,dn,room,ec,hz]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin75,outerCost75,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    uA37.1,uA37.2,uA8D.1,uA8D.2,uA8B.1,uA8B.2,uA8C.1,uA8C.2,uA8A.1,uA8A.2,uA38.1,uA38.2,uA36.1,uA36.2,uA8H.1,uA8H.2,uA8G.1,uA8G.2,uA35.1,uA35.2,uA34.1,uA34.2] <;>
   linarith only[zn,dn,dd,dt77,mm,mix73,ec,mn,small,nt,row,hn0,hn1,hv,he,hz]
theorem ugr75 (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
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
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
end LowCost77
end ProximityPrize.SubmissionBinaryLower.une
