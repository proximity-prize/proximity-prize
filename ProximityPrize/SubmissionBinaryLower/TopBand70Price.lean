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
  affineMoments 1048575 4352 25276 4352 =
   ![9472128,27475485952,0,28810093944375424,94021741587469196224,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox:
  affineMoments 1048575 4352 25276 25276 =
   ![100543838,1376566256806,0,1443432750843332826,24533638835665531683988,0,0,0]:=by
 apply udB 1048575 4352 25276 4352 10462 0 4353 0 4352 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uoy:
  moments 1048575 4352 25276 =
   (100543838,1376566256806,1443432750843332826,24533638835665531683988):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 4351 25271 4351 =
   ![9467776,27456550400,0,28790238607404800,93935351016310011200,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou:
  affineMoments 1048575 4351 25271 25271 =
   ![100501156,1375706419660,0,1442531147246346840,24513451653774467718100,0,0,0]:=by
 apply udB 1048575 4351 25271 4351 10460 0 4352 0 4351 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uov:
  moments 1048575 4351 25271 =
   (100501156,1375706419660,1442531147246346840,24513451653774467718100):=by
 rw[uj1,uou];rfl
theorem un8 (W q T:ℕ) (h:1048575*25275≤W) (r:q*25275≤T+1):
  (linearDimension 1048575 W 4352 q T 25275 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*100543838-q*1376566256806) -
    (((T:ℤ)+1)*1443432750843332826-q*24533638835665531683988):=by
 have ss:=ulF 1048575 W 4352 q T 25275 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
theorem un5 (W WF q T H:ℕ) (hW:WF≤W) (hT:H≤T)
  (h:1048575*25270≤W-WF) (r:q*25270≤T-H+1):
  (linearDimension 1048575 (W-WF) 4351 q (T-H) 25270 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*100501156-q*1375706419660) -
    (((T:ℤ)-H+1)*1442531147246346840-q*24513451653774467718100):=by
 have cs:=ulF 1048575 (W-WF) 4351 q (T-H) 25270 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1500,10751633118,275,108,427977,30345022213,(if q=1 then 41094558179 else 67017741944),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 8514 42683 46198606952 919226347 q (174522008*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA8D:rankKerD 8514 4352=248633975459∧localMoment 8514 4352=1805826076138242:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8B:rankKerD 8513 4351=248524434335∧localMoment 8513 4351=1804770067675072:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8C:rankKerD 8514 4351=248589063901∧localMoment 8514 4351=1805400867815294:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8A:rankKerD 8512 4351=248459813472∧localMoment 8512 4351=1804139415712128:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA38:rankKerD 12162 4352=542387404355∧localMoment 12162 4352=5234958984974146:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA36:rankKerD 12160 4351=542090191680∧localMoment 12160 4351=5231171724187200:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA37:rankKerD 12161 4351=542186561087∧localMoment 12161 4351=5232458713800256:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8H:rankKerD 8892 4352=273692290790∧localMoment 8892 4352=2055097816662636:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8G:rankKerD 8890 4351=273506614545∧localMoment 8890 4351=2053239375418950:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA35:rankKerD 10510 4352=395009007721∧localMoment 10510 4352=3383687597706830:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA34:rankKerD 10507 4351=394688832702∧localMoment 10507 4351=3380016658591368:=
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
 26730013391-756*(n₀+n₁)+3236*n₃-756*E+7296*N
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 4352:ℤ)*(T+1)-q*(localMoment m 4352) -
  ((rankKerD (m-k) 4351:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 4351))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=174339224*q
 (W+1)*((T+1)*100543838-q*1376566256806-h*0) -
  (T+1)*1443432750843332826+q*24533638835665531683988+h*0 -
  tau*((T+1)*0-q*0-h*0)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=174339224*q
 (W-WF+2)*((T-H+1)*100501156-q*1375706419660-h*0) -
  (T-H+1)*1442531147246346840+q*24513451653774467718100+h*0 -
  tau*((T-H+1)*0-q*0-h*0)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N M zc:ℤ):ℤ:=
 let T:ℕ:=174339224*q
 n₀*localCost q T H 8514 0 +
 (n₁-M)*localCost q T H 8514 1 +
 M*localCost q T H 12162 1 +
 M*(55181472*((T:ℤ)+4352*H+1)) +
 (E-N)*localCost q T H 8514 2 +
 N*localCost q T H 12162 2 +
 nᵣ*localCost q T H 8892 2 +
 n₃*localCost q T H 10510 3 +
 nᵣ*((feeRows 8892 4352 378 25275)*((T:ℤ)+4352*H+1)-168941361645*q) +
 N*(2889150*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+656297463744*H)-zc*16780800*((T:ℤ)+1)
def outerCost (q:ℕ) (de:ℤ):ℤ:=4513*5*(160*de*(175400606*q+1)+19211927712*(320*42*q))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E (N+M)+320*de
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc - 2*outerCost q de
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*25275+0*tau≤affineWeight n₀ n₁ n₃ E (N+M)+320*de ∧
 1048575*25270+0*tau≤affineWeight n₀ n₁ n₃ E (N+M)+320*de-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau N M zc de:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau) (ht:0≤t)
  (ec:E+3*n₃≤289394) (mn:0≤M) (small:0≤N) (nt:N≤51000) (zn:0≤zc) (dn:0≤de) (mm:M≤51000) (dd:de≤428621) (mix73:7296*(N+M)+320*de≤550000000)
  (room:0≤(8498402:ℤ)-t-0*tau+7296*(N+M)+320*de-756*n₀-756*n₁+5504*n₃)
  (row:318746425767≤1000000*t+2572178*n₀+1286003*n₁-1210361*n₃+0*tau+254905*N+182506*M+333968*zc+63614*de):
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


def outerCost75 (q:ℕ) (de:ℤ):ℤ:=4828*5*(475*de*(175400606*q+1)+19211927712*(950*42*q))
def rawMargin75 (q H h:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E (N+M)+950*de
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc - 2*outerCost75 q de
def udx75 (q:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*25275+0*tau≤affineWeight n₀ n₁ n₃ E (N+M)+950*de ∧
 1048575*25270+0*tau≤affineWeight n₀ n₁ n₃ E (N+M)+950*de-(t+5242874) ∧
 0 < rawMargin75 q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de ∧
 0 < rawMargin75 q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de ∧
 0 < rawMargin75 q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass75 (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau N M zc de:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau) (ht:0≤t)
  (ec:E+3*n₃≤289394) (mn:0≤M) (small:0≤N) (nt:N≤51000) (zn:0≤zc) (dn:0≤de) (mm:M≤51000) (dd:de≤428621) (dt77:de≤t) (mix73:7296*(N+M)+950*de≤550000000)
  (room:0≤(8498402:ℤ)-t-0*tau+7296*(N+M)+950*de-756*n₀-756*n₁+5504*n₃)
  (row:320193714478≤1000000*t+2572178*n₀+1286003*n₁-1210361*n₃+0*tau+254905*N+182506*M+333968*zc+173875*de):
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
 ⟨true,1500,10677203287,275,108,427977,19491599206,(if q=1 then 30166705341 else 50588747162),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 8514 42683 45878606952 594676347 q (304439573*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=304256789*q
 (W+1)*((T+1)*100543838-q*1376566256806-h*0) -
  (T+1)*1443432750843332826+q*24533638835665531683988+h*0 -
  tau*((T+1)*0-q*0-h*0)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=304256789*q
 (W-WF+2)*((T-H+1)*100501156-q*1375706419660-h*0) -
  (T-H+1)*1442531147246346840+q*24513451653774467718100+h*0 -
  tau*((T-H+1)*0-q*0-h*0)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N M zc:ℤ):ℤ:=
 let T:ℕ:=304256789*q
 n₀*localCost q T H 8514 0 +
 (n₁-M)*localCost q T H 8514 1 +
 M*localCost q T H 12162 1 +
 M*(55181472*((T:ℤ)+4352*H+1)) +
 (E-N)*localCost q T H 8514 2 +
 N*localCost q T H 12162 2 +
 nᵣ*localCost q T H 8892 2 +
 n₃*localCost q T H 10510 3 +
 nᵣ*((feeRows 8892 4352 378 25275)*((T:ℤ)+4352*H+1)-168941361645*q) +
 N*(2889150*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+656297463744*H)-zc*16780800*((T:ℤ)+1)
def outerCost75 (q:ℕ) (de:ℤ):ℤ:=4923*5*(570*de*(305318171*q+1)+19051927712*(1140*42*q))
def rawMargin75 (q H h:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E (N+M)+1140*de
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc - 2*outerCost75 q de
def udx75 (q:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*25275+0*tau≤affineWeight n₀ n₁ n₃ E (N+M)+1140*de ∧
 1048575*25270+0*tau≤affineWeight n₀ n₁ n₃ E (N+M)+1140*de-(t+5242874) ∧
 0 < rawMargin75 q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de ∧
 0 < rawMargin75 q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de ∧
 0 < rawMargin75 q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass75 (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau N M zc de:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau) (ht:0≤t)
  (ec:E+3*n₃≤289394) (mn:0≤M) (small:0≤N) (nt:N≤51000) (zn:0≤zc) (dn:0≤de) (mm:M≤51000) (dd:de≤428621) (dt77:de≤t) (mix73:7296*(N+M)+1140*de≤230000000)
  (room:0≤(8498402:ℤ)-t-0*tau+7296*(N+M)+1140*de-756*n₀-756*n₁+5504*n₃)
  (row:319504078259≤1000000*t+2572152*n₀+1285990*n₁-1210348*n₃+0*tau+256385*N+182925*M+333957*zc+203958*de):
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
