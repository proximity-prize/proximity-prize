import ProximityPrize.SubmissionBinaryLower.SharpThin69Cost
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u1U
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
 21801761151-2576*(n₀+n₁)+2812*n₃-2576*E+2702*N
def localCost (q T H m k:ℕ):ℤ:=
 (Jcl m 2820:ℤ)*(T+1)-q*(JQS m 2820) -
  ((Jcl (m-k) 2819:ℤ)*((T:ℤ)-H+1)-q*(JQS (m-k) 2819))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=341335695*q
 (W+1)*((T+1)*46549532-q*449726663972-h*3739615630) -
  (T+1)*0x68b5c4cd5010f1c+q*0x134cb87d0c0ce98e890+h*0x3cecff92cbbc569f7 -
  tau*((T+1)*3739615630-q*66988669186720-h*5273792444830)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=341335695*q
 (W-WF+2)*((T-H+1)*46521750-q*449341950750-h*3735639430) -
  (T-H+1)*0x689ed68cf47ded8+q*0x13473e2f0a499c54cf6+h*0x3cd8802998928c0f7 -
  tau*((T-H+1)*3735639430-q*66900632145340-h*5266317189770)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N zc:ℤ):ℤ:=
 let T:ℕ:=341335695*q
 n₀*localCost q T H 5552 0 +
 n₁*localCost q T H 5552 1 +
 (E-N)*localCost q T H 5552 2 +
 N*localCost q T H 6903 2 +
 nᵣ*localCost q T H 6840 2 +
 n₃*localCost q T H 8246 3 +
 nᵣ*((feeRows 6840 2820 1288 16503)*((T:ℤ)+2820*H+1)-216733778940*q) +
 N*(5635021*((T:ℤ)+1)+134178826054*H)-zc*5635021*((T:ℤ)+1)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N zc:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E N
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N zc
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N zc:ℤ):Prop:=
 1048575*19323+2820*tau<=affineWeight n₀ n₁ n₃ E N/\
 1048575*19318+2819*tau<=affineWeight n₀ n₁ n₃ E N-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N zc/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N zc/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N zc
attribute [local irreducible] Jcl JQS in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N zc:ℤ)
  (a7:0<=n₀) (a8:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
  (ec:E+3*n₃<=279038) (small:0<=N) (nt:N<=80000) (zn:0<=zc) (zN:zc<=N)
  (room:0<=(821344538:ℤ)-t-2820*tau+2702*N-2576*n₀-2576*n₁+10540*n₃)
  (row:289408*1000000<=1000000*t+2349896*n₀+1174828*n₁-1187785*n₃-85475*tau+156100*N+242250*zc):
  udx q t n₀ n₁ n₃ E tau N zc:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;linarith only[room,ec,ht]
 ·unfold affineWeight;linarith only[room,ec,hz]
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    kWX.1,kWX.2,kWY.1,kWY.2,kWZ.1,kWZ.2,kXa.1,kXa.2,kXb.1,kXb.2,kXc.1,kXc.2,kXd.1,kXd.2,kXe.1,kXe.2,kXf.1,kXf.2,kXg.1,kXg.2] <;>
   linarith only[small,nt,zn,zN,row,a7,a8,hv,he,hz,ht,room,ec]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau N zc:ℤ) (pass:udx q t n₀ n₁ n₃ E tau N zc):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau N zc:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N zc:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N zc:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N zc:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N zc =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N zc +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N zc +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N zc:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl|rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e|e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
end ProximityPrize.SubmissionBinaryLower.u1U
