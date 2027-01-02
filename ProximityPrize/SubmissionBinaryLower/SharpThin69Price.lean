import ProximityPrize.SubmissionBinaryLower.SharpThin69Cost
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u1U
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
 21850968287-2602*(n₀+n₁)+2786*n₃-2602*E+2702*N
def LU(q T H m k:ℕ):ℤ:=
 (rankKerD m 2820:ℤ)*(T+1)-q*(tH m 2820) -
  ((rankKerD (m-k) 2819:ℤ)*((T:ℤ)-H+1)-q*(tH (m-k) 2819))
def afL(q h:ℕ)(W tau:ℤ):ℤ:=
 let T:ℤ:=408527907*q
 (W+1)*((T+1)*46549532-q*449726663972-h*3739615630) -
  (T+1)*471572071051235100+q*5696263094940615633040+h*70242635883645069815 -
  tau*((T+1)*3739615630-q*66988669186720-h*5273792444830)
def afK(q H h:ℕ)(W WF tau:ℤ):ℤ:=
 let T:ℤ:=408527907*q
 (W-WF+2)*((T-H+1)*46521750-q*449341950750-h*3735639430) -
  (T-H+1)*471168670446903000+q*5689947675951385365750+h*70150322454190932215 -
  tau*((T-H+1)*3735639430-q*66900632145340-h*5266317189770)
def aye(q H:ℕ)(n₀ n₁ n₃ nᵣ E N:ℤ):ℤ:=
 let T:ℕ:=408527907*q
 n₀*LU q T H 5552 0 +
 n₁*LU q T H 5552 1 +
 (E-N)*LU q T H 5552 2 +
 N*LU q T H 6903 2 +
 nᵣ*LU q T H 6853 2 +
 n₃*LU q T H 8246 3 +
 nᵣ*((MY 6853 2820 1301 16503)*((T:ℤ)+2820*H+1)-218561223091*q) +
 N*(5635021*((T:ℤ)+1)+134178826054*H)
def KX(q H h:ℕ)(t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=OO n₀ n₁ n₃ E N
 afL q h W tau-afK q H h W (t+5242874) tau -
  2*aye q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N
def MC(q:ℕ)(t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*19323+2820*tau<=OO n₀ n₁ n₃ E N /\
 1048575*19318+2819*tau<=OO n₀ n₁ n₃ E N-(t+5242874) /\
 0 < KX q (5*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < KX q (42*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < KX q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD tH in
theorem abt(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau N:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)(ht:0<=t)
  (ec:E+3*n₃<=299639)(small:0<=N)(nt:N<=80000)
  (pl:t+2*(n₀+n₁)<=537680)(ti:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(dz:tau<=t)
  (room:0<=(801754322:ℤ)-t-2820*tau+2702*N-2576*n₀-2576*n₁+10540*n₃)
  (row:292557725112<=1000000*t+2349896*n₀+1174828*n₁-1187785*n₃-85475*tau+156100*N):
  MC q t n₀ n₁ n₃ E tau N:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·unfold OO;linarith only[pl,ti,dz,room,ec,ht,he,hv,hz,nt]
 ·unfold OO;linarith only[pl,ti,dz,room,ec,hz,he,hv,ht,nt]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[KX,OO,afL,afK,aye,LU,MY,
    ebC.1,ebC.2,ebA.1,ebA.2,ebB.1,ebB.2,eby.1,eby.2,ebQ.1,ebQ.2,ebP.1,ebP.2,ebN.1,ebN.2,ebL.1,ebL.2,eb7.1,eb7.2,ebR.1,ebR.2]<;>
   linarith only[pl,ti,dz,small,nt,row,hn0,hn1,hv,he,hz,ht,room,ec]
theorem ugr(q H h:ℕ)(hq:q=1\/q=2)
  (hlo:5*q<=H)(hhi:H<=42*q)(hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau N:ℤ)(pass:MC q t n₀ n₁ n₃ E tau N):
  0 < KX q H h t n₀ n₁ n₃ E tau N:=by
 obtain⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < KX q (5*q) 0 t n₀ n₁ n₃ E tau N:=c0
 have p1:0 < KX q (42*q) 0 t n₀ n₁ n₃ E tau N:=c1
 have p2:0 < KX q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=c2
 have eq:37*(q:ℤ)*KX q H h t n₀ n₁ n₃ E tau N =
   (42*(q:ℤ)-H)*KX q (5*q) 0 t n₀ n₁ n₃ E tau N +
   ((H:ℤ)-5*q-h)*KX q (42*q) 0 t n₀ n₁ n₃ E tau N +
   (h:ℤ)*KX q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=by
  unfold KX afL afK aye LU;push_cast;ring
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
end ProximityPrize.SubmissionBinaryLower.u1U
