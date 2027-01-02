import ProximityPrize.SubmissionBinaryLower.FlatSquare69Cost
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uu8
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
 26460818069-2774*(n₀+n₁)-68*n₃-2774*E+0*N
def LU(q T H m k:ℕ):ℤ:=
 (rankKerD m 3288:ℤ)*(T+1)-q*(tH m 3288) -
  ((rankKerD (m-k) 3287:ℤ)*((T:ℤ)-H+1)-q*(tH (m-k) 3287))
def afL(q h:ℕ)(W tau:ℤ):ℤ:=
 let T:ℤ:=657622250*q
 (W+1)*((T+1)*66559240-q*782952977400-h*5927099500) -
  (T+1)*820984808870451720+q*12102926059632960757040+h*136004566330430558390 -
  tau*((T+1)*5927099500-q*129704199457280-h*9745632676780)
def afK(q H h:ℕ)(W WF tau:ℤ):ℤ:=
 let T:ℤ:=657622250*q
 (W-WF+2)*((T-H+1)*66525850-q*782393887858-h*5921694028) -
  (T-H+1)*820398561642096808+q*12091772703691644323990+h*135852589119988010990 -
  tau*((T-H+1)*5921694028-q*129559262539832-h*9733783883252)
def aye(q H:ℕ)(n₀ n₁ n₃ nᵣ E N:ℤ):ℤ:=
 let T:ℕ:=657622250*q
 n₀*LU q T H 6991 0 +
 n₁*LU q T H 6991 1 +
 (E-N)*LU q T H 6991 2 +
 N*LU q T H 6991 2 +
 nᵣ*LU q T H 8378 2 +
 n₃*LU q T H 8344 3 +
 nᵣ*((MY 8378 3288 1387 20239)*((T:ℤ)+3288*H+1)-331230506089*q) +
 N*(0*((T:ℤ)+1)+0*H)
def KX(q H h:ℕ)(t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=OO n₀ n₁ n₃ E N
 afL q h W tau-afK q H h W (t+5242874) tau -
  2*aye q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N
def MC(q:ℕ)(t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*23527+3288*tau<=OO n₀ n₁ n₃ E N /\
 1048575*23522+3287*tau<=OO n₀ n₁ n₃ E N-(t+5242874) /\
 0 < KX q (5*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < KX q (42*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < KX q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD tH in
theorem abt(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau N:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)(ht:0<=t)
  (ec:E+3*n₃<=299639)(small:0<=N)(nt:N<=299639)
  (eVp:n₁<=434716)(capz:tau<=434716)
  (pl:t+2*(n₀+n₁)<=537680)(ti:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(dz:tau<=t)
  (room:0<=(1787079676:ℤ)-t-3288*tau+0*N-2770*n₀-2770*n₁-66*n₃-2770*E)
  (row:296004287051<=1000000*t+2438450*n₀+1219161*n₁-1153087*n₃-81240*tau+0*N):
  MC q t n₀ n₁ n₃ E tau N:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·unfold OO;linarith only[pl,ti,dz,room,ec,ht,he,hv,hz]
 ·unfold OO;linarith only[pl,ti,dz,room,ec,hz,he,hv,ht]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[KX,OO,afL,afK,aye,LU,MY,
    hAJ.1,hAJ.2,hAH.1,hAH.2,hAI.1,hAI.2,hAG.1,hAG.2,hAD.1,hAD.2,hAC.1,hAC.2,hAB.1,hAB.2,hAA.1,hAA.2]<;>
   linarith only[pl,ti,dz,ec,eVp,capz,row,hn0,hn1,hv,he,hz,room,ht]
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
end ProximityPrize.SubmissionBinaryLower.uu8
