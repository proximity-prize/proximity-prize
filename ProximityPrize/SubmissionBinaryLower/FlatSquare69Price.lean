import ProximityPrize.SubmissionBinaryLower.FlatSquare69Cost
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uu8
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
 26459965463-2772*(n₀+n₁)-66*n₃-2772*E+0*N
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3288:ℤ)*(T+1)-q*(localMoment m 3288) -
  ((rankKerD (m-k) 3287:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 3287))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=551970865*q
 (W+1)*((T+1)*66559240-q*782952977400-h*5927099500) -
  (T+1)*820984808870451720+q*12102926059632960757040+h*136004566330430558390 -
  tau*((T+1)*5927099500-q*129704199457280-h*9745632676780)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=551970865*q
 (W-WF+2)*((T-H+1)*66525850-q*782393887858-h*5921694028) -
  (T-H+1)*820398561642096808+q*12091772703691644323990+h*135852589119988010990 -
  tau*((T-H+1)*5921694028-q*129559262539832-h*9733783883252)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N:ℤ):ℤ:=
 let T:ℕ:=551970865*q
 n₀*localCost q T H 6991 0 +
 n₁*localCost q T H 6991 1 +
 (E-N)*localCost q T H 6991 2 +
 N*localCost q T H 6991 2 +
 nᵣ*localCost q T H 8377 2 +
 n₃*localCost q T H 8344 3 +
 nᵣ*((feeRows 8377 3288 1386 20239)*((T:ℤ)+3288*H+1)-331027308843*q) +
 N*(0*((T:ℤ)+1)+0*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E N
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*23527+3288*tau<=affineWeight n₀ n₁ n₃ E N /\
 1048575*23522+3287*tau<=affineWeight n₀ n₁ n₃ E N-(t+5242874) /\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
  (ec:E+3*n₃<=289412) (small:0<=N) (nt:N<=289412)
  (cap1:n₁<=428636) (capz:tau<=428636)
  (room:0<=(1787060694:ℤ)-t-3288*tau+0*N-2770*n₀-2770*n₁-66*n₃-2770*E)
  (row:294338000000<=1000000*t+2438450*n₀+1219161*n₁-1153087*n₃-81240*tau+0*N):
  udx q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold affineWeight;linarith only[room,ec,ht,he,hv,hz]
 .unfold affineWeight;linarith only[room,ec,hz,he,hv,ht]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    uA7H.1,uA7H.2,uA7F.1,uA7F.2,uA7G.1,uA7G.2,uA7E.1,uA7E.2,uA75.1,uA75.2,uA74.1,uA74.2,uA73.1,uA73.2,uA72.1,uA72.2] <;>
   linarith only[ec,cap1,capz,row,hn0,hn1,hv,he,hz,room,ht]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau N:ℤ) (pass:udx q t n₀ n₁ n₃ E tau N):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau N:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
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
end ProximityPrize.SubmissionBinaryLower.uu8
