import ProximityPrize.SubmissionBinaryLower.CrossPlan432
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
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
set_option maxRecDepth 34000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
namespace uAQa
def priceWitness77 (q:ℕ):CapWitness:=
 ⟨true,976,10051696140,180,135,428030,10036517601,(if q=1 then 20086116589 else 35155076875),0,0⟩
theorem priced77 (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 4800 26235 28270376999 255572999 q (591373489*q)
  (5936200000000000000*q) (priceWitness77 q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
noncomputable def excTwo {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2/\exceptional f i
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(4800*A+1380*(regular f).card+1200*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4800+(if i∈regular f then 1380 else 0)+(if i∈three f then 1200 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1380 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n m v e:ℤ):ℤ:=
 2*((4800:ℕ)*1476740+(1380:ℕ)*(2097152-n-m-v-e)+(1200:ℕ)*v+(1:ℕ)*e)-1
private def part (M:Fin 8->ℕ) (q h:ℕ) (W tau T:ℤ):ℤ:=
 W*((T+1)*M 0-q*M 1-h*M 2)-(T+1)*M 3+q*M 4+h*M 5-
 tau*((T+1)*M 2-q*M 6-h*M 7)
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 part (affineMoments 1048575 (3000:ℕ) (14235:ℕ) ((14235:ℕ)+(3000:ℕ)+1)) q h (W+1) tau ((591247489:ℕ)*q)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 part (affineMoments 1048575 ((3000:ℕ)-1) ((14235:ℕ)-4) ((14235:ℕ)-4+((3000:ℕ)-1)+1)) q h (W-WF+2) tau ((591247489:ℕ)*q-H)
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m (3000:ℕ):ℤ)*(T+1)-q*localMoment m (3000:ℕ)-
 ((rankKerD (m-k) ((3000:ℕ)-1):ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) ((3000:ℕ)-1))
def groupedDebt (q H:ℕ) (n m v nr e:ℤ):ℤ:=
 let T:=(591247489:ℕ)*q
 n*localCost q T H (4800:ℕ) 0+m*localCost q T H (4800:ℕ) 1+
 e*localCost q T H ((4800:ℕ)+(1:ℕ)) 2+nr*localCost q T H ((4800:ℕ)+(1380:ℕ)) 2+
 v*localCost q T H ((4800:ℕ)+(1200:ℕ)) 3+
 nr*((feeRows ((4800:ℕ)+(1380:ℕ)) (3000:ℕ) (1380:ℕ) (14235:ℕ):ℤ)*((T:ℤ)+(3000:ℕ)*H+1)-(199027933430:ℕ)*q)+
 e*((6002:ℕ)*((T:ℤ)+1)+(51725236:ℕ)*H)
def rawMargin (q H h:ℕ) (t n m v e tau:ℤ):ℤ:=
 let W:=affineWeight n m v e
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau-
  2*groupedDebt q H n m v (2097152-n-m-v-e) e
def Width (t n m v e tau:ℤ):Prop:=
 (1048575:ℤ)*((14235:ℕ)+(3000:ℕ))+(3000:ℕ)*tau<=affineWeight n m v e/\
 (1048575:ℤ)*(((14235:ℕ)-4:ℕ)+((3000:ℕ)-1:ℕ))+((3000:ℕ)-1:ℕ)*tau<=affineWeight n m v e-(t+5242874)
def udx (q:ℕ) (t n m v e tau:ℤ):Prop:=
 Width t n m v e tau/\
 0<rawMargin q (5*q) 0 t n m v e tau/\
 0<rawMargin q (42*q) 0 t n m v e tau/\
 0<rawMargin q (42*q) (37*q) t n m v e tau
attribute [local irreducible] rankKerD localMoment in
theorem wall_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:28459469616374<100000000*t+227636240*n₀+113804170*n₁-111324451*n₃-10541928*tau+7848*E):
 udx q t n₀ n₁ n₃ E tau:=by
 have hn:0<=t:=hz.trans ht
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Width affineWeight
  constructor <;> norm_num <;> linarith only[ec,tight42,ht,hn0,hn1,hv]
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,
    part,groupedDebt,localCost,feeRows,ufc,ufa,
    uA43.1,uA43.2,uA42.1,uA42.2,uA45.1,uA45.2,uA4z.1,uA4z.2,uA6J.1,uA6J.2,uA6I.1,uA6I.2,uA57.1,uA57.2,uA55.1,uA55.2] <;>
   linarith only[row,hn,hn0,hn1,hv,he,hz]
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:28459469616374<100000000*t+227636240*n₀+113804170*n₁-111324451*n₃-10541928*tau+7848*E):
 udx q t n₀ n₁ n₃ E tau:=by
 exact wall_pass q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz plane ec tight42 upper ht row
end uAQa
end ProximityPrize.SubmissionBinaryLower
