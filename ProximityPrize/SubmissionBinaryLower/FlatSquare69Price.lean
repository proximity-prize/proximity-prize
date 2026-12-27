import ProximityPrize.SubmissionBinaryLower.FlatSquare69Cost
import ProximityPrize.SubmissionBinaryLower.ThinGraded69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64FlatSquare69
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6407H16Total (exceptionalCount nativeExceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def affineWeight (n₀ n₁ n₃ E N:ℤ):ℤ:=
 26462482519-2770*(n₀+n₁)-66*n₃-2770*E+0*N
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3288:ℤ)*(T+1)-q*(localMoment m 3288) -
  ((rankKerD (m-k) 3287:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 3287))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=580780930*q
 (W+1)*((T+1)*66529644-q*782305454736-h*5927101144) -
  (T+1)*820305832841695524+q*12088042965372587907356+h*135948671798601079118 -
  tau*((T+1)*5927101144-q*129650894227016-h*9745638083896)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=580780930*q
 (W-WF+2)*((T-H+1)*66496263-q*781746695244-h*5921695672) -
  (T-H+1)*819719931695489775+q*12076900260606613911172+h*135796745590200611162 -
  tau*((T-H+1)*5921695672-q*129506005948952-h*9733789287080)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N:ℤ):ℤ:=
 let T:ℕ:=580780930*q
 n₀*localCost q T H 6991 0 +
 n₁*localCost q T H 6991 1 +
 (E-N)*localCost q T H 6991 2 +
 N*localCost q T H 6991 2 +
 nᵣ*localCost q T H 8376 2 +
 n₃*localCost q T H 8343 3 +
 nᵣ*((feeRows 8376 3288 1385 20230)*((T:ℤ)+3288*H+1)-330407889405*q) +
 N*(0*((T:ℤ)+1)+0*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E N
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*23518+3288*tau≤affineWeight n₀ n₁ n₃ E N ∧
 1048575*23513+3287*tau≤affineWeight n₀ n₁ n₃ E N-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau N:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau) (ht:0≤t)
  (ec:E+3*n₃≤268799) (small:0≤N) (nt:N≤268799)
  (cap1:n₁≤416475) (capz:tau≤416475)
  (room:0≤(1057078674:ℤ)-t-3288*tau+0*N-2770*n₀-2770*n₁+8244*n₃)
  (row:291111936007≤1000000*t+2438450*n₀+1219161*n₁-1153087*n₃-81240*tau+0*N):
  AffinePassH41 q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;linarith only[room,ec,ht]
 ·unfold affineWeight;linarith only[room,ec,hz]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    local_6991_3288.1,local_6991_3288.2,local_6990_3287.1,local_6990_3287.2,local_6991_3287.1,local_6991_3287.2,local_6989_3287.1,local_6989_3287.2,local_8376_3288.1,local_8376_3288.2,local_8374_3287.1,local_8374_3287.2,local_8343_3288.1,local_8343_3288.2,local_8340_3287.1,local_8340_3287.2] <;>
   linarith only[ec,cap1,capz,row,hn0,hn1,hv,he,hz]
theorem raw_margin_positive_H41 (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau N:ℤ) (pass:AffinePassH41 q t n₀ n₁ n₃ E tau N):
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
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega

end ProximityPrize.SubmissionBinaryLower.B64FlatSquare69
