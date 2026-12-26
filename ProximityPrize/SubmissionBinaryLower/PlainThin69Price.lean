import ProximityPrize.SubmissionBinaryLower.PlainThin69Cost
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64PlainThin69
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
 26725496335-748*(n₀+n₁)+3244*n₃-748*E+4156*N
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 4352:ℤ)*(T+1)-q*(localMoment m 4352) -
  ((rankKerD (m-k) 4351:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 4351))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=358490005*q
 (W+1)*((T+1)*100905096-q*1385712225592-h*0) -
  (T+1)*1453022984277104584+q*24776434992943638782224+h*0 -
  tau*((T+1)*0-q*0-h*0)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=358490005*q
 (W-WF+2)*((T-H+1)*100862331-q*1384848481260-h*0) -
  (T-H+1)*1452117283702919823+q*24756096157148594354596+h*0 -
  tau*((T-H+1)*0-q*0-h*0)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N:ℤ):ℤ:=
 let T:ℕ:=358490005*q
 n₀*localCost q T H 8514 0 +
 n₁*localCost q T H 8514 1 +
 (E-N)*localCost q T H 8514 2 +
 N*localCost q T H 10592 2 +
 nᵣ*localCost q T H 8888 2 +
 n₃*localCost q T H 10510 3 +
 nᵣ*((feeRows 8888 4352 374 25358)*((T:ℤ)+4352*H+1)-168525648225*q) +
 N*(13361540*((T:ℤ)+1)+489213447154*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E N
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*25358+0*tau≤affineWeight n₀ n₁ n₃ E N ∧
 1048575*25353+0*tau≤affineWeight n₀ n₁ n₃ E N-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau N:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau) (ht:0≤t)
  (ec:E+3*n₃≤258719) (small:0≤N) (nt:N≤21500)
  (room:0≤(-57790327:ℤ)-t-0*tau+4156*N-748*n₀-748*n₁+5488*n₃)
  (row:312850*1000000≤1000000*t+2562937*n₀+1281382*n₁-1202726*n₃+0*tau+171840*N):
  AffinePassH41 q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;linarith only[room,ec,ht]
 ·unfold affineWeight;linarith only[room,ec,hz]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    local_8514_4352.1,local_8514_4352.2,local_8513_4351.1,local_8513_4351.2,local_8514_4351.1,local_8514_4351.2,local_8512_4351.1,local_8512_4351.2,local_10592_4352.1,local_10592_4352.2,local_10590_4351.1,local_10590_4351.2,local_8888_4352.1,local_8888_4352.2,local_8886_4351.1,local_8886_4351.2,local_10510_4352.1,local_10510_4352.2,local_10507_4351.1,local_10507_4351.2] <;>
   linarith only[small,nt,row,hn0,hn1,hv,he,hz]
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

end ProximityPrize.SubmissionBinaryLower.B64PlainThin69
