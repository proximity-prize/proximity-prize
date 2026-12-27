import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64Grid72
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
open B6430StrongFourthGates (moments_eq_affineMoments)
private theorem g2_src_prefix0:affineMoments 1048575 912 5180 912 = ![416328,252849872,0,265131928107464,181217672861451644,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_full:affineMoments 1048575 912 5180 5180 = ![4310878,12113700830,0,12702121946450618,44257105880514129680,0,0,0]:=by
 apply extendPairReceipt 1048575 912 5180 912 2134 0 913 0 912 0 0 (by decide) _ _ g2_src_prefix0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_moments:
  moments 1048575 912 5180 = (4310878,12113700830,12702121946450618,44257105880514129680):=by
 rw[moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_prefix0:affineMoments 1048575 911 5175 911 = ![415416,252019040,0,264260738858480,180424019455627220,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_full:affineMoments 1048575 911 5175 5175 = ![4302052,12077108004,0,12663751629893208,44080722764681515536,0,0,0]:=by
 apply extendPairReceipt 1048575 911 5175 911 2132 0 912 0 911 0 0 (by decide) _ _ g2_cof_prefix0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_moments:
  moments 1048575 911 5175 = (4302052,12077108004,12663751629893208,44080722764681515536):=by
 rw[moments_eq_affineMoments,g2_cof_full];rfl
theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*5179≤W) (r:q*5179≤T+1):
  (linearDimension 1048575 W 912 q T 5179 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*4310878-q*12113700830) -
    (((T:ℤ)+1)*12702121946450618-q*44257105880514129680):=by
 have ss:=dimension_eq_moments 1048575 W 912 q T 5179 1 (by decide) (by decide) h r
 dsimp only at ss;rw[g2_src_moments] at ss;dsimp only at ss;zify at ss;linear_combination ss
theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤W) (hT:H≤T)
  (h:1048575*5174≤W-WF) (r:q*5174≤T-H+1):
  (linearDimension 1048575 (W-WF) 911 q (T-H) 5174 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*4302052-q*12077108004) -
    (((T:ℤ)-H+1)*12663751629893208-q*44080722764681515536):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 911 q (T-H) 5174 2 (by decide) (by decide) h r
 dsimp only at cs;rw[g2_cof_moments] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1126,2566284903,240,128,428437,11562429521,(if q=1 then 14126617272 else 22473086715),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 1738 8831 9623641552 294784800 q (513382567*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_1738_912:rankKerD 1738 912=2160770447∧localMoment 1738 912=3223160750854:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_1737_911:rankKerD 1737 911=2156164747∧localMoment 1737 911=3214029356868:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_1738_911:rankKerD 1738 911=2158917705∧localMoment 1738 911=3219533237922:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_1736_911:rankKerD 1736 911=2153413612∧localMoment 1736 911=3208531808916:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2582_912:rankKerD 2582 912=5137207765∧localMoment 2582 912=10501369559986:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2580_911:rankKerD 2580 911=5123896510∧localMoment 2580 911=10465476660920:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2581_911:rankKerD 2581 911=5128186257∧localMoment 2581 911=10477616396876:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_1822_912:rankKerD 1822 912=2398749545∧localMoment 1822 912=3709001531706:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_1820_911:rankKerD 1820 911=2390863930∧localMoment 1820 911=3692750435920:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2078_912:rankKerD 2078 912=3203443177∧localMoment 2078 912=5488187490874:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2075_911:rankKerD 2075 911=3190489870∧localMoment 2075 911=5458494833420:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B64Grid72


set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64Grid72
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
 5486860175-168*(n₀+n₁)+512*n₃-168*E+1688*N
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 912:ℤ)*(T+1)-q*(localMoment m 912) -
  ((rankKerD (m-k) 911:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 911))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=513327463*q
 (W+1)*((T+1)*4310878-q*12113700830-h*0) -
  (T+1)*12702121946450618+q*44257105880514129680+h*0 -
  tau*((T+1)*0-q*0-h*0)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=513327463*q
 (W-WF+2)*((T-H+1)*4302052-q*12077108004-h*0) -
  (T-H+1)*12663751629893208+q*44080722764681515536+h*0 -
  tau*((T-H+1)*0-q*0-h*0)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N M:ℤ):ℤ:=
 let T:ℕ:=513344263*q
 n₀*localCost q T H 1738 0 +
 (n₁-M)*localCost q T H 1738 1 +
 M*localCost q T H 2582 1 +
 M*(2620198*((T:ℤ)+912*H+1)) +
 (E-N)*localCost q T H 1738 2 +
 N*localCost q T H 2582 2 +
 nᵣ*localCost q T H 1822 2 +
 n₃*localCost q T H 2078 3 +
 nᵣ*((feeRows 1822 912 84 5179)*((T:ℤ)+912*H+1)-1607612678*q) +
 N*(204071*((T:ℤ)+1)+200000000000*q+724152*((T:ℤ)+1)+6183698508*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N M L:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E (N+M)
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  (-2*1054*200*L*(513322284*q+1)) -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau N M L:ℤ):Prop:=
 1048575*5179+0*tau≤affineWeight n₀ n₁ n₃ E (N+M) ∧
 1048575*5174+0*tau≤affineWeight n₀ n₁ n₃ E (N+M)-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M L ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M L ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M L
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau N M L:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau) (ht:0≤t)
  (ec:E+3*n₃≤268799) (mn:0≤M) (small:0≤N) (nt:0≤L)
  (room:n₀+n₁≤60000) (upper:t≤417126)
  (row:315300000000≤1000000*t+2557000*n₀+1278000*n₁-1208000*n₃+262000*N+190000*M+97000*L):
  AffinePassH41 q t n₀ n₁ n₃ E tau N M L:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;linarith only[mn,room,ec,ht,small,hv]
 ·unfold affineWeight;linarith only[mn,room,ec,hz,small,hv,upper]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    local_2581_911.1,local_2581_911.2,local_1738_912.1,local_1738_912.2,local_1737_911.1,local_1737_911.2,local_1738_911.1,local_1738_911.2,local_1736_911.1,local_1736_911.2,local_2582_912.1,local_2582_912.2,local_2580_911.1,local_2580_911.2,local_1822_912.1,local_1822_912.2,local_1820_911.1,local_1820_911.2,local_2078_912.1,local_2078_912.2,local_2075_911.1,local_2075_911.2] <;>
   linarith only[mn,small,nt,row,hn0,hn1,hv,he,hz,ec,ht,room]
theorem raw_margin_positive_H41 (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau N M L:ℤ) (pass:AffinePassH41 q t n₀ n₁ n₃ E tau N M L):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau N M L:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M L:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M L:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M L:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N M L =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M L +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M L +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M L:=by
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

end ProximityPrize.SubmissionBinaryLower.B64Grid72
