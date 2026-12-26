import ProximityPrize.SubmissionBinaryLower.PriceSiteA64y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteE32y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteP64y60
import ProximityPrize.SubmissionBinaryLower.BranchE128spread67
import ProximityPrize.SubmissionBinaryLower.ScoreSiteA32x60
import ProximityPrize.SubmissionBinaryLower.H16PassF167
import ProximityPrize.SubmissionBinaryLower.BranchE128Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE256Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert2x66
import ProximityPrize.SubmissionBinaryLower.BranchE64Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchG128Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.StationaryP64Fit65
import ProximityPrize.SubmissionBinaryLower.StationaryE256Bound64
import ProximityPrize.SubmissionBinaryLower.StationaryG32Bound64
import ProximityPrize.SubmissionBinaryLower.StationaryP128Bound64
import ProximityPrize.SubmissionBinaryLower.StableA6463
import ProximityPrize.SubmissionBinaryLower.StableE12863
import ProximityPrize.SubmissionBinaryLower.StableE3263
import ProximityPrize.SubmissionBinaryLower.StableE6463
import ProximityPrize.SubmissionBinaryLower.StableF6463
import ProximityPrize.SubmissionBinaryLower.ScoreSiteP64x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG128x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG32x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE64x60
import ProximityPrize.SubmissionBinaryLower.ScoreEarly60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseG64x60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseF32x60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseP32x60

set_option Elab.async false
section Batch68NativePlaceNonflatRatioCost6407
set_option linter.all false

section UnitCrossCubic67
namespace ProximityPrize.SubmissionBinaryLower.B67CrossCubic
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree (seeds_exact feeRows diagonalTop)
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem sourcePrefix2797:affineMoments 1048575 2796 12691 2797 = ![3913003,7293837592,0,7648132106112604,16040045059544658739,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix10269:affineMoments 1048575 2796 12691 12691 = ![31581574,221545419604,0,232306946040599152,1992358631477171144221,0,0,0]:=by
 apply extendPairReceipt 1048575 2796 12691 2797 4947 0 2796 0 2797 0 0 (by decide) _ _ sourcePrefix2797
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix10270:affineMoments 1048575 2796 12691 12692 = ![31584370,221580903640,0,232344153709740442,1992830834006243255611,0,0,0]:=by
 rw[show (12692:ℕ)=12691+1 by decide,momentsNext,sourcePrefix10269]
 decide +kernel
theorem source_moments:affineMoments 1048575 2796 12691 15488 = ![35493178,274832548962,3644962994,288182490417238014,2755324511029056793144,53849345867961851281,51354794374264,5096569017410]:=by
 apply extendPairReceipt 1048575 2796 12691 12692 1398 1 2796 2 2794 2 (-2) (by decide) _ _ sourcePrefix10270
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2796:affineMoments 1048575 2795 12687 2796 = ![3910206,7286017180,0,7639931821509910,16017117063795526315,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix10266:affineMoments 1048575 2795 12687 12688 = ![31563292,221362384922,0,232115020488301910,1990235999939673578105,0,0,0]:=by
 apply extendPairReceipt 1048575 2795 12687 2796 4946 0 2795 0 2796 0 0 (by decide) _ _ cofactorPrefix2796
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix12962:affineMoments 1048575 2795 12687 15482 = ![35469304,274559013352,3641054186,287895667866086800,2751699491164560460680,53774417942929983145,51283337458012,5089283000230]:=by
 apply extendPairReceipt 1048575 2795 12687 12688 1397 1 2794 2 2794 2 (-2) (by decide) _ _ cofactorPrefix10266
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2795 12687 15483 = ![35469304,274559013352,3641054186,287895667866086800,2751699491164560460680,53774417942929983145,51283337458012,5089283000230]:=by
 rw[show (15483:ℕ)=15482+1 by decide,momentsNext,cofactorPrefix12962]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,807,10917605540,150,155,428730,8299745014,(if q=1 then 19215253402 else 34281731678),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 4223 23875 25588161845 211609198 q (715137174*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_4223_2796:rankKerD 4223 2796=37014041420∧localMoment 4223 2796=142967515597717:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4223_2795:rankKerD 4223 2795=37004103566∧localMoment 4223 2795=142913656800133:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4224_2796:rankKerD 4224 2796=37033756046∧localMoment 4224 2796=143067287173459:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4222_2795:rankKerD 4222 2795=36984400183∧localMoment 4222 2795=142813968124677:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5417_2796:rankKerD 5417 2796=64536756917∧localMoment 5417 2796=298912496542193:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5415_2795:rankKerD 5415 2795=64465893650∧localMoment 5415 2795=298474861687205:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5630_2796:rankKerD 5630 2796=70284673955∧localMoment 5630 2796=335263541587365:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5627_2795:rankKerD 5627 2795=70182112508∧localMoment 5627 2795=334609537142437:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B67CrossCubic
namespace ProximityPrize.SubmissionBinaryLower.B67CrossCubic
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree (seeds_exact feeRows diagonalTop)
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,B6402ResidualGap.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,B6402ResidualGap.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):B6402ResidualGap.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold B6402ResidualGap.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2∧exceptional f i
private theorem excTwo_eq_exceptions {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(B6407LabelAlphabet.exceptions f).card:=rfl
private theorem excTwo_card_eq {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem tail_col_sum:(∑ i∈Finset.range 1,((2796:ℤ)+3*i+1))=2797:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 1,((2796:ℤ)+3*i+1)*(2*(i:ℤ)+15487+5*i+1))=43319936:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows (Fin n) 2796 15487 T H (fun _=> 1)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 2796 15487 T H (fun _=> 1) (fun _=> 2)) ≤
   n*(5594*((T:ℤ)+1)+43319936*H):=by
 have single:
   (∑ i:Fin 1,(((testBox 2796 15487 T H i.val).card:ℤ)-(auxBox 2796 15487 T H 2 i.val).card)) ≤
    5594*((T:ℤ)+1)+43319936*H:=by
  have hsum:(∑ i∈Finset.range 1,((2796:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(15487+5*(i:ℤ)+1)*H)) =
    5594*((T:ℤ)+1)+43319936*H:=by
   have hsplit:(∑ i∈Finset.range 1,((2796:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(15487+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((2796:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((2796:ℤ)+3*i+1)*(2*(i:ℤ)+15487+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤15487+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2796:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 2796 15487 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((testBox 2796 15487 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 2796 15487 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((auxBox 2796 15487 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(4223*A+1194*(regular f).card+1407*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4223+(if i∈regular f then 1194 else 0)+(if i∈three f then 1407 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1194 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (17486626135:ℤ)-2388*(n₀+n₁)+(426)*n₃-2386*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2796:ℤ)*(T+1)-q*(localMoment m 2796) -
  ((rankKerD (m-k) 2795:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2795))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=715019742*q
 (W+1)*((T+1)*35493178-q*274832548962-h*3644962994) -
  (T+1)*288182490417238014+q*2755324511029056793144+h*53849345867961851281 -
  tau*((T+1)*3644962994-q*51354794374264-h*5096569017410)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=715019742*q
 (W-WF+2)*((T-H+1)*35469304-q*274559013352-h*3641054186) -
  (T-H+1)*287895667866086800+q*2751699491164560460680+h*53774417942929983145 -
  tau*((T-H+1)*3641054186-q*51283337458012-h*5089283000230)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=715019742*q
 n₀*localCost q T H 4223 0 +
 n₁*localCost q T H 4223 1 +
 nₑ*localCost q T H 4224 2 +
 nᵣ*localCost q T H 5417 2 +
 n₃*localCost q T H 5630 3 +
 nᵣ*(feeRows 5417 2796 1194 12691)*((T:ℤ)+2796*H+1) +
 nₑ*(5594*((T:ℤ)+1)+43319936*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(12691+2796)+2796*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(12691+2796-5)+2795*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤510260) (ec:E+3*n₃≤255599)
  (tight42:1000*t+1317*(n₀+n₁)≤315700000+1145*n₃) (upper:t≤408626) (ht:tau≤t)
  (room:2388*(n₀+n₁)+2796*tau≤637077270)
  (row:278910*1000000≤1000000*t+2221765*n₀+1110745*n₁-1106906*n₃-110197*tau+121*E):
  AffinePassH41 q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,room]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,room]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,B6402InterpolationPrice.regularCost,
    local_4223_2796.1,local_4223_2796.2,
    local_4223_2795.1,local_4223_2795.2,
    local_4224_2796.1,local_4224_2796.2,
    local_4222_2795.1,local_4222_2795.2,
    local_5417_2796.1,local_5417_2796.2,
    local_5415_2795.1,local_5415_2795.2,
    local_5630_2796.1,local_5630_2796.2,
    local_5627_2795.1,local_5627_2795.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem raw_margin_positive_H41 (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau:ℤ) (pass:AffinePassH41 q t n₀ n₁ n₃ E tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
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
private theorem weight_affine (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(4223*1477460+1194*nr+1407*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(4223*1477460+1194*nr+1407*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*4223 else 0) +
    (if i∈regular f then 2*1194 else 0) +
    (if i∈three f then 2*1407 else 0) +
    (if i∈excTwo f then 2*1 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1477460:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1477460≤a)=>
  (by omega:2*(4223*1477460+1194*r+1407*t+1*e)-1 <
   a*(2*4223)+r*(2*1194)+t*(2*1407)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (4223+r+t+e) k 2796≤l+2*r):
  (2*4223:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2796*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem cleaned_weight_numeric (w wf nr nt ne:ℕ) (h1:wf≤5651500) (h2:ne+3*nt≤255599)
  (h3:w+2*1194*nr≤2*(4223*1477460+1194*nr+1407*nt+1*ne)-1+2796*(wf-1048574)):
  w≤25588161845:=by
 omega
private theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5651500) (charge:(excTwo f).card+3*(three f).card≤255599)
  (wt:weightedSupportDegree Q wY+2*1194*(regular f).card≤weight f+2796*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤25588161845:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477460:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ hi charge wt
private theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤255599)
  (wt:weightedSupportDegree Q wY+2*1194*(regular f).card≤weight f+2796*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2796≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2388 else 0))
  (gapHi:G_val f.WF f.k Az<75501):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4223:ℤ)*((Az.card:ℤ)-(A:ℤ))≤211609198:=by
 classical
 have site (i:I):
   (8446:ℤ)+(if i∈three f then (2814:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+2796*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1194 else 0) (if i∈three f then 1407 else 0)
   (if i∈excTwo f then 1 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,B6402ResidualGap.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,B6402ResidualGap.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold B6402ResidualGap.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(weightedSupportDegree Q wY:ℤ)+2388*((regular f).card:ℤ) ≤
   2*(4223*1477460+1194*((regular f).card:ℤ)+1407*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+2796*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(4223*1477460+1194*(regular f).card+1407*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(4223*1477460+1194*r+1407*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(4223*1477460+1194*((regular f).card:ℤ)+1407*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477460:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤75500:=by omega
 have hEC:((excTwo f).card:ℤ)≤255599:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(4223:ℤ)*((Az.card:ℤ)-(1477460:ℕ))≤(211609198:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 4223 0 +
   (count f.k 1:ℤ)*localCost q T H 4223 1 +
   (exceptionalCount f:ℤ)*localCost q T H 4224 2 +
   ((regular f).card:ℤ)*localCost q T H 5417 2 +
   (count f.k 3:ℤ)*localCost q T H 5630 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 4223 0 else 0) +
   (if i∈s1 then localCost q T H 4223 1 else 0) +
   (if i∈s2e then localCost q T H 4224 2 else 0) +
   (if i∈s2r then localCost q T H 5417 2 else 0) +
   (if i∈s3 then localCost q T H 5630 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[excTwo_card_eq];rfl
private theorem sum_int_sub {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem enum_finset (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem regular_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=5417∧missDepth f i=1194:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=1:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 2 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=exceptional_fibre f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤8079:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem partition_counts {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 ∧
  (three f).card=count f.k 3:=by
 classical
 have sumk:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card≤count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r≤c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤715019742*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5651500):
  wf≤2*(4223*1477460+1194*r+1407*t+1*e)-1:=by omega
private theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(12691+2796)+h*2796≤715019742*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(12691+2796-5)+h*2795≤715019742*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤8079):
  q*(2796+2*pd)≤715019742*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤8079):
  q*(2795+2*(pd-k))≤715019742*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤715019742*q+2796*H):d≤715137174*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem card_graded_congr {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem sum_test_card48 {n b:ℕ} (a:Fin n→ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (B6402RegularSystem.Tests (a j) s v J T)) =
  n*Fintype.card (B6402RegularSystem.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem payment_of_affine_H41 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5651500) (n3:(three f).card≤85200)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<75501)
  (pass:AffinePassH41 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=715019742*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤255599:=by
  have hc:=window.charge
  unfold B6407LabelAlphabet.charge at hc
  rw[excTwo_eq_exceptions]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1477460:=rfl
  rw[hA,h3,excTwo_card_eq];exact weight_affine (regular f).card _ _ _ _ part
 have roomS:1048575*(12691+2796)+2796*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477460:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(12691+2796-5)+2795*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(12691+2796)+h*2796≤T+1:=sr_bound_aux hq height hseed
 have cr:q*(12691+2796-5)+h*2795≤T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2796 q T 12691 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 2796 q T 12691 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 2796 q T 12691 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2795 q (T-H) 12687 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 2795 q (T-H) 12687 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 2795 q (T-H) 12687 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2796 q T 12691 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2795 q (T-H) 12687 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2796 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2795 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2796+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(2795+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 2796 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 2795 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2795 q (T-H) 12687 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 5417 2796 1194 12691)*((T:ℤ)+2796*H+1) +
    (exceptionalCount f:ℤ)*(5594*((T:ℤ)+1)+43319936*H)) <
   rectangleDimension 1048575 (weight f) 2796 q T 12691 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.Tests 5417 2796 1194 12691 (T+2796*H)):ℤ) =
   (feeRows 5417 2796 1194 12691:ℤ)*((T:ℤ)+2796*H+1):=by
  rw[B6402RegularSystem.card_tests 5417 2796 1194 12691 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[excTwo_card_eq])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2796 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 5417 2796 1194 12691 (T+2796*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2796 15487 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2795 q (T-H) 12687 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2796 q T 12691 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2795 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2796 15487 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 obtain ⟨e,emem,eonto⟩:=enum_finset (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2796 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2796 1194 12691 (T+2796*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2796 15487 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2795 q (T-mixed q f.F) 12687 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2796 q T 12691 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2795 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2796 15487 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2796 1194 12691 (T+2796*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 5417 2796 1194 12691 (T+2796*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2795 q (T-mixed q f.F) 12687 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2795 q (T-H) 12687 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1194:ℕ)=1194:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1194=missDepth f i)∨(∃ j,e j=i∧1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_cleared
  (J:=12691) (JB:=15487) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1194 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1194) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤715137174*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤255599:=by
  rw[excTwo_eq_exceptions,h3]
  have he:count f.k 3=(B6407LabelAlphabet.forced f).card:=by unfold count B6407LabelAlphabet.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold B6407LabelAlphabet.charge at ch
  omega
 have qw:weightedSupportDegree Q wY≤25588161845:=cleaned_weight hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (evalZContact f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold B6407Table4Common.KerD45Data.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[B6407HybridP64.eval_linePow,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (uniform_load f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4223:ℤ)*((Az z).card-(A:ℤ))≤211609198:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 4223 23875 (715137174*q) 25588161845 211609198
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost

end ProximityPrize.SubmissionBinaryLower.B67CrossCubic
end UnitCrossCubic67

section UnitNativePlaceNonflatRatioCost6407
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407TerminalResultant
open B6407ExteriorNative B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
local notation "I" => BinaryIRSProfile.Index
theorem native_auxiliary_denominator_of_ratio {D:KerD45Data} (q d e:K[X]) (m:ℕ)
  (d_ne:d≠0) (e_ne:e≠0) (coprime:IsCoprime d e)
  (odd_ne:rationalOdd (nativeBetaCoefficient D)≠0)
  (qform:planeMap q=(rationalOdd (nativeBetaCoefficient D)/(planeMap e)^m)*(planeMap d)^m):
  let f₁:=rationalOdd (nativeBetaCoefficient D)/(planeMap e)^m
  ∃ P:K[X],P≠0∧f₁=planeMap P/planeMap Ndom ∧
   (∀ i:I,2≤ D.k i→P.eval (BinaryIRSProfile.domain i)=0) ∧
   -((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree f₁:=by
 dsimp only
 let f₁:=rationalOdd (nativeBetaCoefficient D)/(planeMap e)^m
 let L:=D.gj 2*D.gj 1
 have Mdeg:=locator_degree
 have Mn:Ndom≠0:=fun z=> by rw[z,natDegree_zero] at Mdeg;omega
 have nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have Mne:=nz _ Mn
 have ene:=nz _ e_ne
 obtain ⟨O,On,Oder,Oform⟩:=quotient_derivative_square_root_polynomial L Ndom Mn
  (rationalOdd (nativeBetaCoefficient D)) odd_ne rfl
 have qFact:=qform
 change planeMap q=f₁*(planeMap d)^m at qFact
 have f₁form:f₁=planeMap O/(planeMap Ndom*(planeMap e)^m):=by
  unfold f₁
  rw[Oform,div_div]
 have clear:O*d^m=q*Ndom*e^m:=by
  apply IsFractionRing.injective K[X] E
  simp only[map_mul,map_pow]
  rw[f₁form] at qFact
  field_simp at qFact
  linear_combination -qFact
 have divides:e^m∣O*d^m:=by
  rw[clear]
  exact dvd_mul_left _ _
 have cop:IsCoprime (e^m) (d^m):=coprime.symm.pow_left.pow_right
 obtain ⟨P,fac⟩:=cop.dvd_of_dvd_mul_right divides
 have Pn:P≠0:=fun z=> On (by rw[fac,z,mul_zero])
 have Pf:f₁=planeMap P/planeMap Ndom:=by
  rw[f₁form,fac,map_mul,map_pow]
  field_simp
 have Pq:P*d^m=q*Ndom:=by
  apply IsFractionRing.injective K[X] E
  simp only[map_mul,map_pow]
  rw[Pf] at qFact
  field_simp at qFact
  linear_combination -qFact
 have highAt (i:I) (hi:2≤ D.k i):P.eval (BinaryIRSProfile.domain i)=0:=by
  let x:=BinaryIRSProfile.domain i
  have lx:L.eval x=0:=by unfold L;rw[eval_mul,native_middle_root_of_high_site i hi,mul_zero]
  have mx:Ndom.eval x=0:=locator_root i
  have ox:=congrArg (eval x) Oder
  rw[derivative_mul,eval_add,eval_mul,eval_mul,eval_pow,lx,mx,zero_mul,mul_zero,add_zero] at ox
  have h:O.eval x=0:=sq_eq_zero_iff.mp ox.symm
  by_cases en:e.eval x=0
  ·have dn:d.eval x≠0:=by
    rintro dz
    obtain ⟨U,V,bez⟩:=coprime
    have q:=congrArg (eval x) bez
    rw[eval_add,eval_mul,eval_mul,eval_one,en,dz,mul_zero,mul_zero,add_zero] at q
    exact zero_ne_one q
   have e:=congrArg (eval x) Pq
   rw[eval_mul,eval_mul,eval_pow,mx,mul_zero] at e
   exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero m dn)
  ·have e:=congrArg (eval x) fac
   rw[eval_mul,eval_pow,h] at e
   exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero m en)
 let high:=nativeHighSites D
 have roots (i:I) (hi:i∈high):(X-C (BinaryIRSProfile.domain i))^1∣P:=by
  rw[pow_one]
  exact dvd_iff_isRoot.mpr (highAt i (Finset.mem_filter.mp hi).2)
 have count:=sum_ord_le_natDegree_of_dvd high BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  P Pn (fun _=> 1) roots
 have degCount:D.n2+D.n3≤ P.natDegree:=by
  simpa only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one,high,nativeHighSites_card] using count
 refine ⟨P,Pn,Pf,highAt,?_⟩
 change -((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree f₁
 rw[Pf,spatialDegree_div (nz _ Pn) Mne,spatialDegree_algebraMap,spatialDegree_algebraMap,Mdeg]
 have eq:=D.n_sum_eq_N
 change D.n0+D.n1+D.n2+D.n3=2097152 at eq
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative
open B6407TerminalResultant B6407ExteriorHasse B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 5300
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
structure NativeNonflatRatioData {D:KerD45Data} (S:KerD45Syzygy D) (q:K[X]) where
 num:K[X]
 den:K[X]
 auxiliary:K[X]
 num_ne:num≠0
 den_ne:den≠0
 auxiliary_ne:auxiliary≠0
 numerator_denominator_coprime:IsCoprime num den
 derivative_ne:(num*den).derivative≠0
 wronskian_form:planeMap q=(planeMap auxiliary/planeMap Ndom)*(planeMap num)^2
 auxiliary_high_roots: ∀ i:I,2≤ D.k i→auxiliary.eval (BinaryIRSProfile.domain i)=0
 auxiliary_three: ∀ i:I,3≤ D.k i→2≤auxiliary.rootMultiplicity (BinaryIRSProfile.domain i)
 auxiliary_degree:spatialDegree (planeMap auxiliary/planeMap Ndom)=
  spatialDegree (rationalOdd (nativeBetaCoefficient D))-2*(den.natDegree:ℤ)
 derivative_degree:2*((num*den).derivative.natDegree:ℤ)+
  spatialDegree (rationalOdd (nativeBetaCoefficient D))≤4*(den.natDegree:ℤ)+((D.W_F:ℤ)-5242874)
 odd_degree:spatialDegree (rationalOdd (nativeBetaCoefficient D))≤(D.W_F:ℤ)-5242874
 plane_excess:5*max 0 (spatialDegree (planeValue S)-1048575)≤
  2*((D.W_F:ℤ)-5242874-spatialDegree (rationalOdd (nativeBetaCoefficient D)))
theorem native_nonflat_ratio_data {D:KerD45Data} (S:KerD45Syzygy D) (p0:S.P0=0)
  (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261)
  (q r:K[X]) (qn:q≠0)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (O_ne:rationalOdd (nativeBetaCoefficient D)≠0)
  (ratioRoot:E) (ratio:ratioRoot^2=planeMap q/rationalOdd (nativeBetaCoefficient D))
  (nonflat:rationalDerivative ratioRoot≠0):Nonempty (NativeNonflatRatioData S q):=by
 let f:=nativeBetaCoefficient D
 let O:=rationalOdd f
 let φ:=spatialDegree O
 let t:ℤ:=D.W_F-5242874
 let ell:ℤ:=D.n0+D.n1
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 have nz (p:K[X]) (pn:p≠0):planeMap p≠0:=fun z=> pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have Mn:Ndom≠0:=fun z=> by have h:=locator_degree;rw[z,natDegree_zero] at h;omega
 have Mne:=nz _ Mn
 have abn:a*b≠0:=mul_ne_zero D.g2_ne_zero bn
 have fne:f≠0:=div_ne_zero (nz _ abn) Mne
 have qne:=nz _ qn
 have lamCoeffNe:=locator_structure.2.1
 let lam:=planeMap (C (Ndom.coeff 1))
 have lamNe:=nz _ (C_ne_zero.mpr lamCoeffNe)
 have lamDegree:spatialDegree lam=0:=by unfold lam;rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have qSq:(planeMap q)^2=lam*f+planeMap Ndom*O^2:=by
  have eq:planeMap (a*b)=planeMap Ndom*f:=by
   unfold f nativeBetaCoefficient a b
   field_simp
  rw[←map_pow,q2,←rationalDerivative_algebraMap]
  change rationalDerivative (planeMap (a*b))=_
  rw[eq,rationalDerivative_mul,rationalDerivative_algebraMap,locator_structure.1]
  rfl
 have fw:spatialDegree f≤2*t-2:=by
  have la:=D.natDegree_gj_le 2
  have lb:=D.natDegree_gj_le 1
  have lo:=D.hWF_lo
  change a.natDegree≤ D.W_F+1-5242875 at la
  change b.natDegree≤ D.W_F+1-3145725 at lb
  change 5242875≤ D.W_F+1 at lo
  have productDegree:(a*b).natDegree=a.natDegree+b.natDegree:=natDegree_mul D.g2_ne_zero bn
  change spatialDegree (planeMap (a*b)/planeMap Ndom)≤_
  rw[spatialDegree_div (nz _ abn) Mne,spatialDegree_algebraMap,spatialDegree_algebraMap,
   locator_degree,productDegree]
  dsimp only[t];omega
 have lower: -ell≤φ:=by
  let high:=(nativeHighSites D).map BinaryIRSProfile.domain
  have hw (x:K) (hx:x∈high):(a*b).eval x=0:=by
   obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
   unfold b
   rw[eval_mul,native_middle_root_of_high_site i (Finset.mem_filter.mp hi).2,mul_zero]
  have hM (x:K) (hx:x∈high):Ndom.eval x=0:=by
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
   exact locator_root i
  have n:=degree_of_quotient_derivative_square_root (a*b) Ndom Mn O O_ne rfl high hw hM
  simp only[high,Finset.card_map,nativeHighSites_card,locator_degree] at n
  change (((D.n2+D.n3):ℕ):ℤ)≤(2097152:ℤ)+φ at n
  have partition:=D.n_sum_eq_N
  change D.n0+D.n1+D.n2+D.n3=2097152 at partition
  dsimp only[ell]
  omega
 have qDegree:(q.natDegree:ℤ)=1048576+φ:=by
  have dom:spatialDegree (lam*f)< spatialDegree (planeMap Ndom*O^2):=by
   rw[spatialDegree_mul lamNe fne,lamDegree,zero_add,spatialDegree_mul Mne (pow_ne_zero 2 O_ne),
    spatialDegree_algebraMap,locator_degree,spatialDegree_pow O_ne,Nat.cast_ofNat]
   change D.W_F+1-5242875+2*(D.n0+D.n1)<510261 at width
   have lo:=D.hWF_lo
   change 5242875≤ D.W_F+1 at lo
   dsimp only[ell,t] at lower fw
   change spatialDegree f<2097152+2*φ
   omega
  have e:=(spatialDegree_add_of_lt (mul_ne_zero lamNe fne) (mul_ne_zero Mne (pow_ne_zero 2 O_ne)) dom).2
  rw[←qSq,spatialDegree_pow qne,spatialDegree_algebraMap,
   spatialDegree_mul Mne (pow_ne_zero 2 O_ne),spatialDegree_pow O_ne,spatialDegree_algebraMap,locator_degree] at e
  change (2:ℤ)*(q.natDegree:ℤ)=2097152+2*φ at e
  omega
 obtain ⟨d,e,en,cop,re⟩:=common_fraction_representation ratioRoot
 have dne:d≠0:=by
  intro z
  have r:=ratio
  rw[re,z,map_zero,zero_div,zero_pow (by decide)] at r
  exact div_ne_zero qne O_ne r.symm
 have diff:(d*e).derivative≠0:=fun h=> nonflat (re.symm ▸ (beta_quotient_flat_iff_polynomial en).mpr h)
 let O₀:=O/(planeMap e)^2
 have O₀n:O₀≠0:=div_ne_zero O_ne (pow_ne_zero 2 (nz _ en))
 have qform:planeMap q=O₀*(planeMap d)^2:=by
  rw[re,div_pow] at ratio
  have h:=(div_eq_iff O_ne).mp ratio.symm
  unfold O₀
  rw[h]
  ring
 obtain ⟨A,An,Af,highRoots,_⟩:=native_auxiliary_denominator_of_ratio q d e 2 dne en cop O_ne qform
 let Y₀:=Ndom*e^4+d^4
 have Yd:Y₀.derivative=C (Ndom.coeff 1)*e^4:=by
  unfold Y₀
  rw[derivative_add,derivative_mul,derivative_fourth,derivative_fourth,locator_structure.1,mul_zero,add_zero,add_zero]
 have Yn:Y₀≠0:=fun z=> by
  rw[z,derivative_zero] at Yd
  exact mul_ne_zero (C_ne_zero.mpr lamCoeffNe) (pow_ne_zero 4 en) Yd.symm
 have yf:lam*f=O₀^2*planeMap Y₀:=by
  have e₀:O₀^2*(planeMap e)^4=O^2:=by
   unfold O₀
   field_simp[nz _ en]
  rw[qform,mul_pow] at qSq
  simp only[Y₀,map_add,map_mul,map_pow]
  linear_combination -qSq+planeMap Ndom*e₀-
   CharTwo.two_eq_zero (R:=E)*planeMap Ndom*O₀^2*(planeMap e)^4
 have O₀deg:spatialDegree O₀=φ-2*(e.natDegree:ℤ):=by
  unfold O₀
  rw[spatialDegree_div O_ne (pow_ne_zero 2 (nz _ en)),spatialDegree_pow (nz _ en),spatialDegree_algebraMap]
  simp only[φ,O,f,Nat.cast_ofNat]
 have ye:=congrArg spatialDegree yf
 rw[spatialDegree_mul lamNe fne,lamDegree,zero_add,spatialDegree_mul (pow_ne_zero 2 O₀n) (nz _ Yn),
  spatialDegree_pow O₀n,O₀deg,spatialDegree_algebraMap,Nat.cast_ofNat] at ye
 have Ylow:4*e.natDegree+1≤ Y₀.natDegree:=by
  have d:Y₀.derivative≠0:=by rw[Yd];exact mul_ne_zero (C_ne_zero.mpr lamCoeffNe) (pow_ne_zero _ en)
  have ld:Y₀.natDegree≠0:=fun z=> d (derivative_of_natDegree_zero z)
  have h:=natDegree_derivative_lt ld
  rw[Yd,natDegree_mul (C_ne_zero.mpr lamCoeffNe) (pow_ne_zero _ en),natDegree_C,natDegree_pow,zero_add] at h
  omega
 have phiUpper:φ≤ t:=by omega
 obtain ⟨low,high,low0,low4,hd,split⟩:=native_locator_power_split 2 (by decide)
 have dCap:=beta_level_derivative_cap 2 Ndom low high d e Y₀ ⟨low0,low4⟩ en hd split rfl
 change (d*e).derivative.natDegree≤ e.natDegree+Y₀.natDegree/4 at dCap
 have degBound:2*((d*e).derivative.natDegree:ℤ)+φ≤4*(e.natDegree:ℤ)+t:=by omega
 have planeBound:5*max 0 (spatialDegree (planeValue S)-1048575)≤2*(t-φ):=by
  by_cases z:planeValue S=0
  ·simp[z,spatialDegree]
   omega
  have Rn:planeMap r≠0:=by
   have centre:=native_zero_P0_centre S p0 (planeMap q) (planeMap r) (planeMap Ndom) Mne
    (by rw[←map_pow,q2]) (by rw[←map_pow,r2])
   rw[centre]
   exact mul_ne_zero qne (pow_ne_zero 2 z)
  have e:=native_plane_wronskian_product S 1 0
  rw[←r2,map_pow] at e
  let product:=b*((D.Pj 0).comp (X^2))+c*((D.Pj 1).comp (X^2))
  change (planeMap r)^2*planeValue S=planeMap product at e
  have Edeg:=congrArg spatialDegree e
  have centre:=native_zero_P0_centre S p0 (planeMap q) (planeMap r) (planeMap Ndom) Mne
   (by rw[←map_pow,q2]) (by rw[←map_pow,r2])
  rw[spatialDegree_mul (pow_ne_zero 2 Rn) z,spatialDegree_pow Rn,centre,
   spatialDegree_mul qne (pow_ne_zero 2 z),spatialDegree_pow z,spatialDegree_algebraMap,
   spatialDegree_algebraMap,qDegree] at Edeg
  have pb:=D.two_mul_natDegree_Pj_le 1
  have pc:=D.two_mul_natDegree_Pj_le 0
  have lb:=D.natDegree_gj_le 1
  have lc:=D.natDegree_gj_le 0
  change 2*(D.Pj 1).natDegree≤ D.W_F-2097150 at pb
  change 2*(D.Pj 0).natDegree≤ D.W_F at pc
  change b.natDegree≤ D.W_F+1-3145725 at lb
  change c.natDegree≤ D.W_F+1-1048575 at lc
  have dProduct:(product.natDegree:ℤ)≤7340024+2*t:=by
   unfold product
   have le:=natDegree_add_le (b*(D.Pj 0).comp (X^2)) (c*(D.Pj 1).comp (X^2))
   have left:=natDegree_mul_le (p:=b) (q:=(D.Pj 0).comp (X^2))
   have right:=natDegree_mul_le (p:=c) (q:=(D.Pj 1).comp (X^2))
   rw[natDegree_comp_X_sq] at left right
   have low:=D.hWF_lo
   change 5242875≤ D.W_F+1 at low
   dsimp only[t]
   omega
  norm_num only [Nat.cast_ofNat] at Edeg
  omega
 have triple (i:I) (hi:3≤D.k i):2≤A.rootMultiplicity (BinaryIRSProfile.domain i):=by
  let x:=BinaryIRSProfile.domain i
  have mid:3≤b.rootMultiplicity x:=by
   have h:=(le_rootMultiplicity_iff bn).mpr (B6407HighThreeProfile.native_middle_contact i)
   change 2*D.k i-3≤b.rootMultiplicity x at h
   omega
  have mx:Ndom.eval x=0:=locator_root i
  have lo:0<Ndom.rootMultiplicity x:=(rootMultiplicity_pos Mn).mpr mx
  have yl:Y₀.rootMultiplicity x≤1:=by
   by_cases hy:Y₀.eval x=0
   ·have dx:d.eval x=0:=by
     simp only[Y₀,eval_add,eval_mul,eval_pow,mx,zero_mul,zero_add] at hy
     exact eq_zero_of_pow_eq_zero hy
    have ex:e.eval x≠0:=by
     intro ex
     obtain ⟨B,G,bez⟩:=cop
     have h:=congrArg (eval x) bez
     rw[eval_add,eval_mul,eval_mul,eval_one,dx,ex,mul_zero,mul_zero,add_zero] at h
     exact zero_ne_one h
    have nd:Y₀.derivative.eval x≠0:=by
     rw[Yd,eval_mul,eval_C,eval_pow]
     exact mul_ne_zero lamCoeffNe (pow_ne_zero _ ex)
    have nn:Y₀.derivative≠0:=fun h=>nd (by rw[h,eval_zero])
    have h:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Y₀ x nn
    rw[rootMultiplicity_eq_zero nd] at h
    omega
   ·rw[rootMultiplicity_eq_zero hy];omega
  have relation:C (Ndom.coeff 1)*(a*b)*Ndom=A^2*Y₀:=by
   apply IsFractionRing.injective K[X] E
   change lam*(planeMap (a*b)/planeMap Ndom)=O₀^2*planeMap Y₀ at yf
   change planeMap (C (Ndom.coeff 1)*(a*b)*Ndom)=planeMap (A^2*Y₀)
   change O₀=planeMap A/planeMap Ndom at Af
   rw[Af] at yf
   unfold lam at yf
   simp only [map_mul,map_pow] at yf ⊢
   field_simp [Mne] at yf
   linear_combination yf
  have eq:=congrArg (rootMultiplicity x) relation
  rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr lamCoeffNe) abn) Mn),
   rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr lamCoeffNe) abn),rootMultiplicity_mul abn,
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 An) Yn),pow_two,
   rootMultiplicity_mul (mul_ne_zero An An)] at eq
  change 2≤A.rootMultiplicity x
  omega
 exact ⟨⟨d,e,A,dne,en,An,cop,diff,by rw[qform,←Af],highRoots,triple,by rw[←Af];exact O₀deg,
  degBound,phiUpper,planeBound⟩⟩
end
section
open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative B6407HighThreeProfile
open B6407TerminalResultant B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5500
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "Lx" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] Lx)
local notation (priority := high) "X" => Polynomial.X
private theorem eval_ne_zero_of_coprime {F:Type*} [Field F] {a b:F[X]}
  (cop:IsCoprime a b) {x:F} (hb:b.eval x=0):a.eval x≠0:=by
 intro ha
 obtain ⟨u,v,h⟩:=cop
 have e:=congrArg (eval x) h
 rw[eval_add,eval_mul,eval_mul,eval_one,ha,hb,mul_zero,mul_zero,add_zero] at e
 exact zero_ne_one e
private theorem locator_order_one_for_ratio (i:I):Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=locator_structure
 have dn:Ndom.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have mn:Ndom≠0:=fun z=> dn (by rw[z,derivative_zero])
 have p:=(rootMultiplicity_pos mn).mpr (locator_root i)
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom (BinaryIRSProfile.domain i) dn
 rw[line,rootMultiplicity_C] at d
 omega
noncomputable def nativeHighMiss (D:KerD45Data) (n d:K[X]):Finset I:=
 (nativeHighSites D).filter fun i=> n.eval (BinaryIRSProfile.domain i)≠D.y i*d.eval (BinaryIRSProfile.domain i)
private theorem high_miss_price {D:KerD45Data} (S:KerD45Syzygy D) (p q r n d:K[X])
  (bn:D.gj 1≠0) (qn:q≠0) (dn:d≠0) (vRep:planeValue S=planeMap n/planeMap d)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (centre:planeMap r=planeMap q*(planeValue S)^2)
  (i:I) (hi:2≤ D.k i) (small:D.k i≤4) (miss:i∈nativeHighMiss D n d):
  5*((d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)+1)+4*((D.k i:ℤ)-2)≤
    2*(q.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 let x:=BinaryIRSProfile.domain i
 let v:=planeValue S
 let B:=D.gj 1
 let n₀:=n+d*C (D.y i)
 have nz (P:K[X]) (Pn:P≠0):planeMap P≠0:=fun z=> Pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have mismatch:=(Finset.mem_filter.mp miss).2
 have nEval:n₀.eval x≠0:=by
  intro z
  unfold n₀ at z
  rw[eval_add,eval_mul,eval_C] at z
  exact mismatch ((eq_neg_of_add_eq_zero_left z).trans (by rw[CharTwo.neg_eq,mul_comm]))
 have n₀n:n₀≠0:=fun z=> nEval (by simp[z])
 let V₀:=v+planeMap (C (D.y i))
 have V₀f:V₀=planeMap n₀/planeMap d:=by
  unfold V₀ v n₀
  rw[vRep,map_add,map_mul]
  have:=nz _ dn
  field_simp<;>ring
 have V₀n:V₀≠0:=V₀f.symm ▸ div_ne_zero (nz _ n₀n) (nz _ dn)
 have V₀ord:ord x V₀=-(d.rootMultiplicity x:ℤ):=by
  rw[V₀f,ord_fraction _ n₀n dn,rootMultiplicity_eq_zero nEval,Nat.cast_zero,zero_sub]
 let y:=C (D.y i)
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*y
 let h:=D.f1.eval y
 let R:=r+q*y^2
 have unshifted:planeMap R=planeMap q*V₀^2:=by
  simp only[R,V₀,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[centre]
  dsimp only[v,y]
  ring
 have rn:R≠0:=fun e=> mul_ne_zero (nz _ qn) (pow_ne_zero 2 V₀n) (by rw[←unshifted,e,map_zero])
 have rSq:R^2=(B*h).derivative:=(native_shifted_wronskians p q r y p2 q2 r2).2
 have hn:h≠0:=fun z=> pow_ne_zero 2 rn (by rw[rSq,z,mul_zero,derivative_zero])
 have δn:δ≠0:=fun z=> S.hp ((comp_X_sq_eq_zero_iff _).mp z)
 have Vq:V₀=planeMap U/planeMap δ:=by
  have:=nz _ δn
  unfold V₀ U v planeValue y
  simp only[map_add,map_mul]
  change planeMap S.R/planeMap δ+planeMap (C (D.y i))=_
  field_simp<;>ring
 have un:U≠0:=fun z=> V₀n (by rw[Vq,z,map_zero,zero_div])
 have jets:(X-C x)^8∣y-C (D.y i):=by unfold y;rw[sub_self];exact dvd_zero _
 obtain ⟨hc,hb,_⟩:=native_derivative_contacts_of_flat_lift S i small y derivative_C jets
 have cr:=mixed_wronskian_contact x B h U δ R (2*D.k i-2) (2*D.k i) un δn rn rSq hb hc
 change min ((B.rootMultiplicity x:ℤ)+((2*D.k i:ℕ):ℤ))
  ((h.rootMultiplicity x:ℤ)+((2*D.k i-2:ℕ):ℤ))≤
   2*(R.rootMultiplicity x:ℤ)+ord x (planeMap U/planeMap δ) at cr
 rw[←Vq,V₀ord] at cr
 have cOrder:=(le_rootMultiplicity_iff hn).mpr (native_horizontal_slope_contact_flat_lift i small y jets)
 have bOrder:=(le_rootMultiplicity_iff bn).mpr (native_middle_contact (D:=D) i)
 change 2*D.k i-1≤ h.rootMultiplicity x at cOrder
 change 2*D.k i-3≤ B.rootMultiplicity x at bOrder
 have ro:=congrArg (ord x) unshifted
 rw[ord_algebraMap,ord_mul _ (nz _ qn) (pow_ne_zero 2 V₀n),ord_pow _ V₀n,ord_algebraMap,V₀ord] at ro
 change 5*((d.rootMultiplicity x:ℤ)+1)+4*((D.k i:ℤ)-2)≤2*(q.rootMultiplicity x:ℤ)
 omega
private theorem pole_price {D:KerD45Data} (S:KerD45Syzygy D) (q r n d:K[X])
  (qn:q≠0) (dn:d≠0) (cop:IsCoprime n d)
  (vRep:planeValue S=planeMap n/planeMap d) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (centre:planeMap r=planeMap q*(planeValue S)^2) (x:L):
  5*((d.map jK).rootMultiplicity x:ℤ)≤2*((q.map jK).rootMultiplicity x:ℤ):=by
 let d₀:=d.map jK
 let n₀:=n.map jK
 let q₀:=q.map jK
 let r₀:=r.map jK
 let v:=extend jK (planeValue S)
 change 5*(d₀.rootMultiplicity x:ℤ)≤2*(q₀.rootMultiplicity x:ℤ)
 by_cases h:d₀.rootMultiplicity x=0
 ·rw[h];omega
 have dm:d₀≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr dn
 have dRoot:=(rootMultiplicity_pos dm).mp (Nat.pos_of_ne_zero h)
 have nEval:n₀.eval x≠0:=eval_ne_zero_of_coprime (cop.map (mapRingHom jK)) dRoot
 have nm:n₀≠0:=fun z=> nEval (by simp[z])
 have nz (p:L[X]) (pn:p≠0):J p≠0:=fun z=> pn
  ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have vForm:v=J n₀/J d₀:=by
  simpa only [v,n₀,d₀,map_div₀,extend_algebraMap] using congrArg (extend jK) vRep
 have vn:v≠0:=vForm.symm ▸ div_ne_zero (nz _ nm) (nz _ dm)
 have vOrd:ord x v=-(d₀.rootMultiplicity x:ℤ):=by
  rw[vForm,ord_fraction _ nm dm,rootMultiplicity_eq_zero nEval,Nat.cast_zero,zero_sub]
 have rForm:J r₀=J q₀*v^2:=by
  simpa only [r₀,q₀,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) centre
 have qNe:J q₀≠0:=nz _ ((Polynomial.map_ne_zero_iff (jK).injective).mpr qn)
 have rNe:J r₀≠0:=rForm ▸ mul_ne_zero qNe (pow_ne_zero 2 vn)
 have e:=native_plane_wronskian_product S 1 0
 rw[←r2,map_pow] at e
 have eq:=congrArg (extend jK) e
 simp only[map_mul,map_pow,extend_algebraMap] at eq
 have ordEq:=congrArg (ord x) eq
 change ord x ((J r₀)^2*v)=ord x (J _) at ordEq
 rw[ord_mul _ (pow_ne_zero 2 rNe) vn,ord_pow _ rNe,rForm,ord_mul _ qNe (pow_ne_zero 2 vn),
  ord_pow _ vn,ord_algebraMap,ord_algebraMap,vOrd] at ordEq
 omega
private theorem divisor_price (cost theta aux tau der:ℤ) (tau0:0≤ tau) (der0:0≤ der)
  (qForm:theta=aux+2*tau) (costBound:5*cost≤2*theta) (contact:0< tau→ tau-1≤ der):
  cost≤ max 0 aux+der:=by
 by_cases h:0< tau
 ·have:=contact h
  omega
 ·omega
theorem native_nonflat_plane_cost {D:KerD45Data} (S:KerD45Syzygy D) (dataq:K[X])
  (data:NativeNonflatRatioData S dataq) (bn:D.gj 1≠0) (qn:dataq≠0)
  (p r n d:K[X]) (dn:d≠0) (cop:IsCoprime n d) (vRep:planeValue S=planeMap n/planeMap d)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:dataq^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (centre:planeMap r=planeMap dataq*(planeValue S)^2)
  (small: ∀ i,D.k i≤3):
  ((d.natDegree+(nativeHighMiss D n d).card+D.n3:ℕ):ℤ)+max 0 (spatialDegree (planeValue S)-1048575)≤
   (D.W_F:ℤ)-5242874+((D.n0+D.n1:ℕ):ℤ):=by
 let lift:=nativeDomainEmbedding
 let miss:=(nativeHighMiss D n d).map lift
 let d₀:=d.map jK
 let q₀:=dataq.map jK
 let P₀:=data.num.map jK
 let Q₀:=data.den.map jK
 let A₀:=data.auxiliary.map jK
 let M₀:=Ndom.map jK
 let aux:=J A₀/J M₀
 let diff:=(P₀*Q₀).derivative
 let triple:=(Finset.univ.filter fun i:I=>D.k i=3).map lift
 let sites:=d₀.roots.toFinset∪(miss∪triple)
 let low:=((Finset.univ:Finset I)\nativeHighSites D).map lift
 have nz (p:K[X]) (pn:p≠0):p.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have nzF (p:L[X]) (pn:p≠0):J p≠0:=fun z=> pn
  ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have Mn:Ndom≠0:=fun z=> by have h:=locator_degree;rw[z,natDegree_zero] at h;omega
 have df:diff=((data.num*data.den).derivative).map jK:=by
  unfold diff P₀ Q₀
  rw[←Polynomial.map_mul,derivative_map]
 have diffNe:diff≠0:=df.symm ▸ nz _ data.derivative_ne
 have qf:J q₀=aux*(J P₀)^2:=by
  simpa only [q₀,aux,A₀,M₀,P₀,map_pow,map_mul,map_div₀,extend_algebraMap] using
   congrArg (extend jK) data.wronskian_form
 have ane:aux≠0:=div_ne_zero (nzF _ (nz _ data.auxiliary_ne)) (nzF _ (nz _ Mn))
 have qOrd (x:L):(q₀.rootMultiplicity x:ℤ)=ord x aux+2*(P₀.rootMultiplicity x:ℤ):=by
  have e:=congrArg (ord x) qf
  rw[ord_algebraMap,ord_mul _ ane (pow_ne_zero 2 (nzF _ (nz _ data.num_ne))),
   ord_pow _ (nzF _ (nz _ data.num_ne)),ord_algebraMap] at e
  norm_num only [Nat.cast_ofNat] at e
  exact e
 have contact (x:L) (h:0<(P₀.rootMultiplicity x:ℤ)):
   (P₀.rootMultiplicity x:ℤ)-1≤ diff.rootMultiplicity x:=by
  have e:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (P₀*Q₀) x diffNe
  rw[rootMultiplicity_mul (mul_ne_zero (nz _ data.num_ne) (nz _ data.den_ne))] at e
  change P₀.rootMultiplicity x+Q₀.rootMultiplicity x-1≤ diff.rootMultiplicity x at e
  omega
 let cost (x:L):ℤ:=(d₀.rootMultiplicity x:ℤ)+(if x∈miss then 1 else 0)
 have lowerCost (x:L):5*cost x≤2*(q₀.rootMultiplicity x:ℤ):=by
  unfold cost
  split_ifs with h
  ·obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h
   have nh:=(Finset.mem_filter.mp ((Finset.mem_filter.mp hi).1)).2
   have e:=high_miss_price S p dataq r n d bn qn dn vRep p2 q2 r2 centre i nh (by have:=small i;omega) hi
   change 5*((((d.map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)+1)≤
    2*((q₀.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)
   unfold q₀
   simp only[←eq_rootMultiplicity_map (jK).injective]
   omega
  ·have e:=pole_price S dataq r n d qn dn cop vRep r2 centre x
   simp only[add_zero]
   exact e
 have point (x:L) (_:x∈sites):cost x+(if x∈triple then (1:ℤ) else 0)≤
   (ord x aux).toNat+(diff.rootMultiplicity x:ℤ):=by
  by_cases ht:x∈triple
  ·rw[if_pos ht]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp ht
   have hk:3≤D.k i:=le_of_eq (Finset.mem_filter.mp hi).2.symm
   have ha:1≤ord (lift i) aux:=by
    unfold aux
    rw[ord_fraction _ (nz _ data.auxiliary_ne) (nz _ Mn)]
    change 1≤ ((A₀.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)-
     (M₀.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)
    unfold A₀ M₀
    simp only[←eq_rootMultiplicity_map (jK).injective]
    rw[locator_order_one_for_ratio i]
    have h:=data.auxiliary_three i hk
    omega
   have hcost:5*cost (lift i)+4≤2*(q₀.rootMultiplicity (lift i):ℤ)∨cost (lift i)=0:=by
    have high:i∈nativeHighSites D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    by_cases hm:i∈nativeHighMiss D n d
    ·left
     have here:lift i∈miss:=Finset.mem_map.mpr ⟨i,hm,rfl⟩
     have h:=high_miss_price S p dataq r n d bn qn dn vRep p2 q2 r2 centre i
       (by omega) (by have:=small i;omega) hm
     unfold cost
     rw[if_pos here]
     change 5*(((d.map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)+1)+4≤
      2*((q₀.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)
     unfold q₀
     simp only[←eq_rootMultiplicity_map (jK).injective]
     omega
    ·right
     have absent:lift i∉miss:=by
      intro h
      obtain ⟨j,hj,eq⟩:=Finset.mem_map.mp h
      exact hm (lift.injective eq ▸ hj)
     have ok:d.eval (BinaryIRSProfile.domain i)≠0:=by
      intro root
      have ne:=eval_ne_zero_of_coprime cop root
      apply hm
      exact Finset.mem_filter.mpr ⟨high,by rw[root,mul_zero];exact ne⟩
     unfold cost
     rw[if_neg absent,add_zero]
     change (((d.map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)=0
     rw[←eq_rootMultiplicity_map (jK).injective,rootMultiplicity_eq_zero ok,Nat.cast_zero]
   have eq:=qOrd (lift i)
   have ct:=contact (lift i)
   by_cases hp:0<(P₀.rootMultiplicity (lift i):ℤ)
   ·have h:=ct hp;omega
   ·omega
  ·rw[if_neg ht,add_zero]
   have e:=divisor_price (cost x) (q₀.rootMultiplicity x) (ord x aux) (P₀.rootMultiplicity x)
    (diff.rootMultiplicity x) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (qOrd x) (lowerCost x) (contact x)
   omega
 have all:=Finset.sum_le_sum point
 have ds:=sum_multiplicities_eq_degree d₀ sites Finset.subset_union_left
 have ds':d₀.natDegree=d.natDegree:=natDegree_map_eq_of_injective (jK).injective _
 have ms:(sites.filter (fun x=> x∈miss))=miss:=by
  ext x
  exact ⟨fun h=> (Finset.mem_filter.mp h).2,
   fun h=> Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_union_left _ h),h⟩⟩
 have times:(∑ x∈sites,if x∈triple then (1:ℤ) else 0)=(D.n3:ℤ):=
  sum_threeSiteIndicator_eq D small sites
   (show triple⊆sites from Finset.subset_union_right.trans Finset.subset_union_right)
 have part:(∑ x∈sites,cost x)=(d.natDegree:ℤ)+miss.card:=by
  simp only[cost,Finset.sum_add_distrib,←Nat.cast_sum,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,nsmul_eq_mul,mul_one,ms,ds,ds']
 rw[Finset.sum_add_distrib,part,times,Finset.sum_add_distrib,←Nat.cast_sum,←Nat.cast_sum] at all
 have diffDeg:=sum_multiplicities_le_degree diff sites
 have diffDeg':diff.natDegree=(data.num*data.den).derivative.natDegree:=by rw[df,natDegree_map_eq_of_injective (jK).injective]
 have auxLower (x:L): -(if x∈low then (1:ℤ) else 0)≤ ord x aux:=by
  unfold aux
  rw[ord_fraction _ (nz _ data.auxiliary_ne) (nz _ Mn)]
  by_cases original: ∃ i:I,jK (BinaryIRSProfile.domain i)=x
  ·obtain ⟨i,rfl⟩:=original
   change -(if lift i∈low then (1:ℤ) else 0)≤(A₀.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)-
    (M₀.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)
   unfold A₀ M₀
   simp only[←eq_rootMultiplicity_map (jK).injective]
   rw[locator_order_one_for_ratio i,Nat.cast_one]
   by_cases hi:2≤ D.k i
   ·have positive:=(rootMultiplicity_pos data.auxiliary_ne).mpr (data.auxiliary_high_roots i hi)
    split_ifs<;>omega
   ·have here:lift i∈low:=Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
     fun h=> hi (Finset.mem_filter.mp h).2⟩,rfl⟩
    rw[if_pos here]
    omega
  ·have h:=map_locator_at x (fun i y=> original ⟨i,y⟩)
   change M₀.eval x≠0 at h
   rw[rootMultiplicity_eq_zero h,Nat.cast_zero,sub_zero]
   split_ifs<;>omega
 have negBudget:(ratModel aux).denom.natDegree≤ low.card:=by
  let support:=(ratModel aux).denom.roots.toFinset
  have e:=sum_neg_ord_eq_denom_degree aux support Finset.Subset.rfl
  have lo (x:L) (_:x∈support):(-ord x aux).toNat≤(if x∈low then 1 else 0):=by
   have h:=auxLower x
   split_ifs at h ⊢<;>omega
  have h:=Finset.sum_le_sum lo
  rw[e,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at h
  exact h.trans (Finset.card_le_card (fun x hx=> (Finset.mem_filter.mp hx).2))
 have posBudget:=sum_pos_ord_le_num_degree aux sites
 have auxDeg:spatialDegree aux=spatialDegree (rationalOdd (nativeBetaCoefficient D))-2*(data.den.natDegree:ℤ):=by
  have eq:aux=extend jK (planeMap data.auxiliary/planeMap Ndom):=by
   rw[map_div₀,extend_algebraMap,extend_algebraMap]
  have nez (P:K[X]) (h:P≠0):planeMap P≠0:=fun z=> h
   ((IsFractionRing.injective K[X] E) (by simpa using z))
  rw[eq,spatialDegree_extend jK _ (div_ne_zero (nez _ data.auxiliary_ne) (nez _ Mn)),data.auxiliary_degree]
 have numDeg:((ratModel aux).num.natDegree:ℤ)=spatialDegree aux+(ratModel aux).denom.natDegree:=by
  unfold spatialDegree RatFunc.intDegree
  omega
 have lowCard:low.card=D.n0+D.n1:=by
  unfold low
  rw[Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
   BinaryIRSProfile.card_index,nativeHighSites_card]
  have h:=D.n_sum_eq_N
  change D.n0+D.n1+D.n2+D.n3=2097152 at h
  omega
 rw[diffDeg'] at diffDeg
 rw[lowCard] at negBudget
 have mc:miss.card=(nativeHighMiss D n d).card:=Finset.card_map lift
 rw[mc] at all
 have de:=data.derivative_degree
 have ph:=data.odd_degree
 have pc:=data.plane_excess
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
end UnitNativePlaceNonflatRatioCost6407
end Batch68NativePlaceNonflatRatioCost6407

section Batch68ScoreJoin60
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 1950000
set_option maxRecDepth 6600
variable {x:ℕ→ℚ} {z back:ℚ}
section
theorem caseP128x60 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have coin344:=prices ⟨31351801,15676026,-24569925,6043969,6241593,-9546152,-3962559,0,594366,12925190,0,5000000000,-3022041,54700,123911,247615,297267⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperP1280x66 (by omega)⟩
  norm_num[Line53.total,Line53.offset] at coin344
  have fine64:=band.fine hp


  have mark1:=prices ⟨33638215,1819232,-29684566,7372929,7469954,-3691073,-4841122,0,652177,50,0,5000000000,-3535871,876866,131375,250773,376351⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stP128range0x64 hp⟩
  norm_num[Line53.total,Line53.offset] at mark1
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨250123908,115228183,-420346023,103865173,107965017,-211830150,-68976822,0,9436059,158556276,0,5000000000,-50642028,12338526,1932798,3865596,5284064⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x0x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x1x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have P128high0Price:=prices ⟨31351801,15676026,-24569925,6043969,6241593,-9546152,-3962559,0,594366,12925190,0,5000000000,-3022041,54700,123911,247615,297267⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperP1280x66 hp⟩
  norm_num[Line53.total,Line53.offset] at P128high0Price
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.short41b,fine64,mark1,p0]
    · rcases band.over128 level hp with small|tall
      · linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,pp,band.cap,band.cc,band.xx,fee,gate.short63,p0,P128high0Price,small]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cc,band.xx,fee,gate.short63,fine64,p0,tall]
    · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,pp,mn,band.cc,band.xx,fee,gate.cross3,p1]
    · linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,gate.short63,fee,fine64,pp,coin344,p0,mark1]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,gate.cross3,fee,fine64,pp,P128high0Price,p1,mark1]
    · rcases gate.crossCubic with cubicRoom|cubicPaid
      · linarith only[b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark1,p1,cubicRoom]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cc,band.xx,fee,p1,cubicPaid]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark1,p1]
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.short63,fine64,mark1,p0]
    · linarith only[b.n0,b.p9,b.p13,b.p16,b.p17,b.r3,band.cap,band.cc,band.xx,gate.cross3,gate.crossFour68,band.mn,fee,fine64,pp,coin344,p1,mark1]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.r2,b.r3,pp,mn,band.cc,band.xx,fee,gate.short41b,gate.cross15,fine64,p0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,gate.short63,fee,fine64,pp,coin344]
    · left
      linarith only[b.n0,b.p9,b.p13,b.p16,b.p17,b.r3,band.cap,band.cc,band.xx,gate.cross3,gate.crossFour68,band.mn,fee,fine64,pp,coin344,p1,mark1]
  · rw[max_eq_right cut] at fee
    constructor
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,fine64,mark1,p0]
    · rcases band.over128 level hp with small|tall
      · linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.short63,p0,P128high0Price,small]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cc,band.xx,fee,cut,gate.short63,fine64,p0,tall]
    · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cc,band.xx,fee,cut,gate.cross3,p1]
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.short63,band.mn,fee,fine64,pp,cut,coin344,p0,mark1]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.cross3,band.mn,fee,fine64,pp,cut,P128high0Price,p1,mark1]
    · rcases gate.crossCubic with cubicRoom|cubicPaid
      · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark1,p1,cubicRoom]
      · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cc,band.xx,fee,cut,p1,cubicPaid]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark1,p1]
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,gate.short63,fine64,mark1,p0]
    · linarith only[b.n0,b.p8,b.p9,b.p11,b.p17,band.cc,band.xx,gate.cross3,band.mn,fee,fine64,pp,cut,coin344,p0,p1,mark1]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.r1,pp,mn,band.cc,band.xx,fee,cut,gate.short41b,gate.cross15,fine64,p0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.short63,band.mn,fee,fine64,pp,cut,coin344]
    · left
      linarith only[b.n0,b.p8,b.p9,b.p11,b.p17,band.cc,band.xx,gate.cross3,band.mn,fee,fine64,pp,cut,coin344,p0,p1,mark1]

end
section
theorem caseG128x60 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:MixWitness62 P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,duo⟩:=w
  have coin287:=prices ⟨251506889,109817879,-415363707,91490545,116191358,-188305586,-57079708,0,3264103,113197927,0,5000000000,-59936693,20,5566440,0,4250860⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x0x60 (by omega)⟩
  have coin342:=prices ⟨31351801,15676026,-24569925,5401753,6883809,-12284962,-3330223,0,223327,15692015,0,5000000000,-3648014,20,348395,0,250498⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperG1280x66 (by omega)⟩
  have coin343:=prices ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperG1281x66 (by omega)⟩
  norm_num[Line53.total,Line53.offset] at coin287 coin342 coin343
  have fine64:=band.fine hp
  have mark0:=prices ⟨32703153,1351701,-29139949,6547841,8022734,-5139069,-3999576,0,225362,50,0,5000000000,-4204193,21,392457,2639,291833⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG128range0x64 hp⟩
  norm_num[Line53.total,Line53.offset] at mark0


  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨251506889,109817879,-415363707,91490545,116191358,-188305586,-57079708,0,3264103,113197927,0,5000000000,-59936693,20,5566440,0,4250860⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x0x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p0




  have G128high0Price:=prices ⟨31351801,15676026,-24569925,5401753,6883809,-12284962,-3330223,0,223327,15692015,0,5000000000,-3648014,20,348395,0,250498⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperG1280x66 hp⟩
  norm_num[Line53.total,Line53.offset] at G128high0Price
  have G128high1Price:=prices ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperG1281x66 hp⟩
  norm_num[Line53.total,Line53.offset] at G128high1Price
  have G128gapPrice:=prices ⟨73296875,31644963,-40885418,9973636,23064221,-11448876,-11202962,-5930454,705127,50,0,5000000000,-7159767,20,899566,0,395728⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planG128gapx66 hp⟩
  norm_num[Line53.total,Line53.offset] at G128gapPrice
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.short41b,fine64,mark0,p0]
    · rcases band.over128 level hp with small|tall
      · linarith only[b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,fee,gate.short63,p0,G128high0Price,small]
      · linarith only[b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cc,fee,gate.short63,fine64,p0,G128high1Price,tall]
    · linarith only[b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,gate.crossFour68,band.mn,fee,fine64,pp,G128gapPrice,p0]
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,gate.short63,band.mn,fee,pp,coin342,G128high1Price,p0,mark0]
    · linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,gate.cross3,band.mn,fee,pp,coin342,G128high1Price,G128gapPrice,mark0]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,gate.cross3,band.mn,fee,pp,coin342,G128high1Price,G128gapPrice]
    · linarith only[b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,gate.crossFour68,band.mn,fee,fine64,pp,G128gapPrice,p0,mark0]
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.short63,fine64,mark0,p0]
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,band.cc,band.xx,gate.crossFour68,band.mn,fee,fine64,pp,G128high1Price,G128gapPrice,coin287,mark0]
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cc,gate.short41b,band.mn,fee,fine64,pp,coin343,p0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,gate.short63,band.mn,fee,pp,coin342,G128high1Price]
    · left
      linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,band.cc,band.xx,gate.crossFour68,band.mn,fee,fine64,pp,G128high1Price,G128gapPrice,coin287,mark0]
  · rw[max_eq_right cut] at fee
    constructor
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,fine64,mark0,p0]
    · rcases band.over128 level hp with small|tall
      · linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,fee,cut,gate.short63,p0,G128high0Price,small]
      · linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cc,fee,cut,gate.short63,fine64,p0,G128high1Price,tall]
    · linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,gate.crossFour68,band.mn,fee,fine64,pp,cut,G128gapPrice,p0]
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.short63,band.mn,fee,pp,cut,coin342,G128high1Price,p0,mark0]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.cross3,band.mn,fee,pp,cut,coin342,G128high1Price,G128gapPrice,mark0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,gate.cross3,band.mn,fee,pp,cut,coin342,G128high1Price,G128gapPrice]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.crossFour68,band.mn,fee,fine64,pp,cut,G128gapPrice,p0,mark0]
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,gate.short63,fine64,mark0,p0]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p11,b.p17,band.cc,gate.crossFour68,band.mn,fee,fine64,pp,cut,G128high1Price,G128gapPrice,p0]
    · linarith only[b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,band.cc,gate.short41b,band.mn,fee,fine64,pp,cut,coin343,p0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,gate.short63,band.mn,fee,pp,cut,coin342,G128high1Price]
    · left
      linarith only[b.n0,b.n3,b.p8,b.p9,b.p11,b.p17,band.cc,gate.crossFour68,band.mn,fee,fine64,pp,cut,G128high1Price,G128gapPrice,p0]

end
section
theorem caseG32x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .g 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have coin226:=prices ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG32rangei0b0x68⟩
  have coin254:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
  have coin291:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
  norm_num[Line53.total,Line53.offset] at coin226 coin254 coin291
  have mark0:=prices ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG32range0x64⟩
  norm_num[Line53.total,Line53.offset] at mark0


  have mn:=band.mn
  norm_num at mn


  have p1:=prices ⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
  norm_num[Line53.total,Line53.offset] at p2
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    have G32rangei0b068:=prices ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG32rangei0b0x68⟩
    norm_num[Line53.total,Line53.offset] at G32rangei0b068
    constructor
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,gate.cross13,gate.cross15,fee,mn,short,G32rangei0b068,coin254]
      · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cc,band.xx,fee,gate.short41b,p2,tall]
      · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,band.xx,gate.short41b,gate.cross13,fee,mn,step,G32rangei0b068,p2,coin254]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,gate.cross15,fee,mn,short,G32rangei0b068,coin254]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cc,band.xx,fee,gate.short41b,p2,tall]
      · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,gate.short63,gate.cross15,fee,mn,step,G32rangei0b068,coin291]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p1,p2]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,gate.short41b,gate.cross15,fee,mn,coin226,coin254,mark0]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,gate.cross3,fee,mn,coin226,p1,coin254]
    · linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,gate.cross3,fee,mn,coin226,p1,coin254,mark0]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p1,p2]
    · linarith only[b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,gate.short41b,gate.cross13,fee,mn,p2,coin254,mark0]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,band.cap,band.cc,band.xx,gate.cross3,gate.crossFour68,fee,mn,p1,p2,coin254]
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,mark0,p2]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,fee,gate.short63,gate.cross15,G32rangei0b068,short]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,mn,band.cc,band.xx,fee,gate.short41b,p2,tall]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,band.xx,gate.short63,gate.cross15,fee,mn,step,G32rangei0b068,coin291]
    · left
      linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,band.cap,band.cc,band.xx,gate.cross3,gate.crossFour68,fee,mn,p1,p2,coin254]
  · rw[max_eq_right cut] at fee
    have G32rangei0b068:=prices ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG32rangei0b0x68⟩
    norm_num[Line53.total,Line53.offset] at G32rangei0b068
    constructor
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.cross13,gate.cross15,fee,mn,cut,short,G32rangei0b068,coin254]
      · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,p2,tall]
      · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,gate.short41b,gate.cross13,fee,mn,cut,step,G32rangei0b068,p2,coin254]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.cross15,fee,mn,cut,short,G32rangei0b068,coin254]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,p2,tall]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,gate.short63,gate.cross15,fee,mn,cut,step,G32rangei0b068,coin291]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark0,p1,p2]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.short41b,gate.cross15,fee,mn,cut,coin226,coin254,mark0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.cross3,fee,mn,cut,coin226,p1,coin254]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.cross3,fee,mn,cut,coin226,p1,coin254,mark0]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark0,p1,p2]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.short41b,gate.cross13,fee,mn,cut,p2,coin254,mark0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,band.cap,band.cc,band.xx,gate.cross3,fee,mn,cut,p1,p2,coin254]
    · linarith only[b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,mark0,p2]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,fee,cut,gate.short63,gate.cross15,G32rangei0b068,short]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,p2,tall]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,gate.short63,gate.cross15,fee,mn,cut,step,G32rangei0b068,coin291]
    · left
      linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,band.cap,band.cc,band.xx,gate.cross3,fee,mn,cut,p1,p2,coin254]

end
section
theorem caseP64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have coin84:=prices ⟨276216666,88108458,-134840195,32258905,35161792,-67420097,-23000984,0,3691220,32970528,0,5000000000,-15196810,20,328127,1588746,1519686⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capP64variationx65⟩
  have coin85:=prices ⟨80652459,30323473,-47251074,19304718,19813251,-39117368,-12163137,2335810,1257436,50,0,5000000000,-9775631,20,420693,664315,1019641⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capP64volumex65⟩
  have coin229:=prices ⟨86774549,38383218,-47500848,14066687,24316731,-27838845,-13772407,-5271987,1649294,16911715,0,5000000000,-7722151,20,574557,460158,673916⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP64gapi0b0x68⟩
  have coin262:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 (by omega)⟩
  have coin300:=prices ⟨298262753,109817879,-415363707,102202596,105479308,-135875186,-68636716,0,9991474,83547741,0,5000000000,-48871723,10511091,1579502,3481622,5351479⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP64x0x60⟩
  norm_num[Line53.total,Line53.offset] at coin84 coin85 coin229 coin262 coin300
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨298262753,109817879,-415363707,102202596,105479308,-135875186,-68636716,0,9991474,83547741,0,5000000000,-48871723,10511091,1579502,3481622,5351479⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP64x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0


  have caprange:=prices ⟨35266273,2633261,-30632811,7575410,7741595,-15316406,-5080118,0,616732,11450859,0,5000000000,-3505199,828468,103768,176691,426684⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capP64rangex65⟩
  norm_num[Line53.total,Line53.offset] at caprange
  have capvariation:=prices ⟨276216666,88108458,-134840195,32258905,35161792,-67420097,-23000984,0,3691220,32970528,0,5000000000,-15196810,20,328127,1588746,1519686⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capP64variationx65⟩
  norm_num[Line53.total,Line53.offset] at capvariation
  have P64high0Price:=prices ⟨31351801,15676026,-24569925,5890677,6394885,-12284962,-4225125,0,749309,9190608,0,5000000000,-2774238,20,59686,290323,277429⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperP640x66⟩
  norm_num[Line53.total,Line53.offset] at P64high0Price
  have P64volumePrice:=prices ⟨80652459,30323473,-47251074,19304718,19813251,-39117368,-12163137,2335810,1257436,50,0,5000000000,-9775631,20,420693,664315,1019641⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capP64volumex65⟩
  norm_num[Line53.total,Line53.offset] at P64volumePrice
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    have P64gapi0b068:=prices ⟨86774549,38383218,-47500848,14066687,24316731,-27838845,-13772407,-5271987,1649294,16911715,0,5000000000,-7722151,20,574557,460158,673916⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP64gapi0b0x68⟩
    norm_num[Line53.total,Line53.offset] at P64gapi0b068
    have P64lowi0b068:=prices ⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP64lowi0b0x68⟩
    norm_num[Line53.total,Line53.offset] at P64lowi0b068
    constructor
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,band.cap,band.cc,band.xx,fee,gate.short41b,p0,caprange,P64volumePrice,P64lowi0b068]
    · linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,fee,gate.short63,p0,capvariation,P64high0Price]
    · linarith only[b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,gate.crossFour68,fee,coin262,p0,P64gapi0b068,coin85]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.cross15,p0,caprange,P64volumePrice]
    · linarith only[b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,gate.cross3,fee,p0,P64gapi0b068,coin84,P64high0Price]
    · linarith only[b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,gate.cross3,fee,coin300,P64gapi0b068,coin84,coin85]
    · linarith only[b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,gate.crossFour68,fee,coin262,p0,P64gapi0b068,coin85]
    · linarith only[b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,band.cap,band.cc,band.xx,fee,gate.short41b,p0,caprange,P64volumePrice,P64lowi0b068]
    · linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,band.xx,gate.crossFour68,fee,mn,p0,coin229,capvariation,P64volumePrice]
    · linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r2,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.cross15,P64volumePrice]
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,band.cap,band.cc,band.xx,fee,gate.short41b,gate.short63,gate.cross15,p0,capvariation,P64volumePrice]
    · left
      linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,band.xx,gate.crossFour68,fee,mn,p0,coin229,capvariation,P64volumePrice]
  rw[max_eq_right cut] at fee
  have P64gapi0b068:=prices ⟨86774549,38383218,-47500848,14066687,24316731,-27838845,-13772407,-5271987,1649294,16911715,0,5000000000,-7722151,20,574557,460158,673916⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP64gapi0b0x68⟩
  norm_num[Line53.total,Line53.offset] at P64gapi0b068
  have P64lowi0b068:=prices ⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP64lowi0b0x68⟩
  norm_num[Line53.total,Line53.offset] at P64lowi0b068
  constructor
  · linarith only[b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,p0,caprange,P64lowi0b068]
  · linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.short63,p0,P64high0Price]
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cap,band.cc,band.xx,gate.crossFour68,fee,mn,cut,coin262,p0,P64gapi0b068]
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,gate.cross15,p0,caprange,P64volumePrice]
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p0,P64high0Price,P64gapi0b068]
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,P64high0Price,P64gapi0b068]
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cap,band.cc,band.xx,gate.crossFour68,fee,mn,cut,coin262,p0,P64gapi0b068]
  · linarith only[b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,p0,caprange,P64lowi0b068]
  · linarith only[b.n0,b.p8,b.p9,b.p11,b.p17,band.cap,band.cc,band.xx,gate.crossFour68,fee,mn,cut,p0,coin229,capvariation,coin85]
  · linarith only[b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,b.op1,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,gate.cross15,P64volumePrice]
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.short63,p0,capvariation,P64high0Price]
  · left
    linarith only[b.n0,b.p8,b.p9,b.p11,b.p17,band.cap,band.cc,band.xx,gate.crossFour68,fee,mn,cut,p0,coin229,capvariation,coin85]

end
section
theorem caseF64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .f 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have coin82:=prices ⟨35266273,2633261,-30632811,6980509,8336497,-15316406,-2944634,0,2587473,10281452,0,5000000000,-5662033,20,337428,0,143746⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capF64rangex65⟩
  have coin248:=prices ⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF64y60p1⟩
  norm_num[Line53.total,Line53.offset] at coin82 coin248
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨380730093,109819379,-415363107,91827719,115854784,-147998317,-38161470,0,34896208,0,0,5000002400,-78643705,320,5118518,0,1947018⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF64x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0


  have c0:=prices ⟨100000360,350,-93793538,35526298,42053771,-25297564,-15340958,0,12954346,50,0,150000500,-28028758,0,1609579,0,719683⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableF64_0_63⟩
  norm_num[Line53.total,Line53.offset] at c0


  have c2:=prices ⟨921810308,360905324,-526093084,201980718,233167213,-435147331,-78871641,0,65472412,50,0,150000500,-165066338,0,11187493,2920647,3718483⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableF64_2_63⟩
  norm_num[Line53.total,Line53.offset] at c2
  have caprange:=prices ⟨35266273,2633261,-30632811,6980509,8336497,-15316406,-2944634,0,2587473,10281452,0,5000000000,-5662033,20,337428,0,143746⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capF64rangex65⟩
  norm_num[Line53.total,Line53.offset] at caprange
  have F64gapPrice:=prices ⟨67687430,28840483,-38132058,5780003,25033018,-10426111,-11559606,-6204510,1371013,50,0,5000000000,-5265997,20,745277,0,76165⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planF64gapx66⟩
  norm_num[Line53.total,Line53.offset] at F64gapPrice
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee


    constructor
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,gate.short41b,fee,mn,coin248,c0,p0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,gate.short63,fee,mn,coin248]
    · linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,gate.cross3,fee,mn,coin248,F64gapPrice]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,gate.short41b,fee,mn,coin248,coin82,p0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,gate.cross3,fee,mn,coin248,F64gapPrice]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,gate.cross3,fee,coin248,p0,F64gapPrice]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,gate.crossFour68,fee,mn,coin248,c0,F64gapPrice]
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,gate.short41b,fee,mn,coin248,caprange,c0,p0]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,c2,F64gapPrice]
    · linarith only[b.hz,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.cross13,p0,c2]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,gate.short63,fee,mn,coin248,p0]
    · left
      linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,c2,F64gapPrice]
  · rw[max_eq_right cut] at fee


    constructor
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,gate.short41b,fee,mn,cut,coin248,c0,p0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cap,band.cc,gate.short63,fee,mn,cut,coin248]
    · linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cap,band.cc,gate.cross3,fee,mn,cut,coin248,F64gapPrice]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,gate.short41b,fee,mn,cut,coin248,coin82,p0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cap,band.cc,gate.cross3,fee,mn,cut,coin248,F64gapPrice]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cap,band.cc,gate.cross3,fee,mn,cut,coin248,F64gapPrice]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cap,band.cc,gate.crossFour68,fee,mn,cut,coin248,c0,F64gapPrice]
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,gate.short41b,fee,mn,cut,coin248,caprange,c0,p0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p0,c2,F64gapPrice]
    · linarith only[b.hz,b.n1,b.p8,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,gate.cross13,p0,c2]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,gate.short63,fee,mn,cut,coin248,p0]
    · left
      linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p0,c2,F64gapPrice]

end
section
theorem caseA128x60 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have coin266:=prices ⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x2x60 (by omega)⟩
  have coin302:=prices ⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stA128range0x64 (by omega)⟩
  have coin337:=prices ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperA1280x66 (by omega)⟩
  norm_num[Line53.total,Line53.offset] at coin266 coin302 coin337
  have fine64:=band.fine hp
  have mark0:=prices ⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stA128range0x64 hp⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]


  have p1:=prices ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x1x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x2x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p2
  have A128high0Price:=prices ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperA1280x66 hp⟩
  norm_num[Line53.total,Line53.offset] at A128high0Price


  simp only[Fee53] at fee


  constructor
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,band.cap,band.cc,band.xx,gate.short41b,band.mn,fee,pp,coin266,mark0]
  · rcases band.over128 level hp with small|tall
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,gate.short63,band.mn,fee,pp,small,coin266,A128high0Price,mark0]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,band.xx,gate.short63,band.mn,fee,fine64,pp,tall,p2,coin337]
  · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,gate.cross3,band.mn,fee,fine64,pp,p1,coin337]
  · linarith only[b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,band.cap,band.cc,band.xx,gate.short63,band.mn,fee,pp,coin266,coin337,mark0]
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,gate.cross3,band.mn,fee,fine64,pp,p1,coin337,mark0]
  · rcases gate.crossCubic with cubicRoom|cubicPaid
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,gate.cross3,band.mn,fee,fine64,pp,cubicRoom,coin337,mark0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,band.mn,fee,fine64,pp,cubicPaid,p1,coin337,coin302]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cc,band.xx,fee,fine64,gate.cross3,mark0,p1,p2]
  · linarith only[b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,band.cap,band.cc,band.xx,gate.short41b,gate.short63,band.mn,fee,pp,coin266,mark0]
  · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cc,band.xx,gate.cross3,band.mn,fee,fine64,pp,p1,p2,coin337]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cc,band.xx,gate.short41b,band.mn,fee,pp,p2]
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,gate.short63,band.mn,fee,fine64,pp,coin337,coin302]
  · left
    linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cc,band.xx,gate.cross3,band.mn,fee,fine64,pp,p1,p2,coin337]

end
section
theorem caseA32x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have coin178:=prices ⟨35266273,2633261,-30632811,8111044,7205962,-5494010,-1763919,0,4133687,50,0,5000000000,-6874871,1984166,478639,0,330691⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planA32rangex66⟩
  have coin217:=prices ⟨275626986,87813618,-134840195,33710274,33710424,-67420097,-5769009,0,19752046,23182935,0,5000000000,-32129864,9480978,2106880,0,1580160⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceA32variationi0b0x68⟩
  have coin231:=prices ⟨11333980897,7062372641,-23117747681,5498093153,6060786048,-4496522920,-1303742090,122730103,3166587237,0,0,588293430,-5244761934,1519963994,361214843,0,253326979⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y60p2⟩
  norm_num[Line53.total,Line53.offset] at coin178 coin217 coin231
  have mn:=band.mn
  norm_num at mn


  have p1:=prices ⟨1635884991,1106800508,-1243534802,400281737,635087849,-403432423,-199862855,-117403056,235924632,0,0,5000000000,-381407727,113243844,24574548,0,18873971⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA32x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨143378272,109703944,-269915584,74603930,64694292,-139298182,-26419073,0,13356907,0,0,5000000000,-49593833,7907488,4217432,4598336,1309219⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA32x2x60⟩
  norm_num[Line53.total,Line53.offset] at p2


  have c1:=prices ⟨313513874,156757107,-245700146,61425261,61425411,-48528507,-11275821,0,35991297,50,0,20000000500,-58545712,17275831,3839066,0,2879300⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA32_1_63⟩
  norm_num[Line53.total,Line53.offset] at c1
  have A32rangePrice:=prices ⟨35266273,2633261,-30632811,8111044,7205962,-5494010,-1763919,0,4133687,50,0,5000000000,-6874871,1984166,478639,0,330691⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planA32rangex66⟩
  norm_num[Line53.total,Line53.offset] at A32rangePrice
  simp only[Fee53] at fee
  have A32variationi0b068:=prices ⟨275626986,87813618,-134840195,33710274,33710424,-67420097,-5769009,0,19752046,23182935,0,5000000000,-32129864,9480978,2106880,0,1580160⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceA32variationi0b0x68⟩
  norm_num[Line53.total,Line53.offset] at A32variationi0b068
  constructor
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,gate.short41b,gate.cross13,fee,mn,coin178,coin231,p2]
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,gate.short63,gate.cross15,fee,mn,coin217,c1,coin231]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,gate.cross3,fee,mn,coin178,p1,p2]
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,gate.short63,gate.cross15,fee,mn,A32rangePrice,coin231,p2]
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p1,c1,A32rangePrice,A32variationi0b068]
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p1,c1,A32rangePrice,A32variationi0b068]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,gate.cross3,fee,mn,coin178,p1,p2]
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,gate.short41b,gate.cross13,fee,mn,A32rangePrice,coin231,p2]
  · linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,A32rangePrice,A32variationi0b068]
  · linarith only[b.hz,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r1,b.r2,band.cap,band.cc,band.xx,gate.short41b,gate.cross15,fee,mn,coin178,p2]
  · linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.short63,p2,c1,A32variationi0b068]
  · left
    linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,A32rangePrice,A32variationi0b068]

end
section
theorem caseE32x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have coin171:=prices ⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE32den1x66⟩⟩
  have coin185:=prices ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE32spread2x66⟩⟩
  have coin238:=prices ⟨28788011155,18930558093,-31951037070,10621744958,8308796775,-7895739655,-10827504612,1268911596,2724471732,3897898953,0,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p2⟩⟩
  have coin327:=prices ⟨157439337,28708200,-185136344,60427665,39249377,-99676442,-56097491,9602809,12518540,87817156,0,150000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE32_0_63⟩⟩
  norm_num[Line53.total,Line53.offset] at coin171 coin185 coin238 coin327


  have mn:=band.mn
  norm_num at mn






  have c0:=prices ⟨157439337,28708200,-185136344,60427665,39249377,-99676442,-56097491,9602809,12518540,87817156,0,150000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE32_0_63⟩⟩
  norm_num[Line53.total,Line53.offset] at c0
  have c1:=prices ⟨319817940,159896971,-247709093,65171688,58683459,-20439507,-70872284,10614011,17503286,50,0,150000500,257874,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE32_1_63⟩⟩
  norm_num[Line53.total,Line53.offset] at c1






  have E32den1Price:=prices ⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE32den1x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32den1Price










  have E32spread2Price:=prices ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE32spread2x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32spread2Price




  have E32rangei0b068:=prices ⟨34845242,2420213,-30452804,9584708,5642294,-15226402,-8904755,2052879,2583109,30452954,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE32rangei0b0x68⟩⟩
  norm_num[Line53.total,Line53.offset] at E32rangei0b068
  constructor
  · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,gate.cross15,gate.crossFour68,mn,coin238,c0,coin171]
  · linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,gate.short63,gate.cross15,gate.cross18,mn,c1,coin185]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,gate.cross3,mn,sm,E32den1Price]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cc,gate.cross3,mn,above,step,E32den1Price]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cc,gate.cross3,mn,mh,md,E32den1Price]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · linarith only[b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32den1Price,E32rangei0b068,sm]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,gate.short41b,gate.cross15,mn,step,E32rangei0b068,coin327,E32den1Price]
    · linarith only[b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,gate.cross15,mn,mh,md,E32rangei0b068,coin238,E32den1Price]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.cross3,E32den1Price,E32rangei0b068,sm]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.cross15,E32den1Price,E32rangei0b068,step,above]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.cross15,E32den1Price,E32rangei0b068,mh,md]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · rcases gate.crossCubic with cubicRoom|cubicPaid
      · linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.cross3,E32den1Price,E32rangei0b068,sm,cubicRoom]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,mn,sm,cubicPaid,E32den1Price]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,gate.cross3,mn,above,step,coin171]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,gate.cross3,mn,mh,md,coin171]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.cross3,E32den1Price,E32rangei0b068,sm]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.cross3,E32den1Price,E32rangei0b068,step,above]
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.cross3,E32den1Price,E32rangei0b068,mh,md]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32rangei0b068,sm]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,gate.short41b,gate.cross15,mn,step,E32rangei0b068,c0]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.short41b,gate.cross15,E32rangei0b068,mh,md]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cap,band.cc,gate.short41b,gate.cross15,sm,coin171]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.short41b,gate.cross15,step,coin171,coin185]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.short41b,gate.cross15,mh,md,coin171]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · linarith only[b.hz,b.n0,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,band.cap,band.cc,gate.short41b,gate.cross15,sm,E32rangei0b068,E32den1Price]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.hz,b.n0,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.short41b,gate.cross15,step,coin327,coin171,coin185]
    · linarith only[b.hz,b.n0,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.short41b,gate.cross15,mh,md,E32rangei0b068,coin171]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32rangei0b068,sm]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p16,b.p17,b.r0,band.cc,gate.short41b,gate.cross15,mn,step,E32rangei0b068,coin327]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cc,gate.short41b,gate.cross15,E32rangei0b068,mh,md]
  · left
    rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cap,band.cc,gate.short41b,gate.cross15,sm,coin171]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.short41b,gate.cross15,step,coin171,coin185]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.short41b,gate.cross15,mh,md,coin171]

end
section
theorem caseE128x60 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x0x60 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x1x60 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have ranges:P=128 ∨ 256≤P:=by unfold Levels53 at level;omega
  rcases ranges with rfl|h256
  · norm_num at p0 p1
    have coin219:=prices ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE128denx67⟩⟩
    have coin220:=prices ⟨430872275,443132935,-499999900,215316931,160710009,-277103578,-215555093,2692026,55083846,340104832,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE128spreadx67⟩⟩
    have coin272:=prices ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x0x60 (by omega)⟩⟩
    have coin273:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x1x60 (by omega)⟩⟩
    have coin326:=prices ⟨2278871317,1039323764,-1175189937,543944485,415837544,-959781429,-547214650,92465117,134647870,515896669,0,20000000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE128_2_63⟩⟩
    norm_num[Line53.total,Line53.offset] at coin219 coin220 coin272 coin273 coin326




    have c2:=prices ⟨2278871317,1039323764,-1175189937,543944485,415837544,-959781429,-547214650,92465117,134647870,515896669,0,20000000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE128_2_63⟩⟩
    norm_num[Line53.total,Line53.offset] at c2


    have fine64:=band.fine (by decide)
    have E128rangePrice:=prices ⟨17638632,2515766,-30528739,8939157,6325813,-2047446,-8699225,1186881,2111747,50,0,5000000000,14939,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE128rangex66⟩⟩
    norm_num[Line53.total,Line53.offset] at E128rangePrice




    have E128den67:=prices ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE128denx67⟩⟩
    norm_num[Line53.total,Line53.offset] at E128den67
    have E128spread67:=prices ⟨430872275,443132935,-499999900,215316931,160710009,-277103578,-215555093,2692026,55083846,340104832,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE128spreadx67⟩⟩
    norm_num[Line53.total,Line53.offset] at E128spread67
    constructor
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,gate.short41b,gate.cross15,mn,fine64,p0,E128rangePrice]
    · linarith only[b.hz,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,gate.short63,mn,fine64,coin272,E128den67]
    · linarith only[b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,band.cc,gate.cross3,mn,fine64,coin220,p1,E128den67]
    · linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,gate.short63,gate.cross15,mn,fine64,coin272,coin219,E128rangePrice]
    · linarith only[b.n0,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,mn,band.cc,gate.cross3,gate.cross15,fine64,p0,E128rangePrice,E128den67]
    · rcases gate.crossCubic with cubicRoom|cubicPaid
      · linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.cross3,fine64,p0,E128rangePrice,E128den67,cubicRoom]
      · linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,band.cc,mn,fine64,cubicPaid,coin273,E128den67]
    · linarith only[b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,mn,band.cc,gate.cross3,fine64,p0,E128rangePrice,E128den67]
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,gate.short41b,gate.cross15,mn,fine64,p0,E128rangePrice]
    · rcases band.over128 level (by decide) with step|tall
      · linarith only[b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.short41b,gate.cross15,step,c2,E128spread67,coin219]
      · linarith only[b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.crossFour68,fine64,tall,coin326,coin220,E128den67]
    · rcases band.over128 level (by decide) with step|tall
      · linarith only[b.hz,b.n0,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.short41b,gate.cross15,c2,E128rangePrice,E128spread67,step]
      · linarith only[b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.cross15,gate.crossFour68,fine64,tall,c2,coin220,E128rangePrice]
    · linarith only[b.hz,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,gate.short63,mn,fine64,coin272,coin219]
    · right
      linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r2,b.r3,band.cc,gate.cross3,fine64,coin220,p1,E128den67]
  · have pp:256≤(P:ℚ):=by exact_mod_cast h256
    have coin304:=prices ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stE256range0x64 (by omega)⟩⟩
    norm_num[Line53.total,Line53.offset] at coin304
    have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
    have fine64:=band.fine hp
    have mark0:=prices ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stE256range0x64 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at mark0






    have E256spread0Price:=prices ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE256spread0x66 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at E256spread0Price
    have E256spread1Price:=prices ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE256spread1x66 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at E256spread1Price
    have E256gap67:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE256gapx67 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at E256gap67
    constructor
    · linarith only[b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross13,mark0,E256spread0Price]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,gate.short63,gate.cross15,band.mn,pp,fine64,p0,coin304]
    · linarith only[b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r1,b.r2,mn,band.cap,band.cc,gate.cross3,p1,mark0,E256gap67]
    · linarith only[b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross18,mark0,E256spread0Price]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r2,band.cap,band.cc,gate.cross15,band.mn,pp,E256gap67,mark0]
    · linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r1,b.r2,mn,band.cap,band.cc,gate.cross3,E256gap67]
    · linarith only[b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.cross3,p1,mark0,E256gap67]
    · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cc,gate.short41b,gate.cross15,fine64,p0,mark0]
    · rcases band.over256 level h256 with step|tall
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,ri,band.cc,gate.cross15,E256spread0Price,E256gap67,step]
      · linarith only[b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.short41b,gate.cross15,fine64,tall,E256gap67,E256spread1Price]
    · rcases band.over256 level h256 with step|tall
      · linarith only[b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,mn,band.cc,gate.short41b,gate.cross15,E256spread0Price,step]
      · linarith only[b.hz,b.n0,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.short41b,gate.cross15,fine64,mark0,E256spread1Price,tall]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p16,b.p17,b.r0,band.cc,gate.short63,gate.cross15,band.mn,pp,fine64,p0,coin304]
    · right
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cc,gate.cross3,fine64,E256spread1Price,E256gap67]

end
section
theorem caseA64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have coin75:=prices ⟨35266273,2633261,-30632811,7871164,7445842,-6243104,-1569501,0,4774206,50,0,5000000000,-7063509,2291615,333643,0,381933⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capA64rangex65⟩
  have coin233:=prices ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p1 (by omega)⟩
  norm_num[Line53.total,Line53.offset] at coin75 coin233
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨206833299,109817879,-415363707,98924652,108757251,-163301451,-23695308,0,60918365,0,0,5000000000,-93111690,29205283,5060949,0,4867544⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA64x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0


  have c0:=prices ⟨775119238,287542544,-459250669,218250967,159723995,-377974362,-69291427,14229108,36960874,50,0,150000500,-141549677,21716055,11130582,14631780,3542137⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA64_0_63⟩
  norm_num[Line53.total,Line53.offset] at c0


  have c2:=prices ⟨313513874,156757107,-245700146,61425261,61425411,-49899751,-11504097,0,37419610,50,0,20000000500,-58431447,17961421,3382006,0,2993565⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA64_2_63⟩
  norm_num[Line53.total,Line53.offset] at c2
  simp only[Fee53] at fee
  have caprange:=prices ⟨35266273,2633261,-30632811,7871164,7445842,-6243104,-1569501,0,4774206,50,0,5000000000,-7063509,2291615,333643,0,381933⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capA64rangex65⟩
  norm_num[Line53.total,Line53.offset] at caprange
  have A64gapi0b068:=prices ⟨69400428,29696908,-38972872,7330552,24161883,-11020369,-10233386,-6120820,3328937,50,0,5000000000,-7057190,1597886,765644,0,266311⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceA64gapi0b0x68⟩
  norm_num[Line53.total,Line53.offset] at A64gapi0b068
  constructor
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,band.cap,band.cc,gate.short41b,fee,mn,p0,coin75]
  · linarith only[b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,mn,band.cap,band.cc,fee,gate.short63,p0,c2,caprange]
  · linarith only[b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,gate.crossFour68,fee,mn,coin233,p0,A64gapi0b068]
  · linarith only[b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,mn,band.cap,band.cc,fee,gate.short63,p0,c2,caprange]
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,fee,gate.cross3,p0,c2,caprange,A64gapi0b068]
  · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p0,c2,A64gapi0b068]
  · linarith only[b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,gate.crossFour68,fee,mn,p0,coin75,A64gapi0b068]
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,band.cap,band.cc,gate.short41b,fee,mn,p0,caprange]
  · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,c0,A64gapi0b068]
  · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cap,band.cc,band.xx,gate.short41b,gate.cross15,fee,mn,c0,p0,coin75]
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,fee,gate.short63,p0,c2]
  · left
    linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,c0,A64gapi0b068]

end
section
theorem caseE64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have coin81:=prices ⟨500000450,425886913,-499999900,209661696,157816877,-115074121,-210776955,7301185,54075937,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE64spreadx65⟩⟩
  norm_num[Line53.total,Line53.offset] at coin81
  have mark0:=prices ⟨32402856,16200099,-25212982,7176745,5430346,-1874773,-7284340,1178919,1961709,50,0,5000000000,370,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stE64high0x64⟩⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨483223508,166051726,-462289094,139969942,103175996,-108719589,-138795598,19867225,33361410,0,0,5000000000,767165,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE64x0x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p0


  have c0:=prices ⟨113790800,6885905,-101354266,47186337,35590650,-82776387,-47007739,7974662,10863401,71238824,0,150000500,251137,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE64_0_63⟩⟩
  norm_num[Line53.total,Line53.offset] at c0
  have c1:=prices ⟨2353081449,1076425475,-1210371682,564016062,424499012,-988514474,-567149259,95233252,145784044,540642560,0,150000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE64_1_63⟩⟩
  norm_num[Line53.total,Line53.offset] at c1


  have capspread:=prices ⟨500000450,425886913,-499999900,209661696,157816877,-115074121,-210776955,7301185,54075937,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE64spreadx65⟩⟩
  norm_num[Line53.total,Line53.offset] at capspread
  have E64denPrice:=prices ⟨167421866,83703824,-82177633,44207726,32196067,-10743134,-43795930,-1820428,11188665,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE64denx66⟩⟩
  norm_num[Line53.total,Line53.offset] at E64denPrice
  have E64gapPrice:=prices ⟨162612507,76298920,-84725426,39501868,28960655,-9697482,-39264488,-1566833,10067052,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE64gapx66⟩⟩
  norm_num[Line53.total,Line53.offset] at E64gapPrice
  have E64rangePrice:=prices ⟨35060363,2529007,-30540468,8704920,6565914,-15270234,-8671810,1053123,2033175,13132240,0,5000000000,26858,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE64rangex66⟩⟩
  norm_num[Line53.total,Line53.offset] at E64rangePrice
  have E64areai0b068:=prices ⟨1008817,350,-1793259,484840,412390,3466807,-523727,370137,150826,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE64areai0b0x68⟩⟩
  norm_num[Line53.total,Line53.offset] at E64areai0b068
  constructor
  · linarith only[b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.cross3,gate.cross15,c0,capspread]
  · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,mark0,p0]
  · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.cross3,capspread,E64denPrice,E64gapPrice]
  · linarith only[b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.cross15,mark0,p0,capspread,E64rangePrice,E64areai0b068]
  · linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.cross3,mark0,p0,E64gapPrice,E64rangePrice]
  · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.cross3,mark0,capspread,E64gapPrice]
  · linarith only[b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cap,band.cc,gate.cross3,gate.crossFour68,mn,E64denPrice,E64gapPrice,E64rangePrice,coin81]
  · linarith only[b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,p0,c0,E64rangePrice]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cap,band.cc,gate.cross15,mark0,capspread,E64gapPrice]
  · linarith only[b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,gate.cross3,gate.cross15,p0,c1,capspread]
  · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,gate.short41b,gate.cross15,mark0,p0]
  · right
    linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.cross3,capspread,E64gapPrice]

end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 1950000
set_option maxRecDepth 6400
private theorem levels60 {P:ℤ} (lp:Levels53 P):P=32∨P=64∨128≤P:=by
 unfold Levels53 at lp
 omega
theorem stationaryCases60 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (gate:StableGuard63 x z)
 (pr:Strong53 x z 0 0 back 0):Fits60 x z:=by
 have b:=base.plain53
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  by_cases hy:31000≤x 15-2*x 19
  ·exact passF267 gate b ri le band fee prices hy band.cap
  have cap:320*joint≤2097152+133*(x 15-2*x 19):=((band.joint16 rfl).resolve_left hy).1
  rcases le_total (x 15-2*x 19) 11200 with h|h
  ·exact passF067 gate b ri le band fee prices h band.cap
  exact passF167 gate b ri le band fee prices h (le_of_not_ge hy) cap
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  by_cases hy:31000≤x 15-2*x 19
  ·exact passP267 gate b ri le band fee prices hy band.cap
  have cap:320*joint≤2097152+133*(x 15-2*x 19):=((band.joint16 rfl).resolve_left hy).1
  rcases le_total (x 15-2*x 19) 11200 with h|h
  ·exact passP067 gate b ri le band fee prices h band.cap
  exact passP167 gate b ri le band fee prices h (le_of_not_ge hy) cap
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,pair65,w⟩⟩|⟨ri,le,P,lev,_,w⟩
 ·exact early60 gate b ri le early
 ·cases m with
  | g =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseG32x60 gate b ri le w
   ·exact caseG64x60 gate b ri le w
   exact caseG128x60 hp lev gate b ri le (pair65 rfl).2
  | f =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseF32x60 gate b ri le w
   ·exact caseF64x60 gate b ri le w
   exact caseF128x60 hp lev gate b ri le w
  | p =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseP32x60 gate b ri le w
   ·exact caseP64x60 gate b ri le w
   exact caseP128x60 hp lev gate b ri le w
  | a =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseA32x60 gate b ri le w
   ·exact caseA64x60 gate b ri le w
   exact caseA128x60 hp lev gate b ri le w
  | even => exact (ne rfl).elim
 rcases levels60 lev with rfl|rfl|hp
 ·exact caseE32x60 gate b ri le w
 ·exact caseE64x60 gate b ri le w
 exact caseE128x60 hp lev gate b ri le w
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68ScoreJoin60
