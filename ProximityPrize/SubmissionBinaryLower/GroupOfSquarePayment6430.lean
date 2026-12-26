import ProximityPrize.SubmissionBinaryLower.CrossPlan431
import ProximityPrize.SubmissionBinaryLower.CrossPlan432
import ProximityPrize.SubmissionBinaryLower.CrossPlan433
import ProximityPrize.SubmissionBinaryLower.CrossPlan434
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
import ProximityPrize.SubmissionBinaryLower.SquareLarge67
import ProximityPrize.SubmissionBinaryLower.PureBudget65
import ProximityPrize.SubmissionBinaryLower.CrossExtra65
import ProximityPrize.SubmissionBinaryLower.CrossEighth64
import ProximityPrize.SubmissionBinaryLower.CrossResidue64
import ProximityPrize.SubmissionBinaryLower.CrossLo63
import ProximityPrize.SubmissionBinaryLower.CrossMu63
import ProximityPrize.SubmissionBinaryLower.CrossPb63
import ProximityPrize.SubmissionBinaryLower.CrossNq63
import ProximityPrize.SubmissionBinaryLower.CrossNr63
import ProximityPrize.SubmissionBinaryLower.SquarePure64
import ProximityPrize.SubmissionBinaryLower.SquarePlaces6430
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
import ProximityPrize.SubmissionBinaryLower.PlainPayer49
import ProximityPrize.SubmissionBinaryLower.EvenPayer61

section Batch68FirstPlan60
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.FirstPlan60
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem sourcePrefix2577:affineMoments 1048575 2576 16697 2577 = ![3321753,5704557152,0,5981653163379824,11558049324940664924,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix16399:affineMoments 1048575 2576 16697 16697 = ![39701933,356282165252,0,373588521728258764,4187802043096027319204,0,0,0]:=by
 apply extendPairReceipt 1048575 2576 16697 2577 7060 0 2576 0 2577 0 0 (by decide) _ _ sourcePrefix2577
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix16400:affineMoments 1048575 2576 16697 16698 = ![39704509,356325176724,0,373633622479194564,4188555090334402371804,0,0,0]:=by
 rw[show (16698:ℕ)=16697+1 by decide,momentsNext,sourcePrefix16399]
 decide +kernel
theorem source_moments:affineMoments 1048575 2576 16697 19274 = ![43022397,414574571004,2850618344,434712475388425476,5262148170723480964224,53759473363650054756,51269083156368,3672308666600]:=by
 apply extendPairReceipt 1048575 2576 16697 16698 1288 1 2576 2 2574 2 (-2) (by decide) _ _ sourcePrefix16400
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2576:affineMoments 1048575 2575 16693 2576 = ![3319176,5697918800,0,5974692356750600,11540118287063783900,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix16396:affineMoments 1048575 2575 16693 16694 = ![39680085,356017100090,0,373310581072330475,4183922972570711371250,0,0,0]:=by
 apply extendPairReceipt 1048575 2575 16693 2576 7059 0 2575 0 2576 0 0 (by decide) _ _ cofactorPrefix2576
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix18922:affineMoments 1048575 2575 16693 19268 = ![42995397,414206903762,2847300456,434326948766412275,5256152664961228731950,53683466473209873300,51196597259808,3666610747800]:=by
 apply extendPairReceipt 1048575 2575 16693 16694 1287 1 2574 2 2574 2 (-2) (by decide) _ _ cofactorPrefix16396
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2575 16693 19269 = ![42995397,414206903762,2847300456,434326948766412275,5256152664961228731950,53683466473209873300,51196597259808,3666610747800]:=by
 rw[show (19269:ℕ)=19268+1 by decide,momentsNext,cofactorPrefix18922]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,746,12231708946,150,166,428719,7649964510,(if q=1 then 19879576304 else 35935273609),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 5605 27001 28668248659 194999198 q (775866458*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_5605_2576:rankKerD 5605 2576=65202807615∧localMoment 5605 2576=304310361095900:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5605_2575:rankKerD 5605 2575=65182507865∧localMoment 5605 2575=304190109804940:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5604_2575:rankKerD 5604 2575=65156953110∧localMoment 5604 2575=304028311414920:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5606_2576:rankKerD 5606 2576=65228376157∧localMoment 5606 2576=304472280074466:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6817_2576:rankKerD 6817 2576=99973492017∧localMoment 6817 2576=546006091175188:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6815_2575:rankKerD 6815 2575=99877667320∧localMoment 6815 2575=545313415083620:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7065_2576:rankKerD 7065 2576=108021184645∧localMoment 7065 2576=607581586572900:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7062_2575:rankKerD 7062 2575=107886936003∧localMoment 7062 2575=606572619752022:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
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
private theorem tail_col_sum:(∑ i∈Finset.range 1,((2576:ℤ)+3*i+1))=2577:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 1,((2576:ℤ)+3*i+1)*(2*(i:ℤ)+19273+5*i+1))=49669098:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows (Fin n) 2576 19273 T H (fun _=> 1)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 2576 19273 T H (fun _=> 1) (fun _=> 2)) ≤
   n*(5154*((T:ℤ)+1)+49669098*H):=by
 have single:
   (∑ i:Fin 1,(((testBox 2576 19273 T H i.val).card:ℤ)-(auxBox 2576 19273 T H 2 i.val).card)) ≤
    5154*((T:ℤ)+1)+49669098*H:=by
  have hsum:(∑ i∈Finset.range 1,((2576:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(19273+5*(i:ℤ)+1)*H)) =
    5154*((T:ℤ)+1)+49669098*H:=by
   have hsplit:(∑ i∈Finset.range 1,((2576:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(19273+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((2576:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((2576:ℤ)+3*i+1)*(2*(i:ℤ)+19273+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤19273+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2576:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 2576 19273 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((testBox 2576 19273 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 2576 19273 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((auxBox 2576 19273 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(5605*A+1212*(regular f).card+1460*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 5605+(if i∈regular f then 1212 else 0)+(if i∈three f then 1460 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1212 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (21645823047:ℤ)-2424*(n₀+n₁)+496*n₃-2422*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2576:ℤ)*(T+1)-q*(localMoment m 2576) -
  ((rankKerD (m-k) 2575:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2575))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=775758266*q
 (W+1)*((T+1)*43022397-q*414574571004-h*2850618344) -
  (T+1)*434712475388425476+q*5262148170723480964224+h*53759473363650054756 -
  tau*((T+1)*2850618344-q*51269083156368-h*3672308666600)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=775758266*q
 (W-WF+2)*((T-H+1)*42995397-q*414206903762-h*2847300456) -
  (T-H+1)*434326948766412275+q*5256152664961228731950+h*53683466473209873300 -
  tau*((T-H+1)*2847300456-q*51196597259808-h*3666610747800)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=775758266*q
 n₀*localCost q T H 5605 0 +
 n₁*localCost q T H 5605 1 +
 nₑ*localCost q T H 5606 2 +
 nᵣ*localCost q T H 6817 2 +
 n₃*localCost q T H 7065 3 +
 nᵣ*(feeRows 6817 2576 1212 16697)*((T:ℤ)+2576*H+1) +
 nₑ*(5154*((T:ℤ)+1)+49669098*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(16697+2576)+2576*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(16697+2576-5)+2575*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤510260) (ec:E+3*n₃≤255599)
  (tight42:1000*t+1317*(n₀+n₁)≤315700000+1145*n₃) (upper:t≤408626) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<289951*1000000)
  (row:288822*1000000≤1000000*t+2377302*n₀+1188543*n₁-1089606*n₃-77161*tau):
  AffinePassH41 q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,B6402InterpolationPrice.regularCost,
    local_5605_2576.1,local_5605_2576.2,
    local_5605_2575.1,local_5605_2575.2,
    local_5604_2575.1,local_5604_2575.2,
    local_5606_2576.1,local_5606_2576.2,
    local_6817_2576.1,local_6817_2576.2,
    local_6815_2575.1,local_6815_2575.2,
    local_7065_2576.1,local_7065_2576.2,
    local_7062_2575.1,local_7062_2575.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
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
  ((2*(5605*1477460+1212*nr+1460*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(5605*1477460+1212*nr+1460*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*5605 else 0) +
    (if i∈regular f then 2*1212 else 0) +
    (if i∈three f then 2*1460 else 0) +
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
  (by omega:2*(5605*1477460+1212*r+1460*t+1*e)-1 <
   a*(2*5605)+r*(2*1212)+t*(2*1460)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (5605+r+t+e) k 2576≤l+2*r):
  (2*5605:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2576*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem cleaned_weight_numeric (w wf nr nt ne:ℕ) (h1:wf≤5651500) (h2:ne+3*nt≤255599)
  (h3:w+2*1212*nr≤2*(5605*1477460+1212*nr+1460*nt+1*ne)-1+2576*(wf-1048574)):
  w≤28668248659:=by
 omega
private theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5651500) (charge:(excTwo f).card+3*(three f).card≤255599)
  (wt:weightedSupportDegree Q wY+2*1212*(regular f).card≤weight f+2576*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤28668248659:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477460:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ hi charge wt
private theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤255599)
  (wt:weightedSupportDegree Q wY+2*1212*(regular f).card≤weight f+2576*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2576≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2424 else 0))
  (gapHi:G_val f.WF f.k Az<75501):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(5605:ℤ)*((Az.card:ℤ)-(A:ℤ))≤194999198:=by
 classical
 have site (i:I):
   (11210:ℤ)+(if i∈three f then (2920:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+2576*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1212 else 0) (if i∈three f then 1460 else 0)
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
 have wI:(weightedSupportDegree Q wY:ℤ)+2424*((regular f).card:ℤ) ≤
   2*(5605*1477460+1212*((regular f).card:ℤ)+1460*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+2576*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(5605*1477460+1212*(regular f).card+1460*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(5605*1477460+1212*r+1460*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(5605*1477460+1212*((regular f).card:ℤ)+1460*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477460:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤75500:=by omega
 have hEC:((excTwo f).card:ℤ)≤255599:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(5605:ℤ)*((Az.card:ℤ)-(1477460:ℕ))≤(194999198:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 5605 0 +
   (count f.k 1:ℤ)*localCost q T H 5605 1 +
   (exceptionalCount f:ℤ)*localCost q T H 5606 2 +
   ((regular f).card:ℤ)*localCost q T H 6817 2 +
   (count f.k 3:ℤ)*localCost q T H 7065 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 5605 0 else 0) +
   (if i∈s1 then localCost q T H 5605 1 else 0) +
   (if i∈s2e then localCost q T H 5606 2 else 0) +
   (if i∈s2r then localCost q T H 6817 2 else 0) +
   (if i∈s3 then localCost q T H 7065 3 else 0):=by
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=6817∧missDepth f i=1212:=by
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
  primaryDepth f i≤8278:=by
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
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤775758266*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5651500):
  wf≤2*(5605*1477460+1212*r+1460*t+1*e)-1:=by omega
private theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(16697+2576)+h*2576≤775758266*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(16697+2576-5)+h*2575≤775758266*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤8278):
  q*(2576+2*pd)≤775758266*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤8278):
  q*(2575+2*(pd-k))≤775758266*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤775758266*q+2576*H):d≤775866458*q:=by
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
 let T:=775758266*q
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
 have roomS:1048575*(16697+2576)+2576*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477460:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(16697+2576-5)+2575*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(16697+2576)+h*2576≤T+1:=sr_bound_aux hq height hseed
 have cr:q*(16697+2576-5)+h*2575≤T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2576 q T 16697 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 2576 q T 16697 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 2576 q T 16697 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2575 q (T-H) 16693 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 2575 q (T-H) 16693 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 2575 q (T-H) 16693 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2576 q T 16697 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2575 q (T-H) 16693 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2576 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2575 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2576+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(2575+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 2576 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 2575 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2575 q (T-H) 16693 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 6817 2576 1212 16697)*((T:ℤ)+2576*H+1) +
    (exceptionalCount f:ℤ)*(5154*((T:ℤ)+1)+49669098*H)) <
   rectangleDimension 1048575 (weight f) 2576 q T 16697 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.Tests 6817 2576 1212 16697 (T+2576*H)):ℤ) =
   (feeRows 6817 2576 1212 16697:ℤ)*((T:ℤ)+2576*H+1):=by
  rw[B6402RegularSystem.card_tests 6817 2576 1212 16697 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[excTwo_card_eq])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2576 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 6817 2576 1212 16697 (T+2576*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2576 19273 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2575 q (T-H) 16693 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2576 q T 16697 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2575 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2576 19273 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 obtain ⟨e,emem,eonto⟩:=enum_finset (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2576 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2576 1212 16697 (T+2576*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2576 19273 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2575 q (T-mixed q f.F) 16693 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2576 q T 16697 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2575 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2576 19273 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2576 1212 16697 (T+2576*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 6817 2576 1212 16697 (T+2576*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2575 q (T-mixed q f.F) 16693 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2575 q (T-H) 16693 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1212:ℕ)=1212:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1212=missDepth f i)∨(∃ j,e j=i∧1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_cleared
  (J:=16697) (JB:=19273) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1212 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1212) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤775866458*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤255599:=by
  rw[excTwo_eq_exceptions,h3]
  have he:count f.k 3=(B6407LabelAlphabet.forced f).card:=by unfold count B6407LabelAlphabet.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold B6407LabelAlphabet.charge at ch
  omega
 have qw:weightedSupportDegree Q wY≤28668248659:=cleaned_weight hi hcharge wt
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
    2*(5605:ℤ)*((Az z).card-(A:ℤ))≤194999198:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 5605 27001 (775866458*q) 28668248659 194999198
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end ProximityPrize.SubmissionBinaryLower.FirstPlan60
end Batch68FirstPlan60

section Batch68GroupOfSquarePayment6430
set_option linter.all false

section
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407Table4NonK B6407NativePlace
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors
set_option maxHeartbeats 1950000
set_option maxRecDepth 6400
local notation "Fld" => BinaryIRSProfile.Field
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X
private theorem poly_nonzero (p:Fld[X]) (h:p≠0):planeMap p≠0:=
 fun e=> h ((IsFractionRing.injective Fld[X] E) (by simpa using e))
private theorem locator_nonzero:Ndom≠0:=fun z=> by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega
noncomputable def kval (p q r:Fld[X]):E:=
 ((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2
noncomputable def polarValue {D:KerD45Data} (R:E) (scale:Fld):E:=
 planeMap (C scale)*(planeMap (D.gj 2))^2*R^4
theorem nonzero_k {D:KerD45Data} (S:KerD45Syzygy D) (p q r:Fld[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):kval p q r≠0:=by
 have Mn:=poly_nonzero _ locator_nonzero
 have sat:(planeMap Ndom)^2*kval p q r=(planeMap p)^2+planeMap q*planeMap r:=by
  unfold kval
  field_simp
 have vol:=mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r)
  (planeMap Ndom) (kval p q r)
  (by rw[← map_pow,p2]) (by rw[← map_pow,q2]) (by rw[← map_pow,r2]) sat
 have pn:=poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.hp)
 have qn:=poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.Q2_ne_zero)
 intro e
 exact (mul_ne_zero (pow_ne_zero 2 pn) qn) (by simpa [e] using vol.symm)
theorem determinant_degree {D:KerD45Data} (S:KerD45Syzygy D) (p q r:Fld[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  (S.Q2.natDegree:ℤ)=spatialDegree (kval p q r)+4194304-2*S.p.natDegree:=by
 have mn:=poly_nonzero _ locator_nonzero
 have dn:=poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.hp)
 have qn:=poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.Q2_ne_zero)
 have kn:=nonzero_k S p q r p2 q2 r2
 have sat:(planeMap Ndom)^2*kval p q r=(planeMap p)^2+planeMap q*planeMap r:=by
  unfold kval
  field_simp
 have h:=mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r)
  (planeMap Ndom) (kval p q r)
  (by rw[← map_pow,p2]) (by rw[← map_pow,q2]) (by rw[← map_pow,r2]) sat
 have degrees:=congrArg spatialDegree h
 rw[spatialDegree_mul (pow_ne_zero 4 mn) (pow_ne_zero 2 kn),
  spatialDegree_mul (pow_ne_zero 2 dn) qn,spatialDegree_pow mn,spatialDegree_pow kn,
  spatialDegree_pow dn,spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  natDegree_comp_X_sq S.p,natDegree_comp_X_sq S.Q2,locator_degree] at degrees
 push_cast at degrees
 omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407Table4NonK B6407NativePlace
open B6407ExteriorNative B6407TerminalResultant
set_option maxHeartbeats 1950000
set_option maxRecDepth 8500
local notation "Fld" => BinaryIRSProfile.Field
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X
structure Geometry {D:KerD45Data} (S:KerD45Syzygy D) where
 p:Fld[X]
 q:Fld[X]
 r:Fld[X]
 R:E
 scale:Fld
 pSquare:p^2=(D.gj 2*D.gj 0).derivative
 qSquare:q^2=(D.gj 2*D.gj 1).derivative
 rSquare:r^2=(D.gj 1*D.gj 0).derivative
 qNonzero:q≠0
 RNonzero:R≠0
 scaleNonzero:scale≠0
 fourth:(planeMap q*planeValue S+planeMap p)^2 =
  (planeMap Ndom)^2*polarValue (D:=D) R scale
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 7300
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private noncomputable def polarSupport41 (u:FractionRing L[X]):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem polarSupport41_sum (u:FractionRing L[X]) (A:Finset L) (h:polarSupport41 u⊆A):
  (∑ x∈A,ord x u)=spatialDegree u:=
 sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)
private theorem nz (a:K[X]) (an:a≠0):planeMap a≠0:=
 fun z=> an ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem mn₀:Ndom≠0:=fun z=> by
 have d:=locator_degree
 rw[z,natDegree_zero] at d
 omega
private theorem mn:planeMap Ndom≠0:=nz _ mn₀
private theorem pure_polar_arithmetic (t l a φ ρ k v:ℤ)
  (strict:1000*t+1360*l<325960001+1053*v) (v0:0≤ v) (l0:0≤ l) (aCap:a≤ t)
  (φMin:v-l≤φ) (kMin:4*v-2*l≤ k)
  (mass:4*v≤k+2*(a+2*ρ)+4*l) (res:a+4*ρ+4*k+2097152≤9*t-24)
  (degree:1048576+2*φ+2*ρ≤ k∨1048576+2*φ+2*ρ≤2*a+4*ρ):False:=by
 rcases degree with h|h<;>linarith
theorem native_odd_degree_lower41 {D:KerD45Data}
  (bn:D.gj 1≠0) (cap: ∀ i,D.k i≤3) (O₀:rationalOdd (nativeBetaCoefficient D)≠0):
  (D.n3:ℤ)-((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree (rationalOdd (nativeBetaCoefficient D)):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let M:=ext (planeMap Ndom)
 let f:=ext (nativeBetaCoefficient D)
 let O:=ext (rationalOdd (nativeBetaCoefficient D))
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
 have bn':b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have Mn':M≠0:=(_root_.map_ne_zero ext).mpr mn
 have On:O≠0:=(_root_.map_ne_zero ext).mpr O₀
 have fEq:f=a*b/M:=by
  dsimp only[f,a,b,M,nativeBetaCoefficient]
  rw[map_div₀,map_mul,map_mul]
 have fd:rationalDerivative f=O^2:=by
  dsimp only[f,O]
  rw[rationalDerivative_extend]
  exact map_pow ext _ _
 have fn:f≠0:=fEq.symm ▸ div_ne_zero (mul_ne_zero an bn') Mn'
 have fdn:rationalDerivative f≠0:=fd.symm ▸ pow_ne_zero _ On
 let A:=polarSupport41 O ∪ threePolarNodes D
 have row (x:L) (_:x∈A):
   threeSiteIndicator D x≤ord x O+squarePolarAllowance D x:=by
  have a0:0≤ ord x a:=by dsimp only[a];rw[extended_polynomial_order];positivity
  have b0:0≤ ord x b:=by dsimp only[b];rw[extended_polynomial_order];positivity
  have fdeg:ord x f=ord x a+ord x b-ord x M:=by
   rw[fEq,ord_div x (mul_ne_zero an bn') Mn',ord_mul x an bn']
  have contact (i:I) (ix:x=jK (BinaryIRSProfile.domain i)):
    ((2*D.k i-3:ℕ):ℤ)≤ ord x b:=by
   dsimp only[b]
   rw[ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
   have h:=(le_rootMultiplicity_iff bn).mpr (B6407HighThreeProfile.native_middle_contact i)
   change 2*D.k i-3≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) at h
   omega
  have nn:0≤ squarePolarAllowance D x:=by
   unfold squarePolarAllowance
   split<;>omega
  let m:=2*(threeSiteIndicator D x-squarePolarAllowance D x)
  have h:m≤ord x f:=by
   unfold m threeSiteIndicator
   by_cases hx:x∈threePolarNodes D
   ·rw[if_pos hx]
    obtain ⟨i,hi,ix'⟩:=Finset.mem_map.mp hx
    have hk:D.k i=3:=(Finset.mem_filter.mp hi).2
    have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm
    have mo:ord x M=1:=square_polar_order_locator x ⟨i,ix⟩
    have u:=contact i ix
    omega
   rw[if_neg hx]
   by_cases site: ∃ i:I,x=jK (BinaryIRSProfile.domain i)
   ·obtain ⟨i,ix⟩:=site
    have mo:ord x M=1:=square_polar_order_locator x ⟨i,ix⟩
    by_cases hi:2≤ D.k i
    ·have u:=contact i ix
     omega
    ·have allow:squarePolarAllowance D x=1:=by
      unfold squarePolarAllowance
      apply if_pos
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
     omega
   ·have mo:ord x M=0:=square_polar_order_locator_exterior x site
    omega
  have hd:=rational_derivative_lower_of_bound x fn fdn m h
  rw[fd,ord_pow x On] at hd
  unfold m at hd
  change 2*(threeSiteIndicator D x-squarePolarAllowance D x)-
    2*(threeSiteIndicator D x-squarePolarAllowance D x)%2≤2*ord x O at hd
  omega
 have res:=Finset.sum_le_sum row
 rw[sum_threeSiteIndicator_eq D cap A Finset.subset_union_right,
  Finset.sum_add_distrib,polarSupport41_sum O A Finset.subset_union_left] at res
 have lo:=sum_allowance_le D A
 rw[spatialDegree_extend jK _ O₀] at res
 omega
theorem native_determinant_degree_lower51 {D:KerD45Data} (S:KerD45Syzygy D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  4*(D.n3:ℤ)-2*((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree (nativeDeterminantValue p q r):=by
 have h:=BetaKernel.Table.NonzeroFields.determinant_degree S p q r p2 q2 r2
 change (S.Q2.natDegree:ℤ)=spatialDegree (nativeDeterminantValue p q r)+4194304-2*S.p.natDegree at h
 have p:=D.n_sum_eq_N
 change D.n0+D.n1+D.n2+D.n3=2097152 at p
 have g:=S.Q2_U_bound
 have s₂:=S.U_counts_ineqs.2.1
 have s₃:=S.U_counts_ineqs.2.2.1
 omega
theorem native_determinant_degree_lower {D:KerD45Data} (S:KerD45Syzygy D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  -2*((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree (nativeDeterminantValue p q r):=by
 have h:=BetaKernel.Table.NonzeroFields.determinant_degree S p q r p2 q2 r2
 change (S.Q2.natDegree:ℤ)=spatialDegree (nativeDeterminantValue p q r)+4194304-2*S.p.natDegree at h
 have p:=D.n_sum_eq_N
 change D.n0+D.n1+D.n2+D.n3=2097152 at p
 have g:=S.Q2_U_bound
 have s₂:=S.U_counts_ineqs.2.1
 have s₃:=S.U_counts_ineqs.2.2.1
 omega
theorem native_nonsquare_Tzero_excluded {D:KerD45Data} (S:KerD45Syzygy D)
  (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4)
  (O_ne:rationalOdd (nativeBetaCoefficient D)≠0)
  (cap: ∀ i,D.k i≤3) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261)
  (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<325960001+1053*(D.n3:ℤ)):False:=by
 let a:=planeMap (D.gj 2)
 let M:=planeMap Ndom
 let Q:=planeMap q
 let k:=nativeDeterminantValue p q r
 let O:=rationalOdd (nativeBetaCoefficient D)
 let H:=(D.f1.map planeMap).eval (planeValue S)
 let u:=nativeShiftedQuotient S q r
 let J:=nativePolarQuotient S p q
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 have aN:a≠0:=nz _ D.g2_ne_zero
 have Qn:Q≠0:=nz _ qn
 have kN:k≠0:=native_determinant_nonzero S p q r p2 q2 r2
 have Hform:H=a*(M^3*R^4):=((div_eq_iff aN).mp norm).trans (mul_comm _ _)
 have det:(planeMap p)^2+Q*planeMap r=M^2*k:=by
  unfold M k nativeDeterminantValue
  rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ mn)]
 have res:=mapped_native_resultant S (planeMap p) Q (planeMap r) M k
  (by rw[←map_pow,p2]) (by unfold Q;rw[←map_pow,q2]) (by rw[←map_pow,r2]) det
 change planeMap D.ResY=H*M^8*k^4 at res
 have Rn:R≠0:=fun z=> nz _ D.ResY_ne_zero (by
  simp only[res,Hform,z,zero_pow (by decide:(4:ℕ)≠0),mul_zero,zero_mul])
 have result:planeMap D.ResY=a*M^11*R^4*k^4:=by rw[res,Hform];ring
 have dRes:=congrArg spatialDegree result
 rw[spatialDegree_algebraMap,
  spatialDegree_mul (mul_ne_zero (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ Rn)) (pow_ne_zero _ kN),
  spatialDegree_mul (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ Rn),
  spatialDegree_mul aN (pow_ne_zero _ mn),spatialDegree_pow mn,spatialDegree_pow Rn,spatialDegree_pow kN] at dRes
 change (D.ResY.natDegree:ℤ)=spatialDegree (planeMap (D.gj 2))+11*spatialDegree (planeMap Ndom)+
  4*spatialDegree R+4*spatialDegree k at dRes
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree] at dRes
 have rp:=D.natDegree_ResY_le
 have wf:=D.hWF_lo
 change 5242875≤ D.W_F+1 at wf
 change D.ResY.natDegree≤9*D.W_F-26214375+5 at rp
 have resCap:((D.gj 2).natDegree:ℤ)+4*spatialDegree R+4*spatialDegree k+2097152≤9*t-24:=by
  unfold t
  omega
 have aB:=D.natDegree_gj_le 2
 change (D.gj 2).natDegree≤ D.W_F+1-5242875 at aB
 have aCap:((D.gj 2).natDegree:ℤ)≤ t:=by unfold t;omega
 have norm0:H/a=M^3*R^4+M^4*(0:E)^4:=by
  change (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=_
  rw[norm,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero]
 obtain ⟨γ,g4,gl⟩:=native_normalized_plane_fourth S p q p2 q2 R 0 norm0
 let g:=planeMap (C γ)
 have gn:g≠0:=nz _ (C_ne_zero.mpr (fun z=> locator_structure.2.1
  (by rw[←g4,z,zero_pow (by decide:(4:ℕ)≠0)])))
 have gl':J=a*(g*R)^2:=by
  unfold J nativePolarQuotient
  change (Q*planeValue S+planeMap p)/M=_
  rw[show Q*planeValue S+planeMap p=M*a*(g*R)^2 from gl]
  rw[mul_assoc M a,mul_comm M,mul_div_cancel_right₀ _ mn]
 have Jn:J≠0:=gl'.symm ▸ mul_ne_zero aN (pow_ne_zero _ (mul_ne_zero gn Rn))
 have degJ:spatialDegree J=((D.gj 2).natDegree:ℤ)+2*spatialDegree R:=by
  rw[gl',spatialDegree_mul aN (pow_ne_zero _ (mul_ne_zero gn Rn)),spatialDegree_pow (mul_ne_zero gn Rn),
   spatialDegree_mul gn Rn]
  dsimp only[a,g]
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
  norm_num
 have mass:4*(D.n3:ℤ)≤spatialDegree k+2*(((D.gj 2).natDegree:ℤ)+2*spatialDegree R)+4*l:=by
  rw[←degJ]
  exact native_polar_signed_degree66 S p q r bn qn p2 q2 r2 cap Jn
 have kMin:4*(D.n3:ℤ)-2*l≤ spatialDegree k:=native_determinant_degree_lower51 S p q r p2 q2 r2
 have φMin:(D.n3:ℤ)-l≤ spatialDegree O:=native_odd_degree_lower41 bn cap O_ne
 have uq:=(native_general_companion S p q r p2 q2 r2 R 0 norm0).1
 have uEq:u=O*R^2:=by
  unfold u nativeShiftedQuotient
  rw[add_comm (planeMap r),uq]
  change (M^2*(O*R^2+Q*(0:E)^2))/M^2=_
  rw[zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,mul_comm (M^2),
   mul_div_cancel_right₀ _ (pow_ne_zero _ mn)]
 have eqE:spatialDegree (Q*u)=1048576+2*spatialDegree O+2*spatialDegree R:=by
  rw[uEq,spatialDegree_mul Qn (mul_ne_zero O_ne (pow_ne_zero _ Rn)),
   spatialDegree_mul O_ne (pow_ne_zero _ Rn),spatialDegree_pow Rn]
  dsimp only[Q]
  rw[spatialDegree_algebraMap,native_nonsquare_q_degree bn q qn q2 width O_ne]
  ring
 have Eu:Q*u ≠0:=by rw[uEq];exact mul_ne_zero Qn (mul_ne_zero O_ne (pow_ne_zero _ Rn))
 have rel:Q*u=k+planeMap (C (Ndom.coeff 1))*a^2*R^4:=
  native_shifted_main_polar_relation S p q r p2 q2 r2 R 0 norm0
 have Ln:planeMap (C (Ndom.coeff 1))≠0:=nz _ (C_ne_zero.mpr locator_structure.2.1)
 have b:=spatialDegree_add_le (rel ▸ Eu)
 rw[←rel,eqE,spatialDegree_mul (mul_ne_zero Ln (pow_ne_zero _ aN)) (pow_ne_zero _ Rn),
  spatialDegree_mul Ln (pow_ne_zero _ aN),spatialDegree_pow aN,spatialDegree_pow Rn] at b
 dsimp only[a] at b
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C] at b
 have castb:1048576+2*spatialDegree O+2*spatialDegree R≤
   max (spatialDegree k) (2*((D.gj 2).natDegree:ℤ)+4*spatialDegree R):=by
  simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_add] using b
 exact pure_polar_arithmetic t l _ _ _ _ (D.n3:ℤ) gate (by positivity) (by unfold l;positivity) aCap
  φMin kMin mass resCap (le_max_iff.mp castb)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
namespace ProximityPrize.SubmissionBinaryLower.Square6430
open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
section NativeGlobal311
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z=> by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega)
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem sum_extension (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact spatialDegree_extend jK u un
/-- In the square branch the determinant and the product of the
shifted quotient with q have even order at every geometric point.
This lets a point of odd leading order count twice in the sum. -/
private theorem pair_order66 {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r)
  (kn:nativeDeterminantValue p q r≠0) (un:nativeShiftedQuotient s q r≠0)
  (qn:planeMap q≠0) (x:L):
  (ord x (ext (nativeDeterminantValue p q r))+
    ord x (ext (nativeShiftedQuotient s q r))+ord x (ext (planeMap q)))%2=0:=by
 have det:nativeDeterminantValue p q r=d.determinant^2:=by
  unfold nativeDeterminantValue
  rw[d.determinant_sq,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
 have shift:nativeShiftedQuotient s q r*planeMap q=(planeMap q*d.T)^2:=by
  unfold nativeShiftedQuotient
  rw[add_comm,d.centre]
  rw[show planeMap q*(planeMap Ndom)^2*d.T^2=planeMap q*d.T^2*(planeMap Ndom)^2 by ring,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 Mn)]
  ring
 have h:=mul_ne_zero kn (mul_ne_zero un qn)
 have prod:nativeDeterminantValue p q r*(nativeShiftedQuotient s q r*planeMap q)=
    (d.determinant*(planeMap q*d.T))^2:=by rw[det,shift,←mul_pow]
 have ne:ext (d.determinant*(planeMap q*d.T))≠0:=by
  apply (_root_.map_ne_zero ext).mpr
  intro eq
  rw[eq,zero_pow (by decide:(2:ℕ)≠0)] at prod
  exact h prod
 have eq:=congrArg (fun u:E=>ord x (ext u)) prod
 simp only[map_mul,map_pow] at eq
 rw[ord_mul x ((_root_.map_ne_zero ext).mpr kn)
      (mul_ne_zero ((_root_.map_ne_zero ext).mpr un) ((_root_.map_ne_zero ext).mpr qn)),
    ord_mul x ((_root_.map_ne_zero ext).mpr un) ((_root_.map_ne_zero ext).mpr qn)] at eq
 simp only[map_mul] at ne
 rw[ord_pow x ne] at eq
 omega
private theorem pair_round66 (u c i a:ℤ)
  (hi:0≤ i) (hc:0≤ c) (par:u%2=0) (raw:5*c+a%2≤u+5*i):
  4*c+2*(a%2)≤u+6*i:=by omega

/-- At an exceptional double site each nonzero loss pays for a short leading
root. For zero loss the pole is maximal. If the leading order were two, the
derivative of the shifted product would have a pole, except for the boundary
case of a simple middle Wronskian. There the polar has impossible parity. -/
private theorem even_deep68 (x:L) {a M Q V P R:G}
  (an:a≠0) (mn:M≠0) (qn:Q≠0) (mo:ord x M=1)
  (ao:ord x a=2) (qo:1≤ord x Q)
  (pn:P=0∨1≤ord x P)
  (vn:V≠0) (vo:ord x V=1-2*ord x Q)
  (ad:rationalDerivative (a*V)=0∨0≤ord x (rationalDerivative (a*V)))
  (line:Q*V+P=M*(a*R^2)):False:=by
 have av:ord x (a*V)=3-2*ord x Q:=by rw[ord_mul x an vn];omega
 obtain ⟨nz',de⟩:=rational_derivative_odd_order x (mul_ne_zero an vn) (by omega)
 have pos:=ad.resolve_left nz'
 have q1:ord x Q=1:=by omega
 have qv:ord x (Q*V)=0:=by rw[ord_mul x qn vn];omega
 have val:Q*V+P≠0 ∧ ord x (Q*V+P)=0:=by
  rcases pn with pz|p1
  ·rw[pz,add_zero];exact ⟨mul_ne_zero qn vn,qv⟩
  ·by_cases hp:P=0
   ·rw[hp,add_zero];exact ⟨mul_ne_zero qn vn,qv⟩
   obtain ⟨n,h⟩:=ord_add_of_lt x (mul_ne_zero qn vn) hp (by omega)
   exact ⟨n,h.trans qv⟩
 rw[line] at val
 have rn:R≠0:=by
  intro eq
  apply val.1
  rw[eq,zero_pow (by decide:(2:ℕ)≠0),mul_zero,mul_zero]
 have zz:=val.2
 rw[ord_mul x mn (mul_ne_zero an (pow_ne_zero _ rn)),
    ord_mul x an (pow_ne_zero _ rn),ord_pow x rn] at zz
 omega

private theorem even_cost68 (x:L) {a M Q V P R:G} {m K₀ U₀:ℤ}
  (an:a≠0) (mn:M≠0) (qn:Q≠0) (mo:ord x M=1)
  (ap:1≤ord x a) (aq:ord x a≤2*ord x Q)
  (pn:P=0∨1≤ord x P) (m0:0≤m) (mq:m≤2*ord x Q)
  (kc:2*((m+1)/2)≤K₀) (uc: -U₀≤max 0 (2*m-ord x Q))
  (deep:0<m→V≠0∧ord x V=1-m)
  (ad:rationalDerivative (a*V)=0∨0≤ord x (rationalDerivative (a*V)))
  (line:Q*V+P=M*(a*R^2))
  (odd:ord x a%2≤K₀+U₀+ord x Q)
  (par:(K₀+U₀+ord x Q)%2=0):
  4≤ord x a+2*(K₀+U₀+ord x Q):=by
 by_contra! bad
 have ao:ord x a=2:=by omega
 have me:m=2*ord x Q:=by omega
 obtain ⟨vn,vo⟩:=deep (by omega)
 exact even_deep68 x an mn qn mo ao (by omega) pn vn (by omega) ad line
private theorem even_site68 {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  (j:I) (ix:x=jK (BinaryIRSProfile.domain j)) (hj:j∈nativeExceptionalTwoSites D):
  let k:=ext (nativeDeterminantValue p q r)
  let u:=ext (nativeShiftedQuotient s q r)
  let Q:=ext (planeMap q)
  let a:=ext (planeMap (D.gj 2))
  4≤ord x a+2*(ord x k+ord x u+ord x Q+4*squarePolarAllowance D x-6*alphaThreeCredit D x) ∧
   (2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) ∨
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j)):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let M:=ext (planeMap Ndom)
 let v:=ext (planeValue s)
 let P₀:=ext (planeMap p)
 let Q₀:=ext (planeMap q)
 let B₀:=ext (planeMap r)
 let k:=ext (nativeDeterminantValue p q r)
 let u:=ext (nativeShiftedQuotient s q r)
 let i₀:=squarePolarAllowance D x
 let c₀:=alphaThreeCredit D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:Q₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
 have uN:u≠0:=(_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero s p0 q r q2 r2)
 let l:=ext (planeMap (C (Ndom.coeff 1)))
 have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
 have lc:ord x l=0:=extended_constant_order x _
 have ab:l*(a*b)=M*Q₀^2:=by
  simpa only [l,a,b,M,Q₀,map_mul,map_pow] using congrArg (fun z => ext (planeMap z)) d.q_square
 have abOrd:=congrArg (ord x) ab
 rw[ord_mul x ln (mul_ne_zero aN bN),lc,zero_add,ord_mul x aN bN,
  ord_mul x mN (pow_ne_zero 2 qN),ord_pow x qN] at abOrd
 change ord x a+ord x b=ord x M+2*ord x Q₀ at abOrd
 have cs:c₀=0∨c₀=1:=by unfold c₀ alphaThreeCredit; split<;>simp
 have det:M ^ 2*k=P₀ ^ 2+Q₀*B₀:=by
  have h:(planeMap Ndom) ^ 2*nativeDeterminantValue p q r=(planeMap p) ^ 2+planeMap q*planeMap r:=by
   unfold nativeDeterminantValue
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P₀,Q₀,B₀,map_mul,map_pow,map_add] using congrArg ext h
 have quo:M ^ 2*u=B₀+Q₀*v ^ 2:=by
  have h:(planeMap Ndom) ^ 2*nativeShiftedQuotient s q r=planeMap r+planeMap q*(planeValue s) ^ 2:=by
   unfold nativeShiftedQuotient
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,u,B₀,Q₀,v,map_mul,map_pow,map_add] using congrArg ext h
 have poll (p:K[X]):0≤ord x (ext (planeMap p)):=by rw[extended_polynomial_order]; positivity
 have a0:0≤ord x a:=poll _
 have b0:0≤ord x b:=poll _
 let shiftedV (y:K):=ext (planeValue s+planeMap (C y))
 let shiftedP (y:K):=ext (planeMap (p+q*C y))
 let shiftedR (y:K):=ext (planeMap (r+q*(C y) ^ 2))
 obtain ⟨two,root⟩:=(Finset.mem_filter.mp hj).2
 have hi:2≤D.k j:=two.ge
 have me:ord x M=1:=square_polar_order_locator x ⟨j,ix⟩
 have cr:=alphaThreeCredit_at D j x ix
 have low:i₀=0:=by
  unfold i₀ squarePolarAllowance
  apply if_neg
  intro hx
  obtain ⟨i,mi,h⟩:=Finset.mem_map.mp hx
  change jK (BinaryIRSProfile.domain i)=x at h
  have ij:=BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
  have bad:=(Finset.mem_filter.mp mi).2
  rw[ij] at bad; omega
 let y:=D.y j
 let yy:=ext (planeMap (C y))
 have vY:shiftedV y=v+yy:=by simp only[shiftedV,v,yy,map_add]
 have pY:shiftedP y=P₀+Q₀*yy:=by simp only[shiftedP,P₀,Q₀,yy,map_add,map_mul]
 have rY:shiftedR y=B₀+Q₀*yy ^ 2:=by simp only[shiftedR,B₀,Q₀,yy,map_add,map_mul,map_pow]
 obtain ⟨e₁,e₂,e₃⟩:=translated_sums Q₀ P₀ B₀ v yy
 have dY:M ^ 2*k=(shiftedP y) ^ 2+Q₀*shiftedR y:=by rw[pY,rY,e₂]; exact det
 have uY:M ^ 2*u=shiftedR y+Q₀*(shiftedV y) ^ 2:=by rw[vY,rY,e₃]; exact quo
 have credit:c₀=(if D.k j=3 then 1 else 0):=cr
 have c0:0 ≤ c₀:=by rw[credit]; split<;>omega
 have co:=alpha_high_contact_extension s j hi (cap j) (primitive j) bn p q r qn p2 q2 r2 x ix
 have co':(shiftedP y=0∨1+2*c₀≤ord x (shiftedP y))∧2*c₀≤ord x Q₀ ∧
   (shiftedR y=0∨2+2*c₀≤ord x (shiftedR y)) ∧
   (shiftedV y≠0 → ord x (shiftedV y)≤0 →
    (shiftedP y=0∨3+4*c₀≤2*ord x (shiftedP y)+ord x (shiftedV y)) ∧
    1+4*c₀≤2*ord x Q₀+ord x (shiftedV y) ∧
     (shiftedR y=0∨5+4*c₀≤2*ord x (shiftedR y)+ord x (shiftedV y))):=by
  rw[credit]; exact co
 obtain ⟨pC,qC,rC,mix⟩:=co'
 obtain ⟨m,m0,mC,kC,uC,_,_,deep⟩:=alpha_plane_high_full (p:=shiftedP y) (q:=Q₀)
  (r:=shiftedR y) (V:=shiftedV y) (M:=M) (k:=k) (U:=u)
  x qN mN kN uN dY uY me c₀ c0 pC qC rC mix
 have b1:1≤ord x b:=by
  dsimp only[b]
  rw[ix,extended_polynomial_order,← eq_rootMultiplicity_map (jK).injective]
  have d:=(rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site j hi)
  omega
 obtain ⟨ad,bd⟩:=native_high_shifted_contacts s j (cap j)
 have ad':rationalDerivative (a*shiftedV y)=0∨0≤ord x (rationalDerivative (a*shiftedV y)):=by
  dsimp only[a,shiftedV]
  rw[← map_mul,rationalDerivative_extend,ix]
  exact extended_order_at_least _ _ 0 (ad.imp_right ((Int.natCast_nonneg _).trans ·))
 let R:=ext (planeMap (C d.gamma)*d.R)
 have line:Q₀*shiftedV y+shiftedP y=M*(a*R^2):=by
  rw[vY,pY,e₁]
  have hl:=d.line
  rw[d.polar_eq] at hl
  simpa only [Q₀,v,P₀,M,a,R,map_mul,map_add,map_pow] using congrArg ext hl
 have ap:1≤ord x a:=by
  dsimp only[a]
  rw[ix,extended_polynomial_order,← eq_rootMultiplicity_map (jK).injective]
  have hh:=(rootMultiplicity_pos D.g2_ne_zero).mpr (show (D.gj 2).IsRoot (BinaryIRSProfile.domain j) from root)
  omega
 have ze:c₀=0:=by rw[credit,two];decide
 have odd:= (square_places d p0 bn qn p2 q2 r2 cap primitive x).2.1
 change 5*c₀+ord x a%2≤ord x k+ord x u+ord x Q₀+5*i₀ at odd
 have par:=pair_order66 d (native_determinant_nonzero s p q r p2 q2 r2)
    (native_shifted_quotient_nonzero s p0 q r q2 r2) (nz _ qn) x
 constructor
 case right =>
  have g:2≤ord x a∨2≤ord x b:=by omega
  dsimp only[a,b] at g
  rw[ix,extended_polynomial_order,extended_polynomial_order,← eq_rootMultiplicity_map (jK).injective,
    ← eq_rootMultiplicity_map (jK).injective] at g
  omega
 change 4≤ord x a+2*(ord x k+ord x u+ord x Q₀+4*i₀-6*c₀)
 simp only [low,ze,mul_zero,add_zero,zero_add,sub_zero] at odd pC mC kC ⊢
 exact even_cost68 x aN mN qN me ap (by linarith only[b1,me,abOrd]) pC m0 mC kC uC deep ad' line odd par
def squareBounds53 (t n m v z exc:ℤ):Prop:=
 (∀ e₂ f₁:ℤ,0≤z→0≤e₂→e₂=exc→e₂+3*v≤255600→e₂≤78000→0≤f₁→e₂≤f₁→
 (2504*z+1768*(n+m+e₂)+586*v≤391415070+494*f₁ ∧
 1042748789326+957969*z≤4000000*t+6336015*n+3048054*m-3496826*v+150292*f₁-237386*e₂)) ∧
 (∀ e₂ f₁:ℤ,0≤z→0≤e₂→e₂=exc→e₂+3*v≤255600→78000≤e₂→0≤f₁→e₂≤f₁→
 (2214*z+1588*(n+m+e₂)+408*v≤396453140+494*f₁ ∧
 1057841635134+819467*z≤4000000*t+6940769*n+3426887*m-3746933*v+164088*f₁-84371*e₂))
def BetaObjective (D:KerD45Data):Prop:=
  squareBounds53 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
   (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card ∧ D.gj 1≠0 ∧
   ∀ j∈nativeExceptionalTwoSites D, 2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) ∨
      2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j)
set_option maxHeartbeats 4000000 in
private theorem project (t k e l n m v z exc:ℤ) (hn:0≤ n) (hm:0≤ m) (hv:0≤ v)
  (hw:t+2*(n+m)<510261) (hz:z≤ t) (hl:l=n+m) (first:6*v≤ k+e+4*l)
  (pair:4*v+2*z≤k+e+6*l) (second:5*v+z≤ k+e+5*l) (upper:k+e≤4*t-1048576)
  (third:6*v≤ e+2*t+2*l) (odd:5*v+z≤ e+2*t+3*l) (noCross:1000000*t+2436490*n+1218181*m-1087331*v-67688*z<292863*1000000)
  (noLead:1000000*t+2490636*n+1245221*m-1108016*v-63613*z<295072*1000000)
  (strong:4*exc≤t+2*(4*t-1048576+4*l-6*v))
  (cap:k+e≤6*t+2*l-2097152∨e≤2*t-1048576):
  squareBounds53 t n m v z exc:=by
 subst l
 constructor <;> intro e₂ f₁ sz nn _ high bracket nf cash <;>
   rcases cap with c|c <;> constructor <;> linarith
private theorem upper {D:KerD45Data} (S:KerD45Syzygy D)
  (q r:K[X]) (qn:q≠0) (un:nativeShiftedQuotient S q r≠0)
  (capr:(r.natDegree:ℤ)≤(D.W_F:ℤ)-5242874+3*wY-1)
  (capq:(q.natDegree:ℤ)≤(D.W_F:ℤ)-5242874)
  (epcap:max 0 (spatialDegree (planeValue S)-wY)≤1048576)
  (k l:ℤ) (kl: -2*l≤ k)
  (kcap:k+max 0 (spatialDegree (planeValue S)-wY)+5≤2*((D.W_F:ℤ)-5242874)):
  k+spatialDegree (planeMap q*nativeShiftedQuotient S q r)≤4*((D.W_F:ℤ)-5242874)-1048576 ∧
  (k+spatialDegree (planeMap q*nativeShiftedQuotient S q r)≤6*((D.W_F:ℤ)-5242874)+2*l-2097152 ∨
   spatialDegree (planeMap q*nativeShiftedQuotient S q r)≤2*((D.W_F:ℤ)-5242874)-1048576):=by
 let v:=planeValue S
 let p:=planeMap r+planeMap q*v^2
 have pn:p≠0:=fun z=> un (by change p/(planeMap Ndom)^2=0;rw[z,zero_div])
 have de:spatialDegree (planeMap q*nativeShiftedQuotient S q r)=
   (q.natDegree:ℤ)+spatialDegree p-4194304:=by
  rw[spatialDegree_mul (nz _ qn) un,spatialDegree_algebraMap]
  change (q.natDegree:ℤ)+spatialDegree (p/(planeMap Ndom)^2)=_
  rw[spatialDegree_div pn (pow_ne_zero _ Mn),spatialDegree_pow Mn,spatialDegree_algebraMap,locator_degree]
  norm_num
  ring
 rw[de]
 have nn:(wY:ℤ)=1048575:=by decide
 have hp:spatialDegree p≤ r.natDegree ∨
   spatialDegree p≤ q.natDegree+2*spatialDegree v:=by
  by_cases vn:v=0
  ·left
   unfold p
   rw[vn,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,spatialDegree_algebraMap]
  ·have h:=spatialDegree_add_le pn
   change spatialDegree p≤ max (spatialDegree (planeMap r)) (spatialDegree (planeMap q*v^2)) at h
   rw[spatialDegree_algebraMap,spatialDegree_mul (nz _ qn) (pow_ne_zero _ vn),
    spatialDegree_algebraMap,spatialDegree_pow vn] at h
   exact le_max_iff.mp h
 rcases hp with first|second
 ·have ep:=le_max_left (0:ℤ) (spatialDegree (planeValue S)-wY)
  refine ⟨?_,Or.inr ?_⟩<;>linarith only[kcap,first,capr,capq,nn,ep]
 ·have ep:=le_max_right (0:ℤ) (spatialDegree v-wY)
  change k+max 0 (spatialDegree v-wY)+5≤2*((D.W_F:ℤ)-5242874) at kcap
  change max 0 (spatialDegree v-wY)≤1048576 at epcap
  refine ⟨?_,Or.inl ?_⟩<;>linarith only[second,capq,kcap,ep,epcap,nn,kl]
theorem nonzero_square_objective {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cap: ∀ i,D.k i≤3)
  (zcap:(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree≤D.W_F+1-5242875)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261):
  CrossObjective6430 D∨BetaObjective D:=by
 let a:=planeMap (D.gj 2)
 let k:=nativeDeterminantValue p q r
 let u:=nativeShiftedQuotient s q r
 let Q:=planeMap q
 let lead:=((D.gj 2).map jK).roots.toFinset
 let set:=(support (ext Q) ∪ (support (ext k) ∪ support (ext u))) ∪
   (support (ext a) ∪ (lead ∪ alphaThreeSites D))
 have kn:=native_determinant_nonzero s p q r p2 q2 r2
 have un:=native_shifted_quotient_nonzero s p0 q r q2 r2
 have cs:support (ext k) ∪ support (ext u) ⊆ set:=
  Finset.subset_union_right.trans Finset.subset_union_left
 have ks:=sum_extension k kn set (Finset.subset_union_left.trans cs)
 have us:=sum_extension u un set (Finset.subset_union_right.trans cs)
 have qs:=sum_extension Q (nz _ qn) set (Finset.subset_union_left.trans Finset.subset_union_left)
 have co:lead ∪ alphaThreeSites D ⊆ set:=
  Finset.subset_union_right.trans Finset.subset_union_right
 have three:=sum_three_credit D cap set (Finset.subset_union_right.trans co)
 have slots:=sum_allowance_le D set
 let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
   (Finset.subset_union_left.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a]
  rw[extended_polynomial_order];omega
 have row (x:L):=square_places d p0 bn qn p2 q2 r2 cap primitive x
 have pair (x:L):4*alphaThreeCredit D x+2*odd x≤
    ord x (ext k)+ord x (ext u)+ord x (ext Q)+6*squarePolarAllowance D x:=by
  exact pair_round66 _ _ _ (ord x (ext a)) (by unfold squarePolarAllowance;split<;>decide)
    (by unfold alphaThreeCredit;split<;>decide) (pair_order66 d kn un (nz _ qn) x) (row x).2.1
 let exset:=(nativeExceptionalTwoSites D).map nativeDomainEmbedding
 have aroot (j:I) (hj:j∈nativeExceptionalTwoSites D):
    jK (BinaryIRSProfile.domain j)∈lead:=by
  apply Multiset.mem_toFinset.mpr
  exact (mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr D.g2_ne_zero)).mpr (by
    change eval (jK (BinaryIRSProfile.domain j)) ((D.gj 2).map jK)=0
    rw[eval_map_apply,(Finset.mem_filter.mp hj).2.2,map_zero])
 have es:exset⊆set:=by
  intro x hx
  obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hx
  exact co (Finset.mem_union_left _ (aroot j hj))
 have extra (x:L): (if x∈exset then (4:ℤ) else 0) ≤
    ord x (ext a)+2*(ord x (ext k)+ord x (ext u)+ord x (ext Q)+4*squarePolarAllowance D x-
      6*alphaThreeCredit D x):=by
  split
  next hx=>
   obtain ⟨j,hj,ix⟩:=Finset.mem_map.mp hx
   exact (even_site68 d p0 bn qn p2 q2 r2 cap primitive x j ix.symm hj).1
  next =>
   have aa:0≤ord x (ext a):=by dsimp only[a];rw[extended_polynomial_order];positivity
   exact add_nonneg aa (mul_nonneg (by decide) (sub_nonneg.mpr (row x).1))
 have ax:=sum_extension a (nz _ D.g2_ne_zero) set
  (Finset.subset_union_left.trans Finset.subset_union_right)
 have mass:=Finset.sum_le_sum (s:=set) (fun x _=>extra x)
 rw[← Finset.sum_filter,show set.filter (fun x=> x∈exset)=exset from
   Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr es),Finset.sum_const,
   nsmul_eq_mul,show exset.card=(nativeExceptionalTwoSites D).card from Finset.card_map _] at mass
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ax,ks,us,qs,three] at mass
 have enough (j:I) (hj:j∈nativeExceptionalTwoSites D):
    2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) ∨
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j):=
  (even_site68 d p0 bn qn p2 q2 r2 cap primitive _ j rfl hj).2
 have joint:=Finset.sum_le_sum (s:=set) (fun x _=>pair x)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,qs,three,osum] at joint
 have h:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).1)
 have h₂:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.1)
 have h₃:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.2.1)
 have h₄:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.2.2)
 change (∑ x∈set,6*alphaThreeCredit D x) ≤
  ∑ x∈set,(ord x (ext k)+ord x (ext u)+ord x (ext Q)+4*squarePolarAllowance D x) at h
 change (∑ x∈set,(5*alphaThreeCredit D x+odd x)) ≤
  ∑ x∈set,(ord x (ext k)+ord x (ext u)+ord x (ext Q)+5*squarePolarAllowance D x) at h₂
 change (∑ x∈set,6*alphaThreeCredit D x) ≤
  ∑ x∈set,(ord x (ext u)+3*ord x (ext Q)+2*squarePolarAllowance D x) at h₃
 change (∑ x∈set,(5*alphaThreeCredit D x+odd x)) ≤
  ∑ x∈set,(ord x (ext u)+3*ord x (ext Q)+3*squarePolarAllowance D x) at h₄
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,qs,three,osum] at h h₂ h₃ h₄
 let t:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 have w:(wY:ℤ)=1048575:=by decide
 have kc:spatialDegree k+ε+5≤2*t:=by
  have hk:=native_wronskian_quotient_cap s kn p2 q2 r2
  change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at hk
  unfold t;linarith only[hk]
 have ep:ε≤1048576:=by
  have hk: -2*((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree k:=native_determinant_degree_lower s p q r p2 q2 r2
  change D.W_F+1-5242875+2*(D.n0+D.n1)<510261 at width
  unfold t at kc
  clear * - kc hk width;omega
 have qc:(q.natDegree:ℤ)≤ t:=by
  have hq:=native_square_middle_q_degree bn qn d.q_square
  have ha:=D.natDegree_gj_le 2
  have hb:=D.natDegree_gj_le 1
  have lo:=D.hWF_lo
  change 5242875≤ D.W_F+1 at lo
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at ha
  change (D.gj 1).natDegree≤ D.W_F+1-3145725 at hb
  unfold t;clear * - hq ha hb lo;omega
 have hi:=upper s q r qn un (native_r_wronskian_degree_cap s r r2) qc ep
  (spatialDegree k) l (native_determinant_degree_lower s p q r p2 q2 r2) kc
 have hu:spatialDegree k+(spatialDegree Q+spatialDegree u)≤4*t-1048576:=by
  rw[spatialDegree_mul (nz _ qn) un] at hi;exact hi.1
 change (∑ x∈set,squarePolarAllowance D x)≤ l at slots
 rw[spatialDegree_mul (nz _ qn) un] at hi
 have ql:spatialDegree Q≤t:=by unfold Q;rw[spatialDegree_algebraMap];exact qc
 have hz:z≤t:=by
  have lo:=D.hWF_lo
  change 5242875≤D.W_F+1 at lo
  unfold z t;clear * - zcap lo;omega
 by_cases matchCross:292863*1000000≤1000000*t+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*z
 ·exact Or.inl (Or.inl matchCross)
 by_cases matchLead:295072*1000000≤1000000*t+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-1108016*(D.n3:ℤ)-63613*z
 ·exact Or.inl (Or.inr (Or.inl matchLead))
 right
 have leadcap:spatialDegree a≤t:=by
  have ha:=D.natDegree_gj_le 2
  have lo:=D.hWF_lo
  change 5242875≤ D.W_F+1 at lo
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at ha
  unfold a t;rw[spatialDegree_algebraMap];omega
 have strong:4*((nativeExceptionalTwoSites D).card:ℤ)≤t+2*(4*t-1048576+4*l-6*D.n3):=by
  linarith only [mass,leadcap,slots,hu]
 refine ⟨?_,bn,enough⟩
 exact project t (spatialDegree k) (spatialDegree Q+spatialDegree u) l D.n0 D.n1 D.n3 z (nativeExceptionalTwoSites D).card
  (by positivity) (by positivity) (by positivity)
  (by unfold t;norm_num[wY] at width;omega) hz (by simp[l])
  (by linarith only[h,slots]) (by linarith only[joint,slots]) (by linarith only[h₂,slots]) hu (by linarith only[h₃,slots,ql]) (by linarith only[h₄,slots,ql]) (lt_of_not_ge matchCross) (lt_of_not_ge matchLead) strong hi.2
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.Square6430
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407TerminalResultant (planeMap planeValue)
section
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
theorem payment_of_flat_beta6430 (hq:q=1∨q=2) (window:ResidualWindow f)
  (derivativeGate:B6407SmallGateOrdinary.DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤510260)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤315700000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<75501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (p0:s.P0=0)
  {p Q r:K[X]} (data:NativeFlatBetaData s p Q r) (G:PlaceInputs d.D p Q r)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree) (no:¬BetaDirect6430.J60.other d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have width:d.D.W_F+1-5*wY+2*(d.D.n0+d.D.n1)<510261:=by
  rw[d.weight,counts.1,counts.2.1]
  norm_num[wY]
  omega
 have threeCount:(three f).card=count f.k 3:=rfl
 have triples:count f.k 3≤85200:=by clear * - threeCount ev;omega
 exact BetaDirect6430.beta_direct_close_6430 hq f window.lower (le_trans window.weightCap (by decide))
  (window.height.trans (Nat.mul_le_mul_right _ (by decide))) cap plane tight42 (by omega) derivativeGate (by omega)
  (by omega) (by omega) den red S P Az native gap d s p0
  (native_M21_nonzero_of_middle s G.middle width) data G stable no
end
section
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
theorem payment_of_cross6430 (hq:q=1∨q=2) (window:ResidualWindow f)
  (gate:DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤510260)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤315700000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<75501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (clean:B6407LowTangent.CubicJetsStable f z)
  (row:CrossObjective6430 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 unfold DerivativeGate at gate
 unfold CrossObjective6430 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,← B6407H16Total.exceptional_eq_native d] at row
 rcases freshSplit64 hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 rcases row with row | row | row | row | row | row | row | row | row | (row | row | row | row | row | row | row | row | row | row | row) | (row | row | row)
 ·have pass:=B6430CrossDirectShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6430CrossDirectShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6432CrossCompanionShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6432CrossCompanionShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6438LowerCrossShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6438LowerCrossShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6440Quotient.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6440Quotient.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6439Fourth3.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6439Fourth3.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6439Fourth4.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6439Fourth4.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6450Supplement0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6450Supplement0.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6450Supplement1.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6450Supplement1.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6440Product.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6440Product.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6443XX.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6443XX.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6449Fresh.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6449Fresh.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6449Plain.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6449Plain.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B63CrossPb.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B63CrossPb.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B63CrossNq.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B63CrossNq.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B63CrossNr.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B63CrossNr.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B63CrossMu.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B63CrossMu.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B63CrossLo.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B63CrossLo.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B64CrossResidue.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B64CrossResidue.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B65CrossExtra.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B65CrossExtra.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B66CrossExtra.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B66CrossExtra.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6447Even.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6447Even.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6461Even.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6461Even.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·rw[B64CrossE8.narrow_eq65 d] at row
  have pass:=B64CrossE8.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (thinTwos46 f).card (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (Int.natCast_nonneg _) (B64CrossE8.thin_count65 f) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B64CrossE8.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
end
section
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open BetaDirect6430
open BetaKernel.NativeTypes in
private theorem square_odd54 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
 (nativeExceptionalTwoSites d.D).card≤(eligible46 f).card+(denominator (d.D.gj 2)).natDegree:=by
 let D:=d.D
 let L:=AlgebraicClosure K
 let g:=algebraMap K L
 let p:=(D.gj 2).map g
 let U:=nativeExceptionalTwoSites D
 let V:=U \ eligible46 f
 let S:=V.map nativeDomainEmbedding
 have sub:S⊆p.roots.toFinset:=by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  apply Multiset.mem_toFinset.mpr
  have nz:p≠0:=(Polynomial.map_ne_zero_iff g.injective).mpr D.g2_ne_zero
  apply (mem_roots nz).mpr
  change eval (g (BinaryIRSProfile.domain i)) ((D.gj 2).map g)=0
  rw[eval_map_apply,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.2,map_zero]
 have bound:S.card≤∑x∈S,p.rootMultiplicity x%2:=by
  rw[show S.card=(∑ _x∈S,(1:ℕ)) by simp]
  apply Finset.sum_le_sum
  intro x hx
  have pos:p.rootMultiplicity x>0:=by
   rw[←count_roots];exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (sub hx))
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have ht:=(Finset.mem_sdiff.mp hi).1
  have miss:=(Finset.mem_sdiff.mp hi).2
  have hole:¬2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
   intro n
   apply miss
   change i∈nativeExceptionalTwoSites d.D at ht
   rw[nativeExceptionalTwoSites_fibre] at ht
   obtain ⟨two,ex⟩:=(Finset.mem_filter.mp ht).2
   exact Finset.mem_union_left _ (hit_even54 d i (by rw[←d.orders];exact two) ((d.slopeFibre i).mp ex) n)
  unfold p at pos ⊢
  rw[show nativeDomainEmbedding i=g (BinaryIRSProfile.domain i) from rfl,
    ←eq_rootMultiplicity_map g.injective] at pos ⊢
  clear * - pos hole
  omega
 have eq:=reduced_leading_degree_eq_odd_sum g (D.gj 2) D.g2_ne_zero p.roots.toFinset
  (Finset.Subset.refl _)
 have low:V.card≤(denominator (D.gj 2)).natDegree:=by
  rw[eq,←show S.card=V.card from Finset.card_map _]
  exact bound.trans (Finset.sum_le_sum_of_subset sub)
 have partition:U.card=V.card+(U ∩ eligible46 f).card:=(Finset.card_sdiff_add_card_inter U (eligible46 f)).symm
 have lr:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=U) (s₂:=eligible46 f)))
 change U.card≤(eligible46 f).card+(denominator (D.gj 2)).natDegree
 omega
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
set_option maxHeartbeats 900000 in
theorem payment_of_square_beta6430 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤510260)
  (short:1000*(f.WF-5242874)+1308*(2*count f.k 0+count f.k 1)≤313142000+1197*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<75501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:Square6430.BetaObjective d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 unfold Square6430.BetaObjective at row
 obtain ⟨row,bn,enough⟩:=row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have height:=window.height
 have ht:=window.lower
 have eq:(three f).card=count f.k 3:=rfl
 have ex:(nativeExceptionalTwoSites d.D).card=exceptionalCount f:=by
  rw[nativeExceptionalTwoSites_fibre,B6407H16Total.exceptional_eq_native d]
  rfl
 have cov:(nativeExceptionalTwoSites d.D).card≤(eligible46 f).card:=by
  apply Finset.card_le_card
  intro i hi
  apply Finset.mem_union_left
  obtain ⟨two,root⟩:=(Finset.mem_filter.mp hi).2
  rcases enough i hi with aa|bb
  ·rw[nativeExceptionalTwoSites_fibre] at hi
   exact hit_even54 d i (by rw[←d.orders];exact two)
     ((d.slopeFibre i).mp (Finset.mem_filter.mp hi).2.2) aa
  ·have pos:=(rootMultiplicity_pos d.D.g2_ne_zero).mpr (show (d.D.gj 2).IsRoot (BinaryIRSProfile.domain i) from root)
   exact hit_thinTwos46 d i two bn (by omega) bb
 rw[ex] at cov
 have en:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)≤255600:=by clear * - ev eq;omega
 rcases (show (exceptionalCount f:ℤ)≤78000∨78000≤(exceptionalCount f:ℤ) by omega) with side|side
 ·have cash:(exceptionalCount f:ℤ)≤(selectedSmall67 f).card:=by
   rw[selectedSmall67_card]
   clear * - en side cov;omega
  have bill:=row.1 (exceptionalCount f) (selectedSmall67 f).card (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by rw[ex]) en side (Int.natCast_nonneg _) cash
  have paid:SquarePayer60.AffinePassFor f den.natDegree false:=
   SquarePayer60.affinePass_of_common q hq (by clear * - ht;omega) (by clear * - upper;omega)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by clear * - plane ht;omega) (by clear * - en;omega)
    (by clear * - w;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by clear * - short ht;omega) en bill.1 (by linarith only[bill.2,Int.natCast_nonneg (tightMarkedSmall67 f).card])
  exact SquarePayer60.payment_6430_of_surplus hq f window.lower (le_trans window.weightCap (by decide)) height
   den red cap (by omega) (by omega) S P Az native gap
   (SquarePayer60.surplus_of_affine hq f window.lower height cap den red paid)
 ·have cash:(exceptionalCount f:ℤ)≤(selectedLarge67 f).card:=by
   rw[selectedLarge67_card]
   clear * - en side cov;omega
  have bill:=row.2 (exceptionalCount f) (selectedLarge67 f).card (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by rw[ex]) en side (Int.natCast_nonneg _) cash
  have paid:SquareLarge67.AffinePassFor f den.natDegree false:=
   SquareLarge67.affinePass_of_common q hq (by clear * - ht;omega) (by clear * - upper;omega)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by clear * - plane ht;omega) (by clear * - en;omega)
    (by clear * - w;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by clear * - short ht;omega) en bill.1 (by linarith only[bill.2,Int.natCast_nonneg (tightMarkedLarge67 f).card])
  exact SquareLarge67.payment_6430_of_surplus hq f window.lower (le_trans window.weightCap (by decide)) height
   den red cap (by omega) (by omega) S P Az native gap
   (SquareLarge67.surplus_of_affine hq f window.lower height cap den red paid)


theorem payment_of_pure_beta64 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤510260)
  (short:1000*(f.WF-5242874)+1308*(2*count f.k 0+count f.k 1)≤313142000+1197*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<75501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:Square6430.PureBetaObjective64 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 unfold Square6430.PureBetaObjective64 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have height:=window.height
 have ht:=window.lower
 have eq:(three f).card=count f.k 3:=rfl
 have ex:(nativeExceptionalTwoSites d.D).card=exceptionalCount f:=by
  rw[nativeExceptionalTwoSites_fibre,B6407H16Total.exceptional_eq_native d]
  rfl
 have cov:=square_odd54 d
 rw[ex,stable] at cov
 have en:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)≤255600:=by clear * - ev eq;omega
 have cash:(241132:ℤ)≤(selected60 f).card ∨
   (exceptionalCount f:ℤ)-den.natDegree≤(selected60 f).card:=by
  rw[selected60_card]
  clear * - cov;omega
 have bill:=row (exceptionalCount f) (selected60 f).card (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by rw[ex]) (by clear * - en;omega) (Int.natCast_nonneg _) cash
 have paid:SquarePure64.AffinePassFor f den.natDegree false:=
  SquarePure64.affinePass_of_common q hq (by clear * - ht;omega) (by clear * - upper;omega)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by clear * - plane ht;omega) (by clear * - en;omega)
   (by clear * - w;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by clear * - short ht;omega) en bill.1 (by linarith only[bill.2,Int.natCast_nonneg (tightMarked60 f).card])
 exact SquarePure64.payment_6430_of_surplus hq f window.lower (le_trans window.weightCap (by decide)) height
  den red cap (by omega) (by omega) S P Az native gap
  (SquarePure64.surplus_of_affine hq f window.lower height cap den red paid)
end
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end
end Batch68GroupOfSquarePayment6430
