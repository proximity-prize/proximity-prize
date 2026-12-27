import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option linter.all false
set_option Elab.async false
/-! An independent interpolation plan for the companion projection, case EF.
At each regular site we keep the exact mixed-height width for every ordinate. -/
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B71EF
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
private theorem sourcePrefix2665:affineMoments 1048575 2664 8163 2665 = ![3552445,6309142320,0,6615605753622840,13219634197176840030,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix10269:affineMoments 1048575 2664 8163 8163 = ![18201866,85613784278,0,89772451185365586,502083629463025933158,0,0,0]:=by
 apply extendPairReceipt 1048575 2664 8163 2665 2749 0 2664 0 2665 0 0 (by decide) _ _ sourcePrefix2665
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix10270:affineMoments 1048575 2664 8163 8164 = ![18204530,85635530510,0,89795253737037870,502269766692326787450,0,0,0]:=by
 rw[show (8164:ℕ)=8163+1 by decide,momentsNext,sourcePrefix10269]
 decide +kernel
theorem source_moments:affineMoments 1048575 2664 8163 10828 = ![21752978,117754307138,3152795604,123474193637698878,808581698288901092868,31390745187478497114,29936582014992,4200311499540]:=by
 apply extendPairReceipt 1048575 2664 8163 8164 1332 1 2664 2 2662 2 (-2) (by decide) _ _ sourcePrefix10270
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2664:affineMoments 1048575 2663 8159 2664 = ![3549780,6302042760,0,6608161336045620,13199802268751125950,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix10266:affineMoments 1048575 2663 8159 8160 = ![18188376,85518806388,0,89672859769644108,501342111923818889250,0,0,0]:=by
 apply extendPairReceipt 1048575 2663 8159 2664 2748 0 2663 0 2664 0 0 (by decide) _ _ cofactorPrefix2664
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix12962:affineMoments 1048575 2663 8159 10822 = ![21734160,117598105200,3149247156,123310404226488480,807131392288756190160,31340555141544069762,29888717002584,4194009456780]:=by
 apply extendPairReceipt 1048575 2663 8159 8160 1331 1 2662 2 2662 2 (-2) (by decide) _ _ cofactorPrefix10266
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2663 8159 10823 = ![21734160,117598105200,3149247156,123310404226488480,807131392288756190160,31340555141544069762,29888717002584,4194009456780]:=by
 rw[show (10823:ℕ)=10822+1 by decide,momentsNext,cofactorPrefix12962]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,822,10965048095,118,148,428337,8439984309,(if q=1 then 19402935252 else 34586965485),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 2679 18819 20216824395 214996186 q (703272428*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_2679_2664:rankKerD 2679 2664=12771524700∧localMoment 2679 2664=36260591009890:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2679_2663:rankKerD 2679 2663=12767934720∧localMoment 2679 2663=36244618205330:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2680_2664:rankKerD 2680 2664=12782256640∧localMoment 2680 2664=36298855287550:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2678_2663:rankKerD 2678 2663=12757210803∧localMoment 2678 2663=36206396831840:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6061_2664:rankKerD 3854 2664=29057098725∧localMoment 3854 2664=103796311732940:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3848_2663:rankKerD 3852 2663=29015000538∧localMoment 3852 2663=103596818661762:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2716_2664:rankKerD 2716 2664=13172155594∧localMoment 2716 2664=37695475347010:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2713_2663:rankKerD 2713 2663=13135717463∧localMoment 2713 2663=37561197163690:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B71EF
namespace ProximityPrize.SubmissionBinaryLower.B71EF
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
private theorem tail_col_sum:(∑ i∈Finset.range 1,((2664:ℤ)+3*i+1))=2665:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 1,((2664:ℤ)+3*i+1)*(2*(i:ℤ)+10827+5*i+1))=28856620:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows (Fin n) 2664 10827 T H (fun _=> 1)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 2664 10827 T H (fun _=> 1) (fun _=> 2)) ≤
   n*(5330*((T:ℤ)+1)+28856620*H):=by
 have single:
   (∑ i:Fin 1,(((testBox 2664 10827 T H i.val).card:ℤ)-(auxBox 2664 10827 T H 2 i.val).card)) ≤
    5330*((T:ℤ)+1)+28856620*H:=by
  have hsum:(∑ i∈Finset.range 1,((2664:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(10827+5*(i:ℤ)+1)*H)) =
    5330*((T:ℤ)+1)+28856620*H:=by
   have hsplit:(∑ i∈Finset.range 1,((2664:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(10827+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((2664:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((2664:ℤ)+3*i+1)*(2*(i:ℤ)+10827+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤10827+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2664:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 2664 10827 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((testBox 2664 10827 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 2664 10827 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((auxBox 2664 10827 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(2679*A+1175*(regular f).card+37*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 2679+(if i∈regular f then 1175 else 0)+(if i∈three f then 37 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1175 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (12842394679:ℤ)-2350*(n₀+n₁)+(-2276)*n₃-2348*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2664:ℤ)*(T+1)-q*(localMoment m 2664) -
  ((rankKerD (m-k) 2663:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2663))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=703160540*q
 (W+1)*((T+1)*21752978-q*117754307138-h*3152795604) -
  (T+1)*123474193637698878+q*808581698288901092868+h*31390745187478497114 -
  tau*((T+1)*3152795604-q*29936582014992-h*4200311499540)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=703160540*q
 (W-WF+2)*((T-H+1)*21734160-q*117598105200-h*3149247156) -
  (T-H+1)*123310404226488480+q*807131392288756190160+h*31340555141544069762 -
  tau*((T-H+1)*3149247156-q*29888717002584-h*4194009456780)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=703160540*q
 n₀*localCost q T H 2679 0 +
 n₁*localCost q T H 2679 1 +
 nₑ*localCost q T H 2680 2 +
 nᵣ*localCost q T H 3854 2 +
 n₃*localCost q T H 2716 3 +
 nᵣ*((feeRows 3854 2664 1175 8163)*((T:ℤ)+2664*H+1)-83849892925*q) +
 nₑ*(5330*((T:ℤ)+1)+28856620*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(8163+2664)+2664*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(8163+2664-5)+2663*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤520855) (ec:E+3*n₃≤272093)
  (tight42:1000*t+1317*(n₀+n₁)≤319150000+1145*n₃) (upper:t≤421126) (ht:tau≤t)
  (row:272034*1000000≤1000000*t+1970753*n₀+985132*n₁-984249*n₃-163073*tau):
  AffinePassH41 q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,B6402InterpolationPrice.regularCost,
    local_2679_2664.1,local_2679_2664.2,
    local_2679_2663.1,local_2679_2663.2,
    local_2680_2664.1,local_2680_2664.2,
    local_2678_2663.1,local_2678_2663.2,
    local_6061_2664.1,local_6061_2664.2,
    local_3848_2663.1,local_3848_2663.2,
    local_2716_2664.1,local_2716_2664.2,
    local_2713_2663.1,local_2713_2663.2] <;>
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
  ((2*(2679*1477060+1175*nr+37*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(2679*1477060+1175*nr+37*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*2679 else 0) +
    (if i∈regular f then 2*1175 else 0) +
    (if i∈three f then 2*37 else 0) +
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
 unfold weight;have hA:A=1477060:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1477060≤a)=>
  (by omega:2*(2679*1477060+1175*r+37*t+1*e)-1 <
   a*(2*2679)+r*(2*1175)+t*(2*37)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (2679+r+t+e) k 2664≤l+2*r):
  (2*2679:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2664*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem cleaned_weight_numeric (w wf nr nt ne:ℕ) (h1:wf≤5664000) (h2:ne+3*nt≤272093)
  (h3:w+2*1175*nr≤2*(2679*1477060+1175*nr+37*nt+1*ne)-1+2664*(wf-1048574)):
  w≤20216824395:=by
 omega
private theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5664000) (charge:(excTwo f).card+3*(three f).card≤272093)
  (wt:weightedSupportDegree Q wY+2*1175*(regular f).card≤weight f+2664*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤20216824395:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477060:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ hi charge wt
private theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤272093)
  (wt:weightedSupportDegree Q wY+2*1175*(regular f).card≤weight f+2664*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2664≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2350 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2679:ℤ)*((Az.card:ℤ)-(A:ℤ))≤214996186:=by
 classical
 have site (i:I):
   (5358:ℤ)+(if i∈three f then (74:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+2664*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1175 else 0) (if i∈three f then 37 else 0)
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
 have wI:(weightedSupportDegree Q wY:ℤ)+2350*((regular f).card:ℤ) ≤
   2*(2679*1477060+1175*((regular f).card:ℤ)+37*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+2664*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(2679*1477060+1175*(regular f).card+37*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(2679*1477060+1175*r+37*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(2679*1477060+1175*((regular f).card:ℤ)+37*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477060:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤80500:=by omega
 have hEC:((excTwo f).card:ℤ)≤272093:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(2679:ℤ)*((Az.card:ℤ)-(1477060:ℕ))≤(214996186:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 2679 0 +
   (count f.k 1:ℤ)*localCost q T H 2679 1 +
   (exceptionalCount f:ℤ)*localCost q T H 2680 2 +
   ((regular f).card:ℤ)*localCost q T H 3854 2 +
   (count f.k 3:ℤ)*localCost q T H 2716 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 2679 0 else 0) +
   (if i∈s1 then localCost q T H 2679 1 else 0) +
   (if i∈s2e then localCost q T H 2680 2 else 0) +
   (if i∈s2r then localCost q T H 3854 2 else 0) +
   (if i∈s3 then localCost q T H 2716 3 else 0):=by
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=3854∧missDepth f i=1175:=by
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
  primaryDepth f i≤6782:=by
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
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤703160540*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5664000):
  wf≤2*(2679*1477060+1175*r+37*t+1*e)-1:=by omega
private theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(8163+2664)+h*2664≤703160540*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(8163+2664-5)+h*2663≤703160540*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤6782):
  q*(2664+2*pd)≤703160540*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤6782):
  q*(2663+2*(pd-k))≤703160540*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤703160540*q+2664*H):d≤703272428*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem card_graded_congr {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem sum_test_card48 {n b:ℕ} (a:Fin n→ℕ) (s v J q T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (B6402RegularSystem.TightTests (a j) s v J q T)) =
  n*Fintype.card (B6402RegularSystem.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem payment_of_affine_H41 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5664000) (n3:(three f).card≤90698)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (pass:AffinePassH41 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=703160540*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤272093:=by
  have hc:=window.charge
  unfold B6407LabelAlphabet.charge at hc
  rw[excTwo_eq_exceptions]
  clear * - hc;omega
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1477060:=rfl
  rw[hA,h3,excTwo_card_eq];exact weight_affine (regular f).card _ _ _ _ part
 have roomS:1048575*(8163+2664)+2664*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477060:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(8163+2664-5)+2663*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(8163+2664)+h*2664≤T+1:=sr_bound_aux hq height hseed
 have cr:q*(8163+2664-5)+h*2663≤T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2664 q T 8163 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 2664 q T 8163 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 2664 q T 8163 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2663 q (T-H) 8159 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 2663 q (T-H) 8159 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 2663 q (T-H) 8159 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2664 q T 8163 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2663 q (T-H) 8159 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2664 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2663 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2664+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(2663+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 2664 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 2663 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2663 q (T-H) 8159 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*((feeRows 3854 2664 1175 8163)*((T:ℤ)+2664*H+1)-83849892925*q) +
    (exceptionalCount f:ℤ)*(5330*((T:ℤ)+1)+28856620*H)) <
   rectangleDimension 1048575 (weight f) 2664 q T 8163 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.TightTests 3854 2664 1175 8163 q (T+2664*H)):ℤ) =
   (feeRows 3854 2664 1175 8163:ℤ)*((T:ℤ)+2664*H+1)-83849892925*q:=by
  have hc:q*(8163+4*2664)≤T+2664*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=B6402RegularSystem.card_tight_tests 3854 2664 1175 8163 q (T+2664*H) (by decide) (by decide) hc
  have tm:B6402RegularSystem.tightRegJSum6 3854 2664 1175 8163=503099357550:=by decide
  rw[tm] at ct
  generalize Fintype.card (B6402RegularSystem.TightTests 3854 2664 1175 8163 q (T+2664*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[excTwo_card_eq])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2664 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.TightTests 3854 2664 1175 8163 q (T+2664*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2664 10827 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2663 q (T-H) 8159 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2664 q T 8163 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2663 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2664 10827 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 obtain ⟨e,emem,eonto⟩:=enum_finset (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2664 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.TightTests (primaryDepth f (r j)) 2664 1175 8163 q (T+2664*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2664 10827 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2663 q (T-mixed q f.F) 8159 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2664 q T 8163 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2663 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2664 10827 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.TightTests (primaryDepth f (r j)) 2664 1175 8163 q (T+2664*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.TightTests 3854 2664 1175 8163 q (T+2664*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2663 q (T-mixed q f.F) 8159 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2663 q (T-H) 8159 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1175:ℕ)=1175:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1175=missDepth f i)∨(∃ j,e j=i∧1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_cleared69
  (J:=8163) (JB:=10827) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1175 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1175) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤703272428*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤272093:=by
  rw[excTwo_eq_exceptions,h3]
  have he:count f.k 3=(B6407LabelAlphabet.forced f).card:=by unfold count B6407LabelAlphabet.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold B6407LabelAlphabet.charge at ch
  omega
 have qw:weightedSupportDegree Q wY≤20216824395:=cleaned_weight hi hcharge wt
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
    2*(2679:ℤ)*((Az z).card-(A:ℤ))≤214996186:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 2679 18819 (703272428*q) 20216824395 214996186
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
