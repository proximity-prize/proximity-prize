import ProximityPrize.SubmissionBinaryLower.TailCapture49
import ProximityPrize.SubmissionBinaryLower.BetaMarkedPayer70
import ProximityPrize.SubmissionBinaryLower.BetaTall52
import ProximityPrize.SubmissionBinaryLower.BetaLocal10bStep63

import ProximityPrize.SubmissionBinaryLower.BetaSteep69
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430



import ProximityPrize.SubmissionBinaryLower.LocalhighB128d
set_option linter.all false
set_option Elab.async false
section ProofsCrossExtra65
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B65CrossExtra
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
private theorem sourcePrefix2201:affineMoments 1048575 2200 14379 2201 = ![2423301,3554174800,0,3726817063822600,6150179859573245650,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix14385:affineMoments 1048575 2200 14379 14379 = ![29220990,225693620810,0,236656657192998350,2284292328078176512250,0,0,0]:=by
 apply extendPairReceipt 1048575 2200 14379 2201 6089 0 2200 0 2201 0 0 (by decide) _ _ sourcePrefix2201
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix14386:affineMoments 1048575 2200 14379 14380 = ![29223190,225725254610,0,236689827602414450,2284769285395170614150,0,0,0]:=by
 rw[show (14380:ℕ)=14379+1 by decide,momentsNext,sourcePrefix14385]
 decide +kernel
theorem source_moments:affineMoments 1048575 2200 14379 16580 = ![31643190,262298310910,1775876300,275039416562853250,2865022544530143607500,28824519472823488150,27489232914000,1953907596300]:=by
 apply extendPairReceipt 1048575 2200 14379 14380 1100 1 2200 2 2198 2 (-2) (by decide) _ _ sourcePrefix14386
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2200:affineMoments 1048575 2199 14375 2200 = ![2421100,3549332600,0,3721739656378700,6139009563196665650,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix14382:affineMoments 1048575 2199 14375 14376 = ![29202212,225497801344,0,236451325830479612,2281826887881986267594,0,0,0]:=by
 apply extendPairReceipt 1048575 2199 14375 2200 6088 0 2199 0 2200 0 0 (by decide) _ _ cofactorPrefix2200
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix16580:affineMoments 1048575 2199 14375 16574 = ![31620012,262027132644,1773456300,274755065853882312,2861220022594337723244,28776871875937643150,27443792576200,1950358263700]:=by
 apply extendPairReceipt 1048575 2199 14375 14376 1099 1 2198 2 2198 2 (-2) (by decide) _ _ cofactorPrefix14382
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2199 14375 16575 = ![31620012,262027132644,1773456300,274755065853882312,2861220022594337723244,28776871875937643150,27443792576200,1950358263700]:=by
 rw[show (16575:ℕ)=16574+1 by decide,momentsNext,cofactorPrefix16580]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1508,10891745645,146,91,428394,15479542611,(if q=1 then 26369191104 else 44999706870),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 4900 23179 24846803199 394774400 q (383421180*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_4900_2200:rankKerD 4900 2200=42756063750∧localMoment 4900 2200=173578118333550:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4899_2199:rankKerD 4899 2199=42721273750∧localMoment 4899 2199=173392301788950:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4900_2199:rankKerD 4900 2199=42740409950∧localMoment 4900 2199=173497902642750:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5300_2200:rankKerD 5300 2200=50766543950∧localMoment 5300 2200=219390562186750:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5298_2199:rankKerD 5298 2199=50705902549∧localMoment 5298 2199=219042479541752:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5820_2200:rankKerD 5823 2200=62302491976∧localMoment 5823 2200=290637235371998:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5818_2199:rankKerD 5821 2199=62232581969∧localMoment 5821 2199=290205603001070:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6100_2200:rankKerD 6100 2200=68899984350∧localMoment 6100 2200=333971065893150:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6097_2199:rankKerD 6097 2199=68800537547∧localMoment 6097 2199=333327133406358:=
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
private theorem tail_col_sum:(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1))=1040000:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)*(2*(i:ℤ)+16579+5*i+1))=18770226200:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows49 (Fin n) 2200 16579 T H (fun _=> 400)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Fin n) 2200 16579 T H (fun _=> 400) (fun _=> 2)) ≤
   n*(2080000*((T:ℤ)+1)+18770226200*H):=by
 have single:
   (∑ i:Fin 400,(((testBox49 2200 16579 T H i.val).card:ℤ)-(auxBox49 2200 16579 T H 2 i.val).card)) ≤
    2080000*((T:ℤ)+1)+18770226200*H:=by
  have hsum:(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(16579+5*(i:ℤ)+1)*H)) =
    2080000*((T:ℤ)+1)+18770226200*H:=by
   have hsplit:(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(16579+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)*(2*(i:ℤ)+16579+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤16579+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2200:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows49 (Fin n) 2200 16579 T H (fun _=> 400)):ℤ) =
   (n:ℤ)*(∑ i:Fin 400,((testBox49 2200 16579 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns49 (Fin n) 2200 16579 T H (fun _=> 400) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 400,((auxBox49 2200 16579 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(4900*A+923*(regular f).card+1200*(three f).card+400*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4900+(if i∈regular f then 923 else 0)+(if i∈three f then 1200 else 0)+(if i∈excTwo f then 400 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 923 else 0)+(if i∈excTwo f then 400 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (18346530591:ℤ)-1846*(n₀+n₁)+554*n₃-1046*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2200:ℤ)*(T+1)-q*(localMoment m 2200) -
  ((rankKerD (m-k) 2199:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2199))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=383328780*q
 (W+1)*((T+1)*31643190-q*262298310910-h*1775876300) -
  (T+1)*275039416562853250+q*2865022544530143607500+h*28824519472823488150 -
  tau*((T+1)*1775876300-q*27489232914000-h*1953907596300)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=383328780*q
 (W-WF+2)*((T-H+1)*31620012-q*262027132644-h*1773456300) -
  (T-H+1)*274755065853882312+q*2861220022594337723244+h*28776871875937643150 -
  tau*((T-H+1)*1773456300-q*27443792576200-h*1950358263700)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=383328780*q
 n₀*localCost q T H 4900 0 +
 n₁*localCost q T H 4900 1 +
 nₑ*localCost q T H 5300 2 +
 nᵣ*localCost q T H 5823 2 +
 n₃*localCost q T H 6100 3 +
 nᵣ*(feeRows 5823 2200 923 14379)*((T:ℤ)+2200*H+1) +
 nₑ*(2080000*((T:ℤ)+1)+18770226200*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(14379+2200)+2200*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(14379+2200-5)+2199*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤520855) (ec:E+3*n₃≤272093)
  (tight42:1000*t+1317*(n₀+n₁)≤319150000+1145*n₃) (upper:t≤421126) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<292888*1000000)
  (row:292153*1000000≤1000000*t+2418879*n₀+1209322*n₁-1118652*n₃-76475*tau+30003*E):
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
    local_4900_2200.1,local_4900_2200.2,
    local_4899_2199.1,local_4899_2199.2,
    local_4900_2199.1,local_4900_2199.2,
    local_5300_2200.1,local_5300_2200.2,
    local_5298_2199.1,local_5298_2199.2,
    local_5820_2200.1,local_5820_2200.2,
    local_5818_2199.1,local_5818_2199.2,
    local_6100_2200.1,local_6100_2200.2,
    local_6097_2199.1,local_6097_2199.2] <;>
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
  ((2*(4900*1477060+923*nr+1200*n₃+400*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(4900*1477060+923*nr+1200*n₃+400*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*4900 else 0) +
    (if i∈regular f then 2*923 else 0) +
    (if i∈three f then 2*1200 else 0) +
    (if i∈excTwo f then 2*400 else 0):=by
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
  (by omega:2*(4900*1477060+923*r+1200*t+400*e)-1 <
   a*(2*4900)+r*(2*923)+t*(2*1200)+e*(2*400)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (4900+r+t+e) k 2200≤l+2*r):
  (2*4900:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2200*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem cleaned_weight_numeric (w wf nr nt ne:ℕ) (h1:wf≤5664000) (h2:ne+3*nt≤272093)
  (h3:w+2*923*nr≤2*(4900*1477060+923*nr+1200*nt+400*ne)-1+2200*(wf-1048574)):
  w≤24846803199:=by
 have hw:wf-1048574≤4615426:=by omega
 have ha:w+2*923*nr+1≤2*(4900*1477060+923*nr+1200*nt+400*ne)+2200*(wf-1048574):=by
  have hn:1≤2*(4900*1477060+923*nr+1200*nt+400*ne):=by
   exact Nat.succ_le_of_lt (Nat.mul_pos (by decide) (by positivity))
  have h:=Nat.add_le_add_right h3 1
  rw[add_right_comm _ (2200*(wf-1048574)) 1,Nat.sub_add_cancel hn] at h
  exact h
 linarith only[hw,ha,h2]
private theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5664000) (charge:(excTwo f).card+3*(three f).card≤272093)
  (wt:weightedSupportDegree Q wY+2*923*(regular f).card≤weight f+2200*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤24846803199:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477060:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ hi charge wt
private theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤272093)
  (wt:weightedSupportDegree Q wY+2*923*(regular f).card≤weight f+2200*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2200≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 1846 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4900:ℤ)*((Az.card:ℤ)-(A:ℤ))≤394774400:=by
 classical
 have site (i:I):
   (9800:ℤ)+(if i∈three f then (2400:ℤ) else 0)+(if i∈excTwo f then (800:ℤ) else 0)+2200*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 923 else 0) (if i∈three f then 1200 else 0)
   (if i∈excTwo f then 400 else 0)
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
 have wI:(weightedSupportDegree Q wY:ℤ)+1846*((regular f).card:ℤ) ≤
   2*(4900*1477060+923*((regular f).card:ℤ)+1200*((three f).card:ℤ)+400*((excTwo f).card:ℤ))-1+2200*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(4900*1477060+923*(regular f).card+1200*(three f).card+400*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(4900*1477060+923*r+1200*t+400*e))) _ _ _
  have hW:(weight f:ℤ)=2*(4900*1477060+923*((regular f).card:ℤ)+1200*((three f).card:ℤ)+400*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477060:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤80500:=by omega
 have hEC:((excTwo f).card:ℤ)≤272093:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(4900:ℤ)*((Az.card:ℤ)-(1477060:ℕ))≤(394774400:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 4900 0 +
   (count f.k 1:ℤ)*localCost q T H 4900 1 +
   (exceptionalCount f:ℤ)*localCost q T H 5300 2 +
   ((regular f).card:ℤ)*localCost q T H 5823 2 +
   (count f.k 3:ℤ)*localCost q T H 6100 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 4900 0 else 0) +
   (if i∈s1 then localCost q T H 4900 1 else 0) +
   (if i∈s2e then localCost q T H 5300 2 else 0) +
   (if i∈s2r then localCost q T H 5823 2 else 0) +
   (if i∈s3 then localCost q T H 6100 3 else 0):=by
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=5823∧missDepth f i=923:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=400:=by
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
  primaryDepth f i≤9050:=by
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
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤383328780*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5664000):
  wf≤2*(4900*1477060+923*r+1200*t+400*e)-1:=by omega
private theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(14379+2200)+h*2200≤383328780*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(14379+2200-5)+h*2199≤383328780*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤9050):
  q*(2200+2*pd)≤383328780*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤9050):
  q*(2199+2*(pd-k))≤383328780*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤383328780*q+2200*H):d≤383421180*q:=by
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
 let T:=383328780*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤272093:=by
  have hc:=window.charge
  unfold B6407LabelAlphabet.charge at hc
  rw[excTwo_eq_exceptions]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1477060:=rfl
  rw[hA,h3,excTwo_card_eq];exact weight_affine (regular f).card _ _ _ _ part
 have roomS:1048575*(14379+2200)+2200*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477060:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(14379+2200-5)+2199*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(14379+2200)+h*2200≤T+1:=sr_bound_aux hq height hseed
 have cr:q*(14379+2200-5)+h*2199≤T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2200 q T 14379 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 2200 q T 14379 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 2200 q T 14379 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2199 q (T-H) 14375 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 2199 q (T-H) 14375 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 2199 q (T-H) 14375 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2200 q T 14379 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2199 q (T-H) 14375 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2200 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2199 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2200+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(2199+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 2200 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 2199 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2199 q (T-H) 14375 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 5823 2200 923 14379)*((T:ℤ)+2200*H+1) +
    (exceptionalCount f:ℤ)*(2080000*((T:ℤ)+1)+18770226200*H)) <
   rectangleDimension 1048575 (weight f) 2200 q T 14379 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.Tests 5823 2200 923 14379 (T+2200*H)):ℤ) =
   (feeRows 5823 2200 923 14379:ℤ)*((T:ℤ)+2200*H+1):=by
  rw[B6402RegularSystem.card_tests 5823 2200 923 14379 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[excTwo_card_eq])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2200 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 5823 2200 923 14379 (T+2200*H)) +
    Fintype.card (ExceptionalRows49 (Fin (excTwo f).card) 2200 16579 T H (fun _=> 400)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2199 q (T-H) 14375 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2200 q T 14379 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2199 q (T-H))) +
    Fintype.card (ExceptionalColumns49 (Fin (excTwo f).card) 2200 16579 T H (fun _=> 400) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 obtain ⟨e,emem,eonto⟩:=enum_finset (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2200 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2200 923 14379 (T+2200*H))) +
    Fintype.card (ExceptionalRows49 (Fin (excTwo f).card) 2200 16579 T H (fun _=> 400)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2199 q (T-mixed q f.F) 14375 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2200 q T 14379 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2199 q (T-H))) +
    Fintype.card (ExceptionalColumns49 (Fin (excTwo f).card) 2200 16579 T H (fun _=> 400) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2200 923 14379 (T+2200*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 5823 2200 923 14379 (T+2200*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2199 q (T-mixed q f.F) 14375 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2199 q (T-H) 14375 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(923:ℕ)=923:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧923=missDepth f i)∨(∃ j,e j=i∧400=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_cleared49
  (J:=14379) (JB:=16579) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 923 f.k (primaryDepth f) (missDepth f)
  (fun _=> 923) (fun _=> 400) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤383421180*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤272093:=by
  rw[excTwo_eq_exceptions,h3]
  have he:count f.k 3=(B6407LabelAlphabet.forced f).card:=by unfold count B6407LabelAlphabet.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold B6407LabelAlphabet.charge at ch
  omega
 have qw:weightedSupportDegree Q wY≤24846803199:=cleaned_weight hi hcharge wt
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
    2*(4900:ℤ)*((Az z).card-(A:ℤ))≤394774400:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 4900 23179 (383421180*q) 24846803199 394774400
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end ProximityPrize.SubmissionBinaryLower.B65CrossExtra
end ProofsCrossExtra65

section ProofsBetaClose62
set_option linter.all false
set_option Elab.async false
section UnitBetaJoint62
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open BetaKernel.NativeTypes B6444Field B6444Jet B6445Zero
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r}
theorem jointBound62 (F:NativeRootLevel data) (five:F.j=5) :
    3*(∑ i:I, sourceOrder data (nativeDomainEmbedding i)) ≤ (data.source.natDegree:ℤ)+4550:=by
 let u:=F.d0.map jK
 let v:=F.e0.map jK
 have un:u≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr F.d_nonzero
 have vn:v≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr F.e_nonzero
 have cop:IsCoprime u v:=F.reduced.map (Polynomial.mapRingHom jK)
 have sz:u.natDegree=v.natDegree+8192:=by
  have hh:=data.degree_d
  rw[F.numerator,F.denominator,five,natDegree_pow,natDegree_pow] at hh
  unfold u v
  rw[natDegree_map,natDegree_map]
  norm_num at hh
  omega
 obtain ⟨P,b,f,ju,ev,src⟩:=make_split60 _ u v (Ndom.map jK) un vn cop sz B6445Zero.split60
 have he:P.U=data.source.map jK:=by
  rw[src,data.source_form,F.denominator,F.numerator,five,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,←pow_mul,←pow_mul]
  rfl
 let A:Finset I:=Finset.univ.filter fun i=>0<sourceOrder data (nativeDomainEmbedding i)
 let R:=A.map nativeDomainEmbedding
 have joint:Joint P R:=by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hm:= (Finset.mem_filter.mp hi).2
  unfold sourceOrder at hm
  have hn:data.source.map jK≠0:=by rw[←he];exact f.un
  have hr: (data.source.map jK).eval (nativeDomainEmbedding i)=0:=
   (rootMultiplicity_pos hn).mp (by exact_mod_cast hm)
  have hw:(Ndom.map jK).eval (nativeDomainEmbedding i)=0:=by
   change (Ndom.map jK).eval (jK (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,show Ndom.eval _=0 from locator_root i,map_zero]
  have z:=hr
  rw[←he,src,eval_add,eval_mul,hw,zero_mul,zero_add,eval_pow] at z
  have j:u.eval (nativeDomainEmbedding i)=0:=by
   by_contra nz
   exact pow_ne_zero _ nz z
  rw[ju,he,ev]
  refine ⟨j,hr,?_⟩
  intro ve
  obtain ⟨a,b,eq⟩:=cop
  have h:=congrArg (Polynomial.eval (nativeDomainEmbedding i)) eq
  simp [eval_add,eval_mul,j,ve] at h
 have bd:=Narrow62.finish_joint62 _ f joint
 rw[he,natDegree_map,show R.card=A.card from Finset.card_map _] at bd
 have sub:(∑ i:I,sourceOrder data (nativeDomainEmbedding i))≤(A.card:ℤ):=by
  have sep:(data.source.map jK).Separable:=
   (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
  calc
   _ ≤ ∑ i:I,if 0<sourceOrder data (nativeDomainEmbedding i) then (1:ℤ) else 0:=by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with ht
    ·unfold sourceOrder
     exact_mod_cast rootMultiplicity_le_one_of_separable sep (nativeDomainEmbedding i)
    exact le_of_not_gt ht
   _ = _:=by rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaJoint62

section UnitBetaResult60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem pay1 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:3≤l∧l≤4) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid corrected65 3999910 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert0 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407ExteriorHasse
namespace Jet60
variable {x:L} {A T V W J:G} {a H ρ τ y θ γ u i m:ℤ} {k l:ℕ}
set_option maxHeartbeats 1950000
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open B6407HighThreeProfile B6407ScaledShearPullback
open BetaKernel.NativeTypes B6407NativePlace.Jet60
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
set_option linter.unusedSectionVars false
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r} {g:Fld}
section
def level (F:NativeRootLevel data) (D₁:Lab data g):ℕ:=if 2≤F.j then D₁.j else 5
noncomputable def amount (F:NativeRootLevel data) (D₁:Lab data g) (x:L):ℤ:=
 if level F D₁≤4 ∨ D₁.j≤1 then D₁.fee x else 0
theorem ofSite {F:NativeRootLevel data} {D₁:Lab data g} {x:L}
 {k:ℕ} {a H ρ τ y t i m:ℤ}
 (B:Site k (level F D₁) a H ρ τ y t (D₁.fee x) i m):
 Site k (level F D₁) a H ρ τ y t (amount F D₁ x) i m:=by
 unfold amount
 split_ifs with hh
 ·exact B
 have h : ¬level F D₁≤4 := fun u => hh (Or.inl u)
 exact ⟨B.kind,B.ha,B.ht,B.intt,B.nn,B.mn,B.one,B.two,B.node,B.low,B.mid,B.z,B.o,B.d,
  B.tri,B.out,(fun ek=>by
   obtain ⟨a1,a2,a3,a4,a5,_⟩:=B.extra ek
   exact ⟨a1,a2,a3,a4,a5,fun eq=>False.elim (h (by omega))⟩),
  fun e=>False.elim (h e),B.hit,by omega,by omega,fun e=>False.elim (h e),B.ext62,by omega,B.fresh1,by omega,B.node63,by omega,fun e=>False.elim (h e)⟩
theorem label (F:NativeRootLevel data) (D₁:Lab data g)
 (h:level F D₁≤4):2≤F.j∧level F D₁=D₁.j:=by
 unfold level at *
 split_ifs at *<;>omega
theorem po_node (P:Fld[X]) (i:I):
 po P (nativeDomainEmbedding i)=(P.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 unfold po
 rw[show nativeDomainEmbedding i=jK (BinaryIRSProfile.domain i) from rfl,
  ←eq_rootMultiplicity_map (jK).injective]
theorem grid (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0) (x:L) (h:level F D₁≤4):
 Floor60 (level F D₁) (zz (leadingOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x))
 (tt (po q x) (tauOrder data x) (sourceOrder data x)) (D₁.fee x):=by
 obtain ⟨hf,e⟩:=label F D₁ h
 rw[e]
 exact lower F hf c qn D₁ x
theorem feeSum (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0):
 (∑ x∈betaPlaceSet data,amount F D₁ x)≤0:=by
 by_cases h:level F D₁≤4 ∨ D₁.j≤1
 ·simp only[amount,ite_eq_left h]
  apply D₁.sum
  intro x hx
  have miss (f:L[X]) (cover:f.roots.toFinset⊆betaPlaceSet data):
    f.rootMultiplicity x=0:=by
   rw[←count_roots]
   exact Multiset.count_eq_zero.mpr (fun i=>hx (cover (Multiset.mem_toFinset.mpr i)))
  have empty:tauOrder data x=0:=by
   have no:¬0<tauOrder data x:=fun hp=>hx (by
    have u:=(mem_betaRoots data x).mpr hp
    simp only[betaPlaceSet,Finset.mem_union];tauto)
   have nn:0≤tauOrder data x:=Int.natCast_nonneg _
   omega
  rcases h with h|h
  ·have f:=grid F D₁ c qn x h
   rw[empty] at f
   unfold zz tt po leadingOrder sourceOrder ROrder ord at f
   rw[miss,miss,miss,miss,miss] at f
   ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
    exact f.miss
   all_goals intro y hy;clear * - hy;simp only[betaPlaceSet,Finset.mem_union];tauto
  have f:=early_lower68 c qn D₁ x
  rw[empty] at f
  unfold zz tt po leadingOrder sourceOrder ROrder ord at f
  rw[miss,miss,miss,miss,miss] at f
  ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
   rcases (by omega:D₁.j=0∨D₁.j=1) with e|e
   ·simpa using f.first e
   ·simpa using f.second e
  all_goals intro y hy;clear * - hy;simp only[betaPlaceSet,Finset.mem_union];tauto
 simp[amount,h]
end
section
structure Marks (F:NativeRootLevel data) (J J₄:Finset I):Prop where
 cap:∀ i,D.k i≤3
 prim:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
 hit:∀ i,((D.k i=1∧2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)) ∨
   (D.k i=2∧1≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))) →
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) →
    (if F.j≤2 then 16 else 32)≤ q.rootMultiplicity (BinaryIRSProfile.domain i)→i∈J
 hit₄:∀ i,D.k i=1→2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)→
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)→
    (if F.j≤2 then 16 else 32)≤ q.rootMultiplicity (BinaryIRSProfile.domain i)→
    (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0→i∈J₄
def mark (J:Finset I) (i:I):ℤ:=if i∈J then 1 else 0
def sample (F:NativeRootLevel data) (D₁:Lab data g) (x:L) (k:ℕ) (a b:ℤ):Prop:=
 Site k (level F D₁) (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x)
  (sourceOrder data x) (tt (po q x) (tauOrder data x) (sourceOrder data x)) (amount F D₁ x) a b
theorem atNode (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (i:I):
 sample F D₁ (nativeDomainEmbedding i) (D.k i) (mark J i) (mark J₄ i):=by
 obtain ⟨liftY,_,_,_,row,hH3,hpole3,_⟩:=
  native_beta_node_orders_k3 data i ((M.cap i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
 have pos (hk:D.k i=3):nodeLeading D i=1∧0<nodeROrder data i:=
  native_positive_at_three data G i hk (M.prim i)
 obtain ⟨hL,h0,h3,_⟩:=local_node_lower row (M.cap i) pos hH3 hpole3
 have one:=data.k1_lower42 i liftY G.middle row
 have enter (ha:1≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ))
   (hh:1≤ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom))
   (ht:4≤(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)):
   (if F.j≤2 then 16 else 32)≤q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have sy:=row.source_order
  have wr:=row.wronskian_order
  split_ifs with sm
  ·clear * - ha hh ht sy wr;split_ifs at sy<;>omega
  have div:=(high_order42 F sm).trans (F.order_divides (nativeDomainEmbedding i))
  rw[node_tau_mapped] at div
  unfold nodeTau at div
  clear * - ha hh ht sy wr div;split_ifs at sy<;>omega
 have check (ht:0<tauOrder data (nativeDomainEmbedding i)):
   po Ndom (nativeDomainEmbedding i)=sourceOrder data (nativeDomainEmbedding i):=by
  rw[po_node,node_source_mapped,(locator_simple44 i).2,Nat.cast_one]
  rw[node_tau_mapped] at ht
  exact (row.source_order.trans (ite_eq_left ht)).symm
 have R:=fun h=>ready c G.qNonzero (nativeDomainEmbedding i) h (check h)
 have fl:=grid F D₁ c G.qNonzero (nativeDomainEmbedding i)
 unfold sample
 apply ofSite
 simp only[node_leading_mapped,node_rOrder_mapped,node_tau_mapped,node_source_mapped,po_node] at R fl ⊢
 rw[node_middle_mapped D G.middle]
 refine makeNode row (M.cap i) hL h0 h3 (fun hk=>(pos hk).1) hH3 one (node64 G i liftY row) D₁
  (fun h=>(label F D₁ h).2) R fl (by unfold mark;split_ifs<;>decide)
  (by unfold mark;split_ifs<;>decide) ?_ ?_ ?_ ?_
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inl ⟨hk,by clear * - ha;omega⟩) (middle_mult44 i G.middle hh)
   (enter (by omega) hh ht)
  simp[mark,v]
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inr ⟨hk,by clear * - ha;omega⟩) (middle_mult44 i G.middle hh)
   (enter ha hh (by omega))
  simp[mark,v]
 ·intro hk ha hh ht hu
  have v:=M.hit₄ i hk (by clear * - ha;omega) (middle_mult44 i G.middle hh)
   (enter (by omega) hh ht) (u0 i hu)
  simp[mark,v]
 ·intro hk ha hh hu
  exact k2top i hk (M.prim i) (by clear * - ha;omega) (middle_mult44 i G.middle hh) (u0 i hu)
theorem outside (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) (x:L) (out:Outside x):
 sample F D₁ x 4 0 0:=by
 obtain ⟨liftY,_,row,hpole⟩:=
  native_beta_exterior_orders_and_poles data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x out
 have hpole':tauOrder data x=0→ROrder data x<0 →
   BetaExteriorPoleClass (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) (sourceOrder data x):=by
  intro ht hr
  have ht0:(data.d.map jK).rootMultiplicity x=0:=by
   unfold tauOrder at ht;exact_mod_cast ht
  exact hpole ht0 hr
 obtain ⟨hD,ho,he⟩:=local_exterior_lower row hpole'
 have check (ht:0<tauOrder data x):po Ndom x=sourceOrder data x:=by
  rw[po,Polynomial.rootMultiplicity_eq_zero (map_locator_at x out),Nat.cast_zero]
  exact (row.source_unit_at_denominator_root ht).symm
 unfold sample
 apply ofSite
 rw[exterior_middle_eq D G.middle x out]
 exact makeOutside row hpole' (native62 G x liftY row) hD ho (fun i j k=>(he i j k).1) (exterior64 G x liftY row) D₁ (fun h=>(label F D₁ h).2)
  (fun h=>ready c G.qNonzero x h (check h)) (grid F D₁ c G.qNonzero x)
end
section
theorem sum_node (D:KerD45Data) (cap:∀ i,D.k i≤3) (w:Rate):
 (∑ i:I,w.node (D.k i))=w.z*D.n0+w.o*D.n1-w.v*D.n3:=by
 have hterm (i:I):w.node (D.k i) =
   (if D.k i=0 then w.z else 0)+(if D.k i=1 then w.o else 0)-
   (if 3≤D.k i then w.v else 0):=by
  have hi:=cap i
  simp only[Rate.node,show D.k i=3↔3≤D.k i by omega]
 have hc0:(Finset.univ.filter fun i:I=> D.k i=0).card=D.n0:=by
  unfold KerD45Data.n0;congr 1
 have hc1:(Finset.univ.filter fun i:I=> D.k i=1).card=D.n1:=by
  unfold KerD45Data.n1;congr 1
 have hc3:(Finset.univ.filter fun i:I=> 3≤ D.k i).card=D.n3:=by
  unfold KerD45Data.n3;congr 1
 simp_rw[hterm]
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,
  ←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,hc0,hc1,hc3]
 simp only[nsmul_eq_mul]
 ring
theorem sum_pen (D:KerD45Data) (w:Rate):
 (∑ i:I,w.pen (D.k i) (leadingOrder D (nativeDomainEmbedding i)))=
  w.e*(nativeExceptionalTwoSites D).card:=by
 have pt (i:I):w.pen (D.k i) (leadingOrder D (nativeDomainEmbedding i))=
   if D.k i=2∧(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then w.e else 0:=by
  rw[node_leading_mapped]
  have mult:=rootMultiplicity_pos (x:=BinaryIRSProfile.domain i) D.g2_ne_zero
  unfold Rate.pen nodeLeading
  simp only[Polynomial.IsRoot] at mult
  have cond:1≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ) ↔
    (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
   refine Iff.trans ?_ mult
   clear * - mult;omega
  simp only[cond]
 simp only[pt,←Finset.sum_filter,nativeExceptionalTwoSites,Finset.sum_const,nsmul_eq_mul]
 ring
theorem sum_mark (J:Finset I):(∑ i:I,mark J i)=(J.card:ℤ):=by
 simp[mark,←Finset.sum_filter]
theorem aggregate (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0):
 Total F.order (level F D₁) (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=betaPlaceSet_sums data
 let s:=betaPlaceSet data
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 refine ⟨(D.gj 2).natDegree,spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,max 0 (tauOrder data x-(F.order:ℤ)),∑ x∈s,amount F D₁ x,
  ⟨middle_sum40 data G M.cap,(beta_scalar_U_bound data G p0 m21).1,hsy,he,derivative_excess_int F,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,beta_infinity48 data G⟩,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (max 0 (tauOrder data x-(F.order:ℤ))) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map nativeDomainEmbedding
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (nativeDomainEmbedding i)%2)+w.pen (D.k i) (leadingOrder D (nativeDomainEmbedding i))≤
   cost (nativeDomainEmbedding i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
  test (atNode F D₁ c G M i) (F.order_divides _)
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)≤cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have h:=test (outside F D₁ c G x hout) (F.order_divides x)
  simpa [Rate.pen,Rate.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(nativeExceptionalTwoSites D).card≤
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[←hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[←Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact all
theorem data68 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0) (x:L)
 (m:0<tauOrder data x → po Ndom x=sourceOrder data x) :
 EarlyInfo68 D₁.j (leadingOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x)
   (tt (po q x) (tauOrder data x) (sourceOrder data x)) (amount F D₁ x) := by
 have eq (e:D₁.j≤1) : amount F D₁ x=D₁.fee x := by
  exact if_pos (Or.inr e)
 have f:=early_lower68 c qn D₁ x
 refine ⟨⟨?_,f.firstEven,?_,f.secondEven⟩,?_⟩
 · intro h; rw[eq (by omega)]; exact f.first h
 · intro h; rw[eq (by omega)]; exact f.second h
 intro hr
 have r:=ready c qn x hr.1 (m hr.1)
 have b:=r.early68 D₁ (Int.natCast_nonneg _) hr
 refine ⟨b.parity,?_,?_,b.shifted⟩
 · intro h; rw[eq (by omega)]; exact b.first h
 · intro h; rw[eq (by omega)]; exact b.second h

def CheckTape72 (p:Mix) (r:Rate) (h:ℤ) (l j:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ →
 Pole72 a H ρ τ → EarlyInfo68 j a ρ τ y t φ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (excess65 h τ) φ+r.node k+(r.i*i+r.m*m)

def TotalTape72 (h:ℤ) (l j:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B ∧
  ∀ (p:Mix) (r:Rate),CheckTape72 p r h l j→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m

theorem aggregate65 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0):
 TotalTape72 F.order (level F D₁) D₁.j (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=betaPlaceSet_sums data
 let s:=betaPlaceSet data
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 refine ⟨(D.gj 2).natDegree,spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,excess65 F.order (tauOrder data x),∑ x∈s,amount F D₁ x,
  ⟨middle_sum40 data G M.cap,(beta_scalar_U_bound data G p0 m21).1,hsy,he,derivative_excess65 F s,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,beta_infinity48 data G⟩,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (excess65 F.order (tauOrder data x)) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map nativeDomainEmbedding
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (nativeDomainEmbedding i)%2)+w.pen (D.k i) (leadingOrder D (nativeDomainEmbedding i))≤
   cost (nativeDomainEmbedding i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
  test (atNode F D₁ c G M i) (F.order_divides _) (by
   obtain ⟨_,_,_,_,_,_,_,h⟩:=native_beta_node_orders_k3 data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[node_leading_mapped,node_rOrder_mapped,node_tau_mapped,node_middle_mapped D G.middle]
   exact h) (data68 F D₁ c G.qNonzero _ (by
    intro ht
    have site:=atNode F D₁ c G M i
    unfold sample at site
    have hy:=site.node (M.cap i)
    rw[po_node,(locator_simple44 i).2,Nat.cast_one]
    exact (hy.trans (if_pos ht)).symm))
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)≤cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain ⟨_,_,_,_,raw72⟩:=native_beta_exterior_orders_and_pole_bounds data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x hout
  have pole:Pole72 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x):=by
   rw[exterior_middle_eq D G.middle x hout]
   exact raw72
  have site:=outside F D₁ c G x hout
  have h:=test site (F.order_divides x) pole (data68 F D₁ c G.qNonzero x (by
   intro ht
   rw[po,Polynomial.rootMultiplicity_eq_zero (map_locator_at x hout),Nat.cast_zero]
   unfold sample at site
   exact ((site.out rfl).2.1 ht).symm))
  simpa [Rate.pen,Rate.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(nativeExceptionalTwoSites D).card≤
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[←hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[←Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact all
theorem payJoint15 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) (five:F.j=5) (three:level F D₁=3):
 Rate.paid steep69 4089580 (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=betaPlaceSet_sums data
 let s:=betaPlaceSet data
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 have bnd:Bounds (betaWeight D) (D.gj 2).natDegree (spatialDegree data.R)
  (∑ x∈s,middleOrder D x) (∑ x∈s,sourceOrder data x) data.source.natDegree data.e.natDegree
  (∑ x∈s,max 0 (tauOrder data x-(F.order:ℤ))) (∑ x∈s,amount F D₁ x):=
  ⟨middle_sum40 data G M.cap,(beta_scalar_U_bound data G p0 m21).1,hsy,he,derivative_excess_int F,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,beta_infinity48 data G⟩
 have levelEq:(F.order:ℤ)=32:=by rw[NativeRootLevel.order,five];rfl
 let b:=mix15
 let w:=steep69
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (max 0 (tauOrder data x-(F.order:ℤ))) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map nativeDomainEmbedding
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (nativeDomainEmbedding i)%2)+w.pen (D.k i) (leadingOrder D (nativeDomainEmbedding i))≤
   cost (nativeDomainEmbedding i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i)+1243300*sourceOrder data (nativeDomainEmbedding i):=
  node15 (atNode F D₁ c G M i) (M.cap i) levelEq (F.order_divides _) three (by
   obtain ⟨_,_,_,_,_,_,_,h⟩:=native_beta_node_orders_k3 data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[node_leading_mapped,node_rOrder_mapped,node_tau_mapped,node_middle_mapped D G.middle]
   exact h)
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)≤cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain ⟨_,_,_,_,raw72⟩:=native_beta_exterior_orders_and_pole_bounds data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x hout
  have pole:Pole72 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x):=by
   rw[exterior_middle_eq D G.middle x hout]
   exact raw72
  exact outside15 (outside F D₁ c G x hout) levelEq (F.order_divides x) three pole
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 have hyMark:(∑ i:I,1243300*sourceOrder data (nativeDomainEmbedding i))=
   1243300*∑ i:I,sourceOrder data (nativeDomainEmbedding i):=by rw[Finset.mul_sum]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(nativeExceptionalTwoSites D).card≤
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card)+
     1243300*(∑ i:I,sourceOrder data (nativeDomainEmbedding i)):=by
  rw[←hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   Finset.sum_add_distrib,hp,hyMark,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[←Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact cost15 bnd (jointBound62 F five) all
end
section
section
def other (D:KerD45Data):Prop:=
 282677*1000000≤1000000*betaWeight D+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)
private theorem tall_order64 (F:NativeRootLevel data) (h:6≤F.j):(64:ℤ)∣(F.order:ℤ):=by
 have hh:64∣F.order:=by unfold NativeRootLevel.order;exact pow_dvd_pow 2 h
 exact_mod_cast hh
theorem choose (F:NativeRootLevel data) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) (no:¬other D):
 (F.j≤2 ∧ (Rate.paid corrected65 3999910
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (nativeExceptionalTwoSites D).card J.card J₄.card ∨
   Rate.paid marked70 4300310
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (nativeExceptionalTwoSites D).card J.card J₄.card)) ∨
 (¬F.j≤2 ∧ (Rate.paid tall 4071230
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (nativeExceptionalTwoSites D).card J.card J₄.card ∨
   Rate.paid steep69 4089580
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (nativeExceptionalTwoSites D).card J.card J₄.card)):=by
 obtain ⟨g,c,_⟩:=data.rootK_form
 obtain ⟨T⟩:=tower (alpha data) (temp data g)
 obtain ⟨A₁,R₁,H₁,Y₁,s₁,U₁,C₁,B₁,b₁,strong⟩:=aggregate65 F T c G M p0 m21
 have invoice₁:∀ (p:Mix) (r:Rate),Check65 p r F.order (level F T)→
    r.total (p.eval (8*A₁+20*R₁-8*(262144+U₁)) H₁ A₁ Y₁ (262144+U₁) C₁ B₁) D.n0 D.n1 D.n3
     (denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card J.card J₄.card:=
   fun p r h=>strong p r (fun x dv _ _=>h x dv)
 by_cases sm:F.j≤1
 ·left
  have h:(F.order:ℤ)=1∨(F.order:ℤ)=2:=by
   unfold NativeRootLevel.order
   interval_cases F.j<;>decide
  refine ⟨by omega,?_⟩
  left
  exact payEarly68 b₁ (fun p r g=>strong p r (fun x dv pole i=>g x dv pole.1 i)) h (by simp only[level,ite_eq_right (by omega:¬2≤F.j)])
 have cap:level F T≤4:=by rw[level,ite_eq_left (by omega:2≤F.j)];exact T.cap
 by_cases four:F.j=2
 ·left
  have h:(F.order:ℤ)=4:=by rw[NativeRootLevel.order,four];rfl
  refine ⟨by omega,?_⟩
  by_cases active:level F T≤2
  ·right
   rcases b₁.alt with h0|h1
   ·by_cases ll:level F T=0
    ·exact pay9a b₁ invoice₁ h ll h0
    exact pay9b b₁ invoice₁ h (by omega) h0
   by_cases ll:level F T=0
   ·exact pay10 b₁ invoice₁ h ll h1
   exact pay10b b₁ invoice₁ h (by omega) h1
  left
  rcases b₁.alt with h0|h1
  ·exact pay0 b₁ invoice₁ h (by omega) h0
  exact pay1 b₁ invoice₁ h (by omega) h1
 have notSmall:¬F.j≤2:=by omega
 right
 refine ⟨notSmall,?_⟩
 obtain ⟨A,R,H,Y₀,s,U,C₀,B,b,invoice⟩:=aggregate F T c G M p0 m21
 have div8:(8:ℤ)∣(F.order:ℤ):=by
  have dd:8∣F.order:=by unfold NativeRootLevel.order;exact pow_dvd_pow 2 (by omega:3≤F.j)
  exact_mod_cast dd
 by_cases z:level F T=0
 ·left;exact payu0x8hi b invoice div8 z
 by_cases one:level F T=1
 ·left;exact payu1x8hi b invoice div8 one
 by_cases two:level F T=2
 ·left;exact payu2x8hi b invoice div8 two
 by_cases eight:F.j=3
 ·have h:(F.order:ℤ)=8:=by rw[NativeRootLevel.order,eight];rfl
  left;exact payhigh8L34 b invoice h (by omega)
 by_cases lev:F.j=4
 ·have h:(F.order:ℤ)=16:=by rw[NativeRootLevel.order,lev];rfl
  left;exact payhigh16L34 b invoice h (by omega)
 by_cases u:level F T=3
 ·by_cases five:F.j=5
  ·right;exact payJoint15 F T c G M p0 m21 five u
  right;exact payu3x64hi b₁ (fun p r h=>strong p r (fun x dv pole _=>h x dv pole)) (tall_order64 F (by omega)) u
 have fourL:level F T=4:=by omega
 by_cases five:F.j=5
 ·have h:(F.order:ℤ)=32:=by rw[NativeRootLevel.order,five];rfl
  left;exact payhigh32L4 b₁ (fun p r h=>strong p r (fun x dv pole _=>h x dv pole)) h fourL
 right;exact payUniform65 b₁ (fun p r h=>strong p r (fun x dv pole _=>h x dv pole)) (tall_order64 F (by omega)) fourL
end
end
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaResult60

section UnitBetaClose62
section
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open P64LineOrder B6402HardFactor B6402MixedDegree B6407Table4Common B6407NativePlace
open B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback
open B6401FactorBound (G_val)
open B6407MixedTotal (three)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open BetaKernel.NativeTypes
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem reduced_den_le_weight {u₀ u₁:I→Fld} {q:ℕ}
  (f:Model u₀ u₁ q) (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den):
  (den.natDegree:ℤ)≤(f.WF:ℤ)-5242874:=by
 have part:=factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red
 have w:=part.2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 omega
/-  We only request the credit on the sites that use a high multiplicity of Q.
The degree budget then fits inside the fixed cap selected before specialization. -/
private theorem limit60 {D:KerD45Data} {p Q r:Fld[X]}
  (G:PlaceInputs D p Q r) (T:Finset I) (wf:D.W_F≤5634299+T.card)
  (ht:∀ i∈T,1≤Q.rootMultiplicity (BinaryIRSProfile.domain i))
  (J:Finset I) (sep:Disjoint J T) (b:ℕ)
  (many:∀ i∈J,b≤Q.rootMultiplicity (BinaryIRSProfile.domain i)):J.card*b≤1440000:=by
 have limits:=sum_multiplicities_le_degree Q ((J∪T).map BinaryIRSProfile.domain)
 rw[Finset.sum_map,Finset.sum_union sep] at limits
 have low:=Finset.sum_le_sum (s:=J) (fun i hi=>many i hi)
 have high:=Finset.sum_le_sum (s:=T) (fun i hi=>ht i hi)
 rw[Finset.sum_const,nsmul_eq_mul] at low high
 have points:=le_trans (Nat.add_le_add low high) limits
 simp only[Nat.cast_id,mul_one] at points
 have qdeg:2*Q.natDegree≤(D.gj 2).natDegree+(D.gj 1).natDegree:=by
  rw[← natDegree_pow,G.qSquare]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have f2:=D.natDegree_gj_le 2
 have f1:=D.natDegree_gj_le 1
 change (D.gj 2).natDegree≤ D.W_F+1-5242875 at f2
 change (D.gj 1).natDegree≤ D.W_F+1-3145725 at f1
 omega
private def shared70:J60.Rate:=⟨9056000,4527000,4506000,445000,233600,0,708000⟩
private def shared65:J60.Rate:=⟨6401377,3077416,4361081,972057,63884,243573,196044⟩
private theorem route72 {w n₀ n₁ n₃ tau E f r:ℤ}
 (hn:0≤n₀) (hm:0≤n₁) (cap:n₃≤90698) (he:0≤E) (hf:0≤f) (hr:0≤r)
 (paid:J60.Rate.paid J60.tall 4071230 w n₀ n₁ n₃ tau E f r ∨
       J60.Rate.paid J60.steep69 4089580 w n₀ n₁ n₃ tau E f r):
 (tau≤260000 ∧ J60.Rate.paid J60.tall 4071230 w n₀ n₁ n₃ tau E f r) ∨
 J60.Rate.paid J60.steep69 4089580 w n₀ n₁ n₃ tau E f r:=by
 rcases paid with h|h
 ·by_cases small:tau≤260000
  ·exact Or.inl ⟨small,h⟩
  right
  simp only[J60.Rate.paid,J60.tall,J60.steep69] at h ⊢
  omega
 ·exact Or.inr h
theorem beta_direct_close_6430 {u₀ u₁:I→Fld} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5664000) (height:mixed q f.F≤42*q)
  (cap: ∀ i,f.k i≤3)
  (sh69:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)≤315050000+1210*count f.k 3)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (middle38:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤319150000+1145*count f.k 3)
  (ev38:exceptionalCount f+3*(three f).card≤272094)
  (deriv:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<330350001+1053*count f.k 3)
  (h01:count f.k 0+count f.k 1≤260427)
  (hEn3:exceptionalCount f+(three f).card≤272094)
  (hn3:(three f).card≤90698)
  (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (S:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  {z:Fld} (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) (p0:s.P0=0) (m21:s.M21≠0)
  {p Q r:Fld[X]} (data:NativeFlatBetaData s p Q r) (G:PlaceInputs d.D p Q r)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree) (no:¬J60.other d.D):
  FamilyPayment u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 have capD: ∀ i,d.D.k i≤3:=fun i=> d.orders.symm ▸ cap i
 have sc:=same_counts d cap
 have hwt:betaWeight d.D=(f.WF:ℤ)-5242874:=by
  unfold betaWeight;rw[d.weight]
 have hn0_eq:(d.D.n0:ℤ)=(count f.k 0:ℤ):=by exact_mod_cast sc.1
 have hn1_eq:(d.D.n1:ℤ)=(count f.k 1:ℤ):=by exact_mod_cast sc.2.1
 have hn3_eq:(d.D.n3:ℤ)=(count f.k 3:ℤ):=by exact_mod_cast sc.2.2.2
 have htau_le:(den.natDegree:ℤ)≤(f.WF:ℤ)-5242874:=reduced_den_le_weight f den red
 have hthree_eq:(three f).card=count f.k 3:=rfl
 obtain ⟨F⟩:=native_root_level_exists data
 let threshold:=if F.j≤2 then 16 else 32
 let chosen (U:Finset I):Finset I:=U.filter (fun i=>threshold≤Q.rootMultiplicity (BinaryIRSProfile.domain i))
 let J:=chosen (eligible46 f)
 let J₄:=chosen (tightOnes54 f)
 have threeQ (i:I) (hi:i∈three f):1≤Q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have k:d.D.k i=3:=by rw[d.orders];exact (Finset.mem_filter.mp hi).2
  obtain ⟨_,_,_,_,row,high,_,_⟩:=native_beta_node_orders_k3 data i ((capD i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
  have y:=row.source_order
  have h:=high k
  have w:=row.wronskian_order
  clear * - y h w;split_ifs at y<;>omega
 have w:d.D.W_F≤5634299+(three f).card:=by
  rw[d.weight,hthree_eq]
  have u:=hn3;rw[hthree_eq] at u;clear * - deriv u;omega
 have budget (U:Finset I) (subU:U⊆eligible46 f):
   (chosen U).card≤(if F.j≤2 then 2 else 1)*min 45000 U.card:=by
  have sub:(chosen U).card≤U.card:=Finset.card_le_card (Finset.filter_subset _ _)
  have sep:Disjoint (chosen U) (three f):=by
   refine Finset.disjoint_left.mpr ?_
   intro i hi ht
   have k:f.k i=3:=(Finset.mem_filter.mp ht).2
   rcases Finset.mem_union.mp (subU (Finset.mem_filter.mp hi).1) with a|a
   ·exact (by decide:(2:ℕ)≠3) ((mem_thinTwos46.mp a).1.symm.trans k)
   exact (by decide:(1:ℕ)≠3) ((mem_shallowOnes.mp a).1.symm.trans k)
  have few:=limit60 G (three f) w threeQ (chosen U) sep threshold (fun i h=>(Finset.mem_filter.mp h).2)
  unfold threshold at few
  clear * - few sub;split_ifs at *<;>omega
 have b1:J.card≤(if F.j≤2 then 2 else 1)*(selected46 f).card:=by
  rw[selected46_card];exact budget _ (Finset.Subset.refl _)
 have b2:J₄.card≤(if F.j≤2 then 2 else 1)*(tightMarked54 f).card:=
  (budget (tightOnes54 f) (fun _ h=>Finset.mem_union_right _ (Finset.mem_filter.mp h).1)).trans
   (Nat.mul_le_mul_left _ tightMarked54_bound)
 have M:J60.Marks F J J₄:=by
  refine ⟨capD,d.primitiveFibre,?_,?_⟩
  ·intro i k b t
   refine Finset.mem_filter.mpr ⟨?_,t⟩
   rcases k with ⟨k,a⟩|⟨k,a⟩
   ·exact Finset.mem_union_right _ (hit_shallowOnes45 d i k G.middle a (by clear * - b;omega))
   ·exact Finset.mem_union_left _ (hit_thinTwos46 d i k G.middle a b)
  exact fun i k a b t c=>Finset.mem_filter.mpr ⟨hit54 d i k G.middle a b c,t⟩
 have raw:=J60.choose F G M p0 m21 no
 have exc:(nativeExceptionalTwoSites d.D).card=exceptionalCount f:=by
  rw[nativeExceptionalTwoSites_fibre,B6407H16Total.exceptional_eq_native d]
  rfl
 rw[hwt,hn0_eq,hn1_eq,hn3_eq,stable,exc] at raw
 rcases raw with ⟨sm,raw⟩ | ⟨sm,raw⟩
 ·rcases raw with raw|raw
  ·have common:J60.Rate.paid shared65 3999910 ((f.WF:ℤ)-5242874)
     (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
     (selected46 f).card (tightMarked54 f).card:=by
    clear * - raw b1 b2 sm
    simp only[J60.Rate.paid,shared65,J60.corrected65,ite_eq_left sm] at raw b1 b2 ⊢
    omega
   have hpass:UnifiedPayer42.AffinePassFor f den.natDegree false:=
    UnifiedPayer42.affinePass_of_common q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
     (by rw[← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega) common
   exact UnifiedPayer42.payment_6430_of_surplus hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
    (UnifiedPayer42.surplus_of_affine hq f wfLo height cap den red hpass)
  ·have common:J60.Rate.paid shared70 4300310 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (selected46 f).card (tightMarked54 f).card:=by
    clear * - raw b1 b2 sm
    simp only[J60.Rate.paid,shared70,J60.marked70,ite_eq_left sm] at raw b1 b2 ⊢
    omega
   have hpass:MarkedPayer70.AffinePassFor f den.natDegree false:=
    MarkedPayer70.affinePass_of_common q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
     (by rw[← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega)
     (by clear * - wfLo sh69;omega) (by rw[selected46_card]; exact_mod_cast min_le_left (45000:ℕ) (eligible46 f).card) common
   exact MarkedPayer70.payment_6430_of_surplus hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
    (MarkedPayer70.surplus_of_affine hq f wfLo height cap den red hpass)
 ·have size72:(count f.k 3:ℤ)≤90698:=by
   clear * - ev38 hthree_eq
   omega
  rcases route72 (Int.natCast_nonneg _) (Int.natCast_nonneg _) size72 (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) raw with ⟨short72,raw⟩|raw
  ·have common:J60.Rate.paid J60.tall 4071230 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (selected46 f).card (tightMarked54 f).card:=by
    clear * - raw b1 b2 sm
    simp only[J60.Rate.paid,J60.tall,ite_eq_right sm] at raw b1 b2 ⊢
    omega
   have hpass:TallPayer52.AffinePassFor f den.natDegree false:=
    TallPayer52.affinePass_of_common q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
     (by rw[← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega)
     (by clear * - wfLo sh69;omega) (by rw[selected46_card]; exact_mod_cast min_le_left (45000:ℕ) (eligible46 f).card) short72 common
   exact TallPayer52.payment_6430_of_surplus hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
    (TallPayer52.surplus_of_affine hq f wfLo height cap den red hpass)
  ·have common:J60.Rate.paid J60.steep69 4089580 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (selected46 f).card (tightMarked54 f).card:=by
    clear * - raw b1 b2 sm
    simp only[J60.Rate.paid,J60.steep69,ite_eq_right sm] at raw b1 b2 ⊢
    omega
   have hpass:SteepPayer69.AffinePassFor f den.natDegree false:=
    SteepPayer69.affinePass_of_common q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
     (by rw[← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega)
     (by clear * - wfLo sh69;omega) (by rw[selected46_card]; exact_mod_cast min_le_left (45000:ℕ) (eligible46 f).card) common
   exact SteepPayer69.payment_6430_of_surplus hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
    (SteepPayer69.surplus_of_affine hq f wfLo height cap den red hpass)
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
end
end UnitBetaClose62
end ProofsBetaClose62
