import ProximityPrize.SubmissionBinaryLower.MuTail72
import ProximityPrize.SubmissionBinaryLower.NewTail711
import ProximityPrize.SubmissionBinaryLower.NewTail713
import ProximityPrize.SubmissionBinaryLower.TwinPayment64
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false

set_option linter.all false
section UnitTailBridge47
namespace ProximityPrize.SubmissionBinaryLower.B6460Early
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
private theorem sourcePrefix2301:affineMoments 1048575 1400 14651 1401 = ![982101,916627600,0,961152327356200,1009450231805849050,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix15449:affineMoments 1048575 1400 14651 14651 = ![19538726,149842824850,0,157121426623774950,1538948542663395074050,0,0,0]:=by
 apply extendPairReceipt 1048575 1400 14651 1401 6625 0 1400 0 1401 0 0 (by decide) _ _ sourcePrefix2301
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix15450:affineMoments 1048575 1400 14651 14652 = ![19540126,149863336250,0,157142934364050650,1539263652566174354750,0,0,0]:=by
 rw[show (14652:ℕ)=14651+1 by decide,momentsNext,sourcePrefix15449]
 decide +kernel
theorem source_moments:affineMoments 1048575 1400 14651 16052 = ![20520126,164679139350,457823100,172678414184966250,1774243516396655511900,7369548974246701550,7028156741200,320590503100]:=by
 apply extendPairReceipt 1048575 1400 14651 14652 700 1 1400 2 1398 2 (-2) (by decide) _ _ sourcePrefix15450
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2300:affineMoments 1048575 1399 14647 1400 = ![980700,914666200,0,959095653331900,1006570888171829050,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix15446:affineMoments 1048575 1399 14647 14648 = ![19521276,149674981048,0,156945429830574076,1536905669830234503898,0,0,0]:=by
 apply extendPairReceipt 1048575 1399 14647 1400 6624 0 1399 0 1400 0 0 (by decide) _ _ cofactorPrefix2300
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix17744:affineMoments 1048575 1399 14647 16046 = ![20499876,164465378348,456843100,172454269766713976,1771415266698490335748,7351618323614716550,7011056722600,319675836900]:=by
 apply extendPairReceipt 1048575 1399 14647 14648 699 1 1398 2 1398 2 (-2) (by decide) _ _ cofactorPrefix15446
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 1399 14647 16047 = ![20499876,164465378348,456843100,172454269766713976,1771415266698490335748,7351618323614716550,7011056722600,319675836900]:=by
 rw[show (16047:ℕ)=16046+1 by decide,momentsNext,cofactorPrefix17744]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1572,10594037571,130,86,428399,16132726789,(if q=1 then 26724667208 else 45384060642),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 4996 20251 21519141633 411458114 q (367903982*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_4996_1400:rankKerD 4996 1400=30521255206∧localMoment 4996 1400=116593190184630:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4996_1399:rankKerD 4996 1399=30502305294∧localMoment 4996 1399=116509593346470:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4997_1400:rankKerD 4997 1400=30534271103∧localMoment 4997 1400=116663118163942:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4995_1399:rankKerD 4995 1399=30489300790∧localMoment 4995 1399=116439743266190:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5610_1400:rankKerD 5610 1400=39040138955∧localMoment 5610 1400=165012102834580:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5608_1399:rankKerD 5608 1399=38986092564∧localMoment 5608 1399=164717813006082:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7025_1400:rankKerD 6643 1400=55755139846∧localMoment 6643 1400=273872531542638:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7022_1399:rankKerD 6640 1399=55666489680∧localMoment 6640 1399=273306240673530:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5545_1400:rankKerD 5545 1400=38088325885∧localMoment 5545 1400=159348204857310:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5543_1399:rankKerD 5543 1399=38035277504∧localMoment 5543 1399=159062017513462:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,B6402ResidualGap.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,B6402ResidualGap.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤ k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):B6402ResidualGap.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤ k i then 5 else 0) -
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
private theorem tail_col_sum:(∑ i∈Finset.range 549,((1400:ℤ)+2*i+1))=1070001:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 549,((1400:ℤ)+2*i+1)*(2*(i:ℤ)+16051+5*i+1))=19420964670:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Fin n) 1400 16051 T H (fun _=> 549)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Fin n) 1400 16051 T H (fun _=> 549) (fun _=> 2)) ≤
   n*(2140002*((T:ℤ)+1)+19420964670*H):=by
 have single:
   (∑ i:Fin 549,(((testBox49 1400 16051 T H i.val).card:ℤ)-(auxBox49 1400 16051 T H 2 i.val).card)) ≤
    2140002*((T:ℤ)+1)+19420964670*H:=by
  have hsum:(∑ i∈Finset.range 549,((1400:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(16051+5*(i:ℤ)+1)*H)) =
    2140002*((T:ℤ)+1)+19420964670*H:=by
   have hsplit:(∑ i∈Finset.range 549,((1400:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(16051+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 549,((1400:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 549,((1400:ℤ)+2*i+1)*(2*(i:ℤ)+16051+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤16051+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((1400:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows49 (Fin n) 1400 16051 T H (fun _=> 549)):ℤ) =
   (n:ℤ)*(∑ i:Fin 549,((testBox49 1400 16051 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns49 (Fin n) 1400 16051 T H (fun _=> 549) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 549,((auxBox49 1400 16051 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
/-- A triple receives the same added order as three exceptional points.
    The charge bound therefore controls their combined weight directly. -/
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(4996*A+614*(regular f).card+1647*(three f).card+549*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4996+(if i∈regular f then 614 else 0)+(if i∈three f then 1647 else 0)+(if i∈excTwo f then 549 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 614 else 0)+(if i∈excTwo f then 549 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (17334086175:ℤ)-1228*(n₀+n₁)+2066*n₃-130*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 1400:ℤ)*(T+1)-q*(localMoment m 1400) -
  ((rankKerD (m-k) 1399:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 1399))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=367845182*q
 (W+1)*((T+1)*20520126-q*164679139350-h*457823100) -
  (T+1)*172678414184966250+q*1774243516396655511900+h*7369548974246701550 -
  tau*((T+1)*457823100-q*7028156741200-h*320590503100)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=367845182*q
 (W-WF+2)*((T-H+1)*20499876-q*164465378348-h*456843100) -
  (T-H+1)*172454269766713976+q*1771415266698490335748+h*7351618323614716550 -
  tau*((T-H+1)*456843100-q*7011056722600-h*319675836900)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=367845182*q
 n₀*localCost q T H 4996 0 +
 n₁*localCost q T H 4996 1 +
 nₑ*localCost q T H 5545 2 +
 nᵣ*localCost q T H 5610 2 +
 n₃*localCost q T H 6643 3 +
 nᵣ*(feeRows 5610 1400 614 14651)*((T:ℤ)+1400*H+1) +
 nₑ*(2140002*((T:ℤ)+1)+19420964670*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(14651+1400)+1400*tau≤ affineWeight n₀ n₁ n₃ E ∧
 1048575*(14651+1400-5)+1399*tau≤ affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hv:0≤ n₃) (he:0≤ E) (hz:0≤ tau)
  (plane:t+2*(n₀+n₁)≤520855) (ec:E+3*n₃≤272093)
  (tight42:1000*t+1317*(n₀+n₁)≤319150000+1145*n₃) (upper:t≤421126) (ht:tau≤ t)
  (row:310356*1000000≤1000000*t+2537254*n₀+1268503*n₁-1009000*n₃-47802*tau+86192*E):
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
    local_4996_1400.1,local_4996_1400.2,
    local_4996_1399.1,local_4996_1399.2,
    local_5545_1400.1,local_5545_1400.2,
    local_5543_1399.1,local_5543_1399.2,
    local_4997_1400.1,local_4997_1400.2,
    local_4995_1399.1,local_4995_1399.2,
    local_5610_1400.1,local_5610_1400.2,
    local_5608_1399.1,local_5608_1399.2,
    local_7025_1400.1,local_7025_1400.2,
    local_7022_1399.1,local_7022_1399.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem raw_margin_positive_H41 (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤ H) (hhi:H≤42*q) (hseed:h+5*q≤ H)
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
  ((2*(4996*1477060+614*nr+1647*n₃+549*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(4996*1477060+614*nr+1647*n₃+549*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤ Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*4996 else 0) +
    (if i∈regular f then 2*614 else 0) +
    (if i∈three f then 2*1647 else 0) +
    (if i∈excTwo f then 2*549 else 0):=by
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
 exact (fun a r t e (ha:1477060≤ a)=>
  (by omega:2*(4996*1477060+614*r+1647*t+549*e)-1 <
   a*(2*4996)+r*(2*614)+t*(2*1647)+e*(2*549)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (4996+r+t+e) k 1400≤ l+2*r):
  (2*4996:ℤ)+2*(t:ℤ)+2*(e:ℤ)+1400*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem cleaned_weight_numeric (w wf nr nt ne:ℕ) (h1:wf≤5664000) (h2:ne+3*nt≤272093)
  (h3:w+2*614*nr≤2*(4996*1477060+614*nr+1647*nt+549*ne)-1+1400*(wf-1048574)):
  w≤21519141633:=by
 -- The subtraction by one is needed at the upper endpoint.
 have h4:=Nat.sub_le_sub_right h1 1048574
 have h5:=h3.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ h4))
 have pos:1≤2*(4996*1477060+614*nr+1647*nt+549*ne):=Nat.succ_le_of_lt (by positivity)
 have h6:=Nat.add_le_add_right h5 1
 rw[add_right_comm (_-1) _ 1,Nat.sub_add_cancel pos] at h6
 norm_num at h6
 linarith only[h2,h6]
private theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5664000) (charge:(excTwo f).card+3*(three f).card≤272093)
  (wt:weightedSupportDegree Q wY+2*614*(regular f).card≤ weight f+1400*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤21519141633:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477060:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ hi charge wt
private theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤272093)
  (wt:weightedSupportDegree Q wY+2*614*(regular f).card≤ weight f+1400*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 1400≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 1228 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4996:ℤ)*((Az.card:ℤ)-(A:ℤ))≤411458114:=by
 classical
 have site (i:I):
   (9992:ℤ)+(if i∈three f then (3294:ℤ) else 0)+(if i∈excTwo f then (1098:ℤ) else 0)+1400*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 614 else 0) (if i∈three f then 1647 else 0)
   (if i∈excTwo f then 549 else 0)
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
 have wI:(weightedSupportDegree Q wY:ℤ)+1228*((regular f).card:ℤ) ≤
   2*(4996*1477060+614*((regular f).card:ℤ)+1647*((three f).card:ℤ)+549*((excTwo f).card:ℤ))-1+1400*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(4996*1477060+614*(regular f).card+1647*(three f).card+549*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(4996*1477060+614*r+1647*t+549*e))) _ _ _
  have hW:(weight f:ℤ)=2*(4996*1477060+614*((regular f).card:ℤ)+1647*((three f).card:ℤ)+549*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477060:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤80500:=by omega
 have hEC:((excTwo f).card:ℤ)≤272093:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(4996:ℤ)*((Az.card:ℤ)-(1477060:ℕ))≤(411458114:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 4996 0 +
   (count f.k 1:ℤ)*localCost q T H 4996 1 +
   (exceptionalCount f:ℤ)*localCost q T H 5545 2 +
   ((regular f).card:ℤ)*localCost q T H 5610 2 +
   (count f.k 3:ℤ)*localCost q T H 6643 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 4996 0 else 0) +
   (if i∈s1 then localCost q T H 4996 1 else 0) +
   (if i∈s2e then localCost q T H 5545 2 else 0) +
   (if i∈s2r then localCost q T H 5610 2 else 0) +
   (if i∈s3 then localCost q T H 6643 3 else 0):=by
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=5610∧missDepth f i=614:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=549:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 2 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=exceptional_fibre f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤8188:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem partition_counts {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 ∧
  (three f).card=count f.k 3:=by
 classical
 have sumk:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card≤ count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r≤ c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤367845182*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5664000):
  wf≤2*(4996*1477060+614*r+1647*t+549*e)-1:=by omega
private theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤ H):
  q*(14651+1400)+h*1400≤367845182*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤ H):
  q*(14651+1400-5)+h*1399≤367845182*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤8188):
  q*(1400+2*pd)≤367845182*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤8188):
  q*(1399+2*(pd-k))≤367845182*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤367845182*q+1400*H):d≤367903982*q:=by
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
 let T:=367845182*q
 have height:H≤42*q:=window.height
 have hT:H≤ T:=hT_aux hq height
 have hseed:h+5*q≤ H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤ H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤272093:=by
  have hc:=window.charge
  unfold B6407LabelAlphabet.charge at hc
  rw[excTwo_eq_exceptions]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1477060:=rfl
  rw[hA,h3,excTwo_card_eq];exact weight_affine (regular f).card _ _ _ _ part
 have roomS:1048575*(14651+1400)+1400*d.natDegree≤ weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤ weight f:=by
  unfold weight;have hA:A=1477060:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(14651+1400-5)+1399*d.natDegree≤ weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(14651+1400)+h*1400≤ T+1:=sr_bound_aux hq height hseed
 have cr:q*(14651+1400-5)+h*1399≤ T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 1400 q T 14651 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 1400 q T 14651 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 1400 q T 14651 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 1399 q (T-H) 14647 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 1399 q (T-H) 14647 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 1399 q (T-H) 14647 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 1400 q T 14651 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 1399 q (T-H) 14647 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 1400 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 1399 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(1400+2*primaryDepth f i)≤ T+1:=r1_bound_aux hq hd
  have r2:q*(1399+2*(primaryDepth f i-f.k i))≤ T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 1400 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 1399 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 1399 q (T-H) 14647 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 5610 1400 614 14651)*((T:ℤ)+1400*H+1) +
    (exceptionalCount f:ℤ)*(2140002*((T:ℤ)+1)+19420964670*H)) <
   rectangleDimension 1048575 (weight f) 1400 q T 14651 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.Tests 5610 1400 614 14651 (T+1400*H)):ℤ) =
   (feeRows 5610 1400 614 14651:ℤ)*((T:ℤ)+1400*H+1):=by
  rw[B6402RegularSystem.card_tests 5610 1400 614 14651 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[excTwo_card_eq])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1400 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 5610 1400 614 14651 (T+1400*H)) +
    Fintype.card (ExceptionalRows49 (Fin (excTwo f).card) 1400 16051 T H (fun _=> 549)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 1399 q (T-H) 14647 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1400 q T 14651 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1399 q (T-H))) +
    Fintype.card (ExceptionalColumns49 (Fin (excTwo f).card) 1400 16051 T H (fun _=> 549) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 obtain ⟨e,emem,eonto⟩:=enum_finset (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1400 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 1400 614 14651 (T+1400*H))) +
    Fintype.card (ExceptionalRows49 (Fin (excTwo f).card) 1400 16051 T H (fun _=> 549)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1399 q (T-mixed q f.F) 14647 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1400 q T 14651 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1399 q (T-H))) +
    Fintype.card (ExceptionalColumns49 (Fin (excTwo f).card) 1400 16051 T H (fun _=> 549) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 1400 614 14651 (T+1400*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 5610 1400 614 14651 (T+1400*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1399 q (T-mixed q f.F) 14647 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 1399 q (T-H) 14647 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(614:ℕ)=614:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧614=missDepth f i)∨(∃ j,e j=i∧549=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_cleared49
  (J:=14651) (JB:=16051) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 614 f.k (primaryDepth f) (missDepth f)
  (fun _=> 614) (fun _=> 549) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤367903982*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤272093:=by
  rw[excTwo_eq_exceptions,h3]
  have he:count f.k 3=(B6407LabelAlphabet.forced f).card:=by unfold count B6407LabelAlphabet.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold B6407LabelAlphabet.charge at ch
  omega
 have qw:weightedSupportDegree Q wY≤21519141633:=cleaned_weight hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤ wY:=dz.message ▸ dz.D.hPdeg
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
    2*(4996:ℤ)*((Az z).card-(A:ℤ))≤411458114:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 4996 20251 (367903982*q) 21519141633 411458114
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end ProximityPrize.SubmissionBinaryLower.B6460Early
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
section
open B6407Table4Common B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
private theorem early_row71 (t a b v e τ:ℤ)
  (an:0≤a) (bn:0≤b) (vn:0≤v) (d:τ≤t)
  (cash:1000000*t+1241240*(a+b)+71620*(e+v)≤305279000000+1097186*v+54388*τ)
  (up:2097163+11*v≤7*t+8*(a+b))
  (tg:¬ (952198*t+1268503*(a+b)+86192*(e+v)≤310356000000+1095192*v ∧
    925547*t+1208279*(a+b)+33295*(e+v)≤292812000000+1140998*v ∧
    945612*t+1241240*(a+b)+71620*(e+v)≤305279000000+1097186*v)):
  310356*1000000≤1000000*t+2537254*a+1268503*b-1009000*v-47802*τ+86192*e ∨
  292812*1000000≤1000000*t+2416768*a+1208279*b-1107703*v-74453*τ+33295*e:=by
 by_contra! bad
 apply tg
 refine ⟨?_,?_,?_⟩ <;> linarith only[an,bn,vn,d,cash,bad.1,bad.2]
theorem early_tail48 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤319150000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (cap: ∀ i,f.k i≤3)
  (up:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))
  (many: ¬ ((952198*(f.WF-5242874)+1268503*(count f.k 0+count f.k 1)+86192*(exceptionalCount f+count f.k 3)≤310356000000+1095192*count f.k 3 ∧
    925547*(f.WF-5242874)+1208279*(count f.k 0+count f.k 1)+33295*(exceptionalCount f+count f.k 3)≤292812000000+1140998*count f.k 3 ∧
    945612*(f.WF-5242874)+1241240*(count f.k 0+count f.k 1)+71620*(exceptionalCount f+count f.k 3)≤305279000000+1097186*count f.k 3))):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have h:=window.height
 obtain ⟨den,_,red,_⟩:=stable_denominator_small f window.weightCap (by omega)
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 by_cases cash:1000000*(f.WF-5242874)+1241240*(count f.k 0+count f.k 1)+71620*(exceptionalCount f+count f.k 3)≤305279000000+1097186*count f.k 3+54388*den.natDegree
 case neg=>exact twinPayment64 hq window plane tight42 native gap cap up den red cash
 have row:=early_row71 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) den.natDegree (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (by exact_mod_cast cash) (by omega) (by omega)
 rcases row with row|row
 ·have pass:=B6460Early.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   B6460Early.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·rcases freshSplit64 hq window plane tight42 native gap cap den red with paid|saved
  ·exact paid
  have pass:=B6447Tail.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   B6447Tail.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end UnitTailBridge47

section UnitTailFinish65
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
section
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
open B6407NativePlace.Fourth47 B6407ExteriorNative B6407Table4Common.KerD45Syzygy B6401KerDOrders
theorem tags_tight47 {u₀ u₁:I→ K} {q:ℕ} {f:B6402HardFactor.Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap: ∀ i,d.D.k i≤3):
  (tags47 d.D).card≤ exceptionalCount f+count f.k 3:=by
 have sub:tags47 d.D ⊆ B6407LabelAlphabet.exceptions f ∪ B6407LabelAlphabet.forced f:=by
  intro i hi
  obtain ⟨hb,ha⟩:=(Finset.mem_filter.mp hi).2
  have hc:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact (d.slopeFibre i).mp ((slope_fibre_zero_iff_of_positive (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,native_middle_root_of_high_site (D:=d.D) i hb⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];omega⟩)
 have:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (B6407LabelFibre.exceptional f)
 have e:B.filter (B6407LabelFibre.exceptional f)=B6407LabelAlphabet.exceptions f:=by
  unfold B B6407LabelAlphabet.exceptions
  rw[Finset.filter_filter]
 have r:B.filter (fun i=> ¬ B6407LabelFibre.exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at eq
 have he:exceptionalCount f=B.card-(regular f).card:=rfl
 change (tags47 d.D).card≤(B6407LabelAlphabet.exceptions f).card+count f.k 3 at this
 omega
def AbProto48 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=
 ∃f:Twin s,¬ CrossObjective6430 D ∧
 2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1) ∧
 1000*cost D+1300*(2*D.n0+D.n1)≤315865000+1197*D.n3∧D.gj 1≠0 ∧
 1000*cost D+1278*(2*D.n0+D.n1)≤315050000+1210*D.n3
theorem payment_of_tail47 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤319150000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (s:KerD45Syzygy d.D) (ab:AbProto48 s):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q)∨AbInput47 s:=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 obtain ⟨t,ng,up,sh,mid,short41b⟩:=ab
 have tight:=tags_tight47 d low.orderCap
 have wu:=up
 rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at wu
 norm_num[wY] at wu
 have wl:=window.lower
 by_cases sm:abTail48 d.D
 ·by_cases ip:1000000*(f.WF-5242874)+1241240*(count f.k 0+count f.k 1)+71620*(exceptionalCount f+count f.k 3)≤305279000000+1097186*count f.k 3+54388*den.natDegree
  case neg=>exact Or.inl (twinPayment64 hq window plane tight42 native gap cap (by omega) den red ip)
  have hs:1000000*cost d.D+1241240*(d.D.n0+d.D.n1)+71620*(tags47 d.D).card≤305279000000+1097186*d.D.n3+54388*(denominator (d.D.gj 2)).natDegree:=by
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2,stable]
   norm_num[wY]
   omega
  exact Or.inr ⟨t,t.deriv_zero (by rw[counts.2.2.2];omega) hs,ng,up,sh,mid,sm⟩
 left
 have sm:=(not_and.mp sm) short41b
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at sm
 rcases freshSplit64 hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid

 have ca:(f.WF:ℤ)-5242874+2*((count f.k 0:ℤ)+count f.k 1)≤520855:=by clear * - plane wl;omega
 have cb:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)≤272093:=by clear * - ev threeCount;omega
 have cc:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+count f.k 1)≤319150000+1145*(count f.k 3:ℤ):=by clear * - tight42 wl;omega
 have cd:(f.WF:ℤ)-5242874≤421126:=by clear * - upper;omega
 have ce:(den.natDegree:ℤ)≤(f.WF:ℤ)-5242874:=by clear * - w;omega
 have cf:(three f).card≤90698:=by clear * - cb threeCount;omega
 have cg:5939999900000000000*q+2097152*(42*q)≤coreBudget6430 q:=by
  unfold coreBudget6430 escapeReserve denominatorReserve
  clear * - hq;omega
 by_cases small0:1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ)<292812000000
 case neg=>
  have row:292812000000≤1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ):=le_of_not_gt small0
  have pass:=B6447Tail.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   B6447Tail.payment_of_affine_H41 hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases small1:1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(exceptionalCount f:ℤ)<298549000000
 case neg=>
  have row:298549000000≤1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(exceptionalCount f:ℤ):=le_of_not_gt small1
  have pass:=NewTail711.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   NewTail711.payment_of_affine_H41 hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 -- Price the residual low-site case before keeping a flat pencil.
 by_cases small72:1000000*((f.WF:ℤ)-5242874)+2319800*(count f.k 0:ℤ)+1159900*(count f.k 1:ℤ)-
   1102105*(count f.k 3:ℤ)-91219*(den.natDegree:ℤ)<286361*1000000
 case neg=>
  have pass:=MuTail72.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce (le_of_not_gt small72)
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   MuTail72.payment_of_affine_H41 hq f window cap upper cf den red S P Az native gap pass
  have cg72:5936200000000000000*q+2097152*(42*q)≤coreBudget6430 q:=by clear * - cg;omega
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg72⟩
 have small2:¬(1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(exceptionalCount f:ℤ)<295596000000):=by
  intro fin
  apply sm
  have hit:(↑(tags47 d.D).card:ℤ)≤(↑(exceptionalCount f):ℤ)+count f.k 3:=by exact_mod_cast tight
  exact ⟨by linarith only [hit,small0],by linarith only [hit,small1],by linarith only [hit,fin],small72⟩
 have row:295596000000≤1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(exceptionalCount f:ℤ):=le_of_not_gt small2
 have pass:=NewTail713.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce saved row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  NewTail713.payment_of_affine_H41 hq f window cap upper cf den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
end
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end UnitTailFinish65
