import ProximityPrize.SubmissionBinaryLower.GroupOfFirstOrderBonus46
import ProximityPrize.SubmissionBinaryLower.FirstShallow6430

section Batch68CrossFour68
set_option linter.all false

/-! An independent interpolation plan for the logarithmic branch with a fourth-power numerator. -/
namespace ProximityPrize.SubmissionBinaryLower.B68CrossFour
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
private theorem sourcePrefix2741:affineMoments 1048575 2740 14185 2741 = ![3757911,6864450760,0,7197888023441620,14793459360178389505,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix10269:affineMoments 1048575 2740 14185 14185 = ![35120193,272267765046,0,285493125342396870,2728773661809778104865,0,0,0]:=by
 apply extendPairReceipt 1048575 2740 14185 2741 5722 0 2740 0 2741 0 0 (by decide) _ _ sourcePrefix2741
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix10270:affineMoments 1048575 2740 14185 14186 = ![35122933,272306631946,0,285533880198311940,2729351769440933372815,0,0,0]:=by
 rw[show (14186:ℕ)=14185+1 by decide,momentsNext,sourcePrefix10269]
 decide +kernel
theorem source_moments:affineMoments 1048575 2740 14185 16926 = ![38876733,328984632056,3430347110,344965007306713400,3628334164291957434970,55951856818349352055,53359906413260,4700432657910]:=by
 apply extendPairReceipt 1048575 2740 14185 14186 1370 1 2740 2 2738 2 (-2) (by decide) _ _ sourcePrefix10270
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2740:affineMoments 1048575 2739 14181 2740 = ![3755170,6856940420,0,7190012872431290,14771881446410085305,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix10266:affineMoments 1048575 2739 14181 14182 = ![35100529,272054353100,0,285269346953728049,2726049809641649933915,0,0,0]:=by
 apply extendPairReceipt 1048575 2739 14181 2740 5721 0 2739 0 2740 0 0 (by decide) _ _ cofactorPrefix2740
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix12962:affineMoments 1048575 2739 14181 16920 = ![38851589,328674728270,3426593310,344640049998175239,3623860210009222912960,55874460494267377655,53286095446600,4693575717490]:=by
 apply extendPairReceipt 1048575 2739 14181 14182 1369 1 2738 2 2738 2 (-2) (by decide) _ _ cofactorPrefix10266
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2739 14181 16921 = ![38851589,328674728270,3426593310,344640049998175239,3623860210009222912960,55874460494267377655,53286095446600,4693575717490]:=by
 rw[show (16921:ℕ)=16920+1 by decide,momentsNext,cofactorPrefix12962]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,793,11404480349,150,157,428728,8134335691,(if q=1 then 19536718888 else 35007369489),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 4758 25145 26729295125 207381198 q (729673778*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_4758_2740:rankKerD 4758 2740=47615395291∧localMoment 4758 2740=199158649549163:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4758_2739:rankKerD 4758 2739=47602036459∧localMoment 4758 2739=199083402272627:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4759_2740:rankKerD 4759 2740=47637724200∧localMoment 4759 2740=199282761352215:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4757_2739:rankKerD 4757 2739=47579719807∧localMoment 4757 2739=198959387897123:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5994_2740:rankKerD 5994 2740=79397190445∧localMoment 5994 2740=395818572898055:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5992_2739:rankKerD 5992 2739=79315755632∧localMoment 5992 2739=395277987759053:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5097_2740:rankKerD 5097 2740=55498907413∧localMoment 5097 2740=244291864746587:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5094_2739:rankKerD 5094 2739=55410630595∧localMoment 5094 2739=243773364525955:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B68CrossFour
namespace ProximityPrize.SubmissionBinaryLower.B68CrossFour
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
private theorem tail_col_sum:(∑ i∈Finset.range 1,((2740:ℤ)+3*i+1))=2741:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 1,((2740:ℤ)+3*i+1)*(2*(i:ℤ)+16925+5*i+1))=46394166:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows (Fin n) 2740 16925 T H (fun _=> 1)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 2740 16925 T H (fun _=> 1) (fun _=> 2)) ≤
   n*(5482*((T:ℤ)+1)+46394166*H):=by
 have single:
   (∑ i:Fin 1,(((testBox 2740 16925 T H i.val).card:ℤ)-(auxBox 2740 16925 T H 2 i.val).card)) ≤
    5482*((T:ℤ)+1)+46394166*H:=by
  have hsum:(∑ i∈Finset.range 1,((2740:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(16925+5*(i:ℤ)+1)*H)) =
    5482*((T:ℤ)+1)+46394166*H:=by
   have hsplit:(∑ i∈Finset.range 1,((2740:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(16925+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((2740:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((2740:ℤ)+3*i+1)*(2*(i:ℤ)+16925+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤16925+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2740:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 2740 16925 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((testBox 2740 16925 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 2740 16925 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((auxBox 2740 16925 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(4758*A+1236*(regular f).card+339*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4758+(if i∈regular f then 1236 else 0)+(if i∈three f then 339 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1236 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (19243669103:ℤ)-2472*(n₀+n₁)+(-1794)*n₃-2470*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2740:ℤ)*(T+1)-q*(localMoment m 2740) -
  ((rankKerD (m-k) 2739:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2739))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=729558698*q
 (W+1)*((T+1)*38876733-q*328984632056-h*3430347110) -
  (T+1)*344965007306713400+q*3628334164291957434970+h*55951856818349352055 -
  tau*((T+1)*3430347110-q*53359906413260-h*4700432657910)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=729558698*q
 (W-WF+2)*((T-H+1)*38851589-q*328674728270-h*3426593310) -
  (T-H+1)*344640049998175239+q*3623860210009222912960+h*55874460494267377655 -
  tau*((T-H+1)*3426593310-q*53286095446600-h*4693575717490)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=729558698*q
 n₀*localCost q T H 4758 0 +
 n₁*localCost q T H 4758 1 +
 nₑ*localCost q T H 4759 2 +
 nᵣ*localCost q T H 5994 2 +
 n₃*localCost q T H 5097 3 +
 nᵣ*(feeRows 5994 2740 1236 14185)*((T:ℤ)+2740*H+1) +
 nₑ*(5482*((T:ℤ)+1)+46394166*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(14185+2740)+2740*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(14185+2740-5)+2739*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤510260) (ec:E+3*n₃≤255599)
  (tight42:1000*t+1317*(n₀+n₁)≤315700000+1145*n₃) (upper:t≤408626) (ht:tau≤t)
  (row:282302*1000000≤1000000*t+2297371*n₀+1148551*n₁-1120479*n₃-96623*tau):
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
    local_4758_2740.1,local_4758_2740.2,
    local_4758_2739.1,local_4758_2739.2,
    local_4759_2740.1,local_4759_2740.2,
    local_4757_2739.1,local_4757_2739.2,
    local_5994_2740.1,local_5994_2740.2,
    local_5992_2739.1,local_5992_2739.2,
    local_5097_2740.1,local_5097_2740.2,
    local_5094_2739.1,local_5094_2739.2] <;>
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
  ((2*(4758*1477460+1236*nr+339*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(4758*1477460+1236*nr+339*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*4758 else 0) +
    (if i∈regular f then 2*1236 else 0) +
    (if i∈three f then 2*339 else 0) +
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
  (by omega:2*(4758*1477460+1236*r+339*t+1*e)-1 <
   a*(2*4758)+r*(2*1236)+t*(2*339)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (4758+r+t+e) k 2740≤l+2*r):
  (2*4758:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2740*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem cleaned_weight_numeric (w wf nr nt ne:ℕ) (h1:wf≤5651500) (h2:ne+3*nt≤255599)
  (h3:w+2*1236*nr≤2*(4758*1477460+1236*nr+339*nt+1*ne)-1+2740*(wf-1048574)):
  w≤26729295125:=by
 omega
private theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5651500) (charge:(excTwo f).card+3*(three f).card≤255599)
  (wt:weightedSupportDegree Q wY+2*1236*(regular f).card≤weight f+2740*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤26729295125:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477460:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ hi charge wt
private theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤255599)
  (wt:weightedSupportDegree Q wY+2*1236*(regular f).card≤weight f+2740*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2740≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2472 else 0))
  (gapHi:G_val f.WF f.k Az<75501):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4758:ℤ)*((Az.card:ℤ)-(A:ℤ))≤207381198:=by
 classical
 have site (i:I):
   (9516:ℤ)+(if i∈three f then (678:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+2740*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1236 else 0) (if i∈three f then 339 else 0)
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
 have wI:(weightedSupportDegree Q wY:ℤ)+2472*((regular f).card:ℤ) ≤
   2*(4758*1477460+1236*((regular f).card:ℤ)+339*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+2740*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(4758*1477460+1236*(regular f).card+339*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(4758*1477460+1236*r+339*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(4758*1477460+1236*((regular f).card:ℤ)+339*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477460:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤75500:=by omega
 have hEC:((excTwo f).card:ℤ)≤255599:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(4758:ℤ)*((Az.card:ℤ)-(1477460:ℕ))≤(207381198:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 4758 0 +
   (count f.k 1:ℤ)*localCost q T H 4758 1 +
   (exceptionalCount f:ℤ)*localCost q T H 4759 2 +
   ((regular f).card:ℤ)*localCost q T H 5994 2 +
   (count f.k 3:ℤ)*localCost q T H 5097 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 4758 0 else 0) +
   (if i∈s1 then localCost q T H 4758 1 else 0) +
   (if i∈s2e then localCost q T H 4759 2 else 0) +
   (if i∈s2r then localCost q T H 5994 2 else 0) +
   (if i∈s3 then localCost q T H 5097 3 else 0):=by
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=5994∧missDepth f i=1236:=by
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
  primaryDepth f i≤6334:=by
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
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤729558698*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5651500):
  wf≤2*(4758*1477460+1236*r+339*t+1*e)-1:=by omega
private theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(14185+2740)+h*2740≤729558698*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(14185+2740-5)+h*2739≤729558698*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤6334):
  q*(2740+2*pd)≤729558698*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤6334):
  q*(2739+2*(pd-k))≤729558698*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤729558698*q+2740*H):d≤729673778*q:=by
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
 let T:=729558698*q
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
 have roomS:1048575*(14185+2740)+2740*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477460:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(14185+2740-5)+2739*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(14185+2740)+h*2740≤T+1:=sr_bound_aux hq height hseed
 have cr:q*(14185+2740-5)+h*2739≤T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2740 q T 14185 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 2740 q T 14185 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 2740 q T 14185 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2739 q (T-H) 14181 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 2739 q (T-H) 14181 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 2739 q (T-H) 14181 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2740 q T 14185 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2739 q (T-H) 14181 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2740 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2739 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2740+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(2739+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 2740 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 2739 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2739 q (T-H) 14181 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 5994 2740 1236 14185)*((T:ℤ)+2740*H+1) +
    (exceptionalCount f:ℤ)*(5482*((T:ℤ)+1)+46394166*H)) <
   rectangleDimension 1048575 (weight f) 2740 q T 14185 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.Tests 5994 2740 1236 14185 (T+2740*H)):ℤ) =
   (feeRows 5994 2740 1236 14185:ℤ)*((T:ℤ)+2740*H+1):=by
  rw[B6402RegularSystem.card_tests 5994 2740 1236 14185 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[excTwo_card_eq])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2740 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 5994 2740 1236 14185 (T+2740*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2740 16925 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2739 q (T-H) 14181 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2740 q T 14185 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2739 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2740 16925 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 obtain ⟨e,emem,eonto⟩:=enum_finset (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2740 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2740 1236 14185 (T+2740*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2740 16925 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2739 q (T-mixed q f.F) 14181 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2740 q T 14185 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2739 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2740 16925 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2740 1236 14185 (T+2740*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 5994 2740 1236 14185 (T+2740*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2739 q (T-mixed q f.F) 14181 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2739 q (T-H) 14181 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1236:ℕ)=1236:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1236=missDepth f i)∨(∃ j,e j=i∧1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_cleared
  (J:=14185) (JB:=16925) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1236 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1236) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤729673778*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤255599:=by
  rw[excTwo_eq_exceptions,h3]
  have he:count f.k 3=(B6407LabelAlphabet.forced f).card:=by unfold count B6407LabelAlphabet.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold B6407LabelAlphabet.charge at ch
  omega
 have qw:weightedSupportDegree Q wY≤26729295125:=cleaned_weight hi hcharge wt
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
    2*(4758:ℤ)*((Az z).card-(A:ℤ))≤207381198:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 4758 25145 (729673778*q) 26729295125 207381198
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.B68CrossFour
end Batch68CrossFour68

section Batch68FirstPlaces6430
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
private theorem penalty_bound_311 (x h:ℤ) (hx:0≤x) (hh:0≤h) :
  (max 0 (x-h)+1)/2≤x:=by
 rcases le_total 0 (x-h) with h₁ | h₁
 ·rw[max_eq_right h₁]; omega
 ·rw[max_eq_left h₁]; omega
-- Simultaneous charge of the second discriminant and the odd leading sites.
private theorem seven66 (i o g a h y m k P Q C loss R:ℤ)
  (site:i=0∨i=1)
  (orders : -i≤o∧0≤g∧0≤a ∧ -i≤h ∧
   a+h=2*o+y∧0≤y∧y≤1)
  (plane:let th:=o+2*g
       0 ≤ m∧m≤2*th∧2*((m+1)/2)-2*i≤k ∧
        loss ≤ max 0 (2*m-th)+2*i)
  (payers:0≤P∧o/2≤P∧o/2≤Q ∧
   o/2+(P-o/2)/2≤C∧o/2+(Q-o/2)/2≤C)
  (oddMin:o % 2≠0 → min P Q≤o/2+2*g)
  (pole:let th:=o+2*g
      let e:=(m+1)/2
      th < m → th-m-i-a=2*R ∧
       g-i-R-(max 0 (th-e-h-i)+1)/2≤P ∧
       o+g-a-R-(max 0 (th-e-a)+1)/2≤Q)
  (neg:o = -1 → a=0 → k= -2 → loss=2 → False)
  (pos:i=0 → o=1 → a≤1 → k=0 → loss=0 → False) :
  7*loss+4*o+4*(a%2)≤7*k+2*P+10*C+32*i+4*a:=by
 dsimp only at plane pole
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases plane with ⟨hm,hm',hk,hl⟩
 rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases deep:o+2*g < m
 ·let sig:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2
  let e:=2*((m+1)/2)-m
  obtain ⟨hr,hb,hw⟩:=pole deep
  have hx:0≤x:=by dsimp[x]; clear * - hm hm'; omega
  have he:e=0∨e=1:=by dsimp[e]; clear * - m; omega
  have hB:=penalty_bound_311 x (h+i) hx (by linarith only[hh])
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=penalty_bound_311 x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2≤P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2≤Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e]; ring
  have hr':2*R = -sig-i-a:=by dsimp[sig]; linarith only[hr]
  have hP:2*sig+a+e-o-i≤2*P:=by linarith only[hr',ht,hB,hb]
  have hQ:2*sig+o+e+i-a≤2*Q:=by linarith only[hr',ht,hA,hw]
  have hpos:0≤2*m-(o+2*g):=by linarith only[deep,hm]
  rw[max_eq_right hpos] at hl
  have extra:0<a → 0<x → 2*sig+o+e+i-a+2≤2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2≤x-1:=by clear * - ap xp; omega
   linarith only[hr',ht,hpa,hw]
  have hs:0<sig:=by unfold sig; omega
  have boost:0<h+i → 0<x → 2*sig+a+e-o-i+2≤2*P:=by
   intro h0 xp
   have hpa:(max 0 (x-h-i)+1)/2≤x-1:=by clear * - h0 xp;omega
   linarith only[hr',ht,hpa,hb]
  have core:7*sig+4*o+4*(a%2)≤2*P+10*C+4*i+4*a+7*e:=by
   clear * - site ha hh hah hy hy' ho he ht hcq hcp hP hQ oddMin hs extra boost hr' hx hp hp' hq hg
   by_cases xp:0<x
   ·by_cases ah:0<a
    ·have qa:=extra ah xp
     clear * - qa hP hr' site he hcq hcp ah hs
     rcases site with hi|hi<;>omega
    have P0:0<h+i→2*sig+a+e-o-i+2≤2*P:=fun h=>boost h xp
    clear * - P0 ah hP hQ hcq hcp he hr' site hh hah hy ha hy' hs hp
    rcases site with hi|hi<;>omega
   have x0:x=0:=by omega
   by_cases oo:o%2=0
   ·clear * - site ha he hP hQ hcq hcp hr' ht x0 oo hs
    rcases site with hi|hi<;>omega
   have m:=oddMin oo
   clear * - site ha he hP hQ hcq hcp hr' ht x0 oo hs m
   rcases site with hi|hi<;>omega
  dsimp[sig,e] at core
  linarith only[hl,hk,core]
 have bound:loss≤k+4*i:=by clear * - hk hl hm deep;omega
 have co:o/2≤C:=by omega
 by_cases one:i=0∧o=1∧a≤1
 ·obtain ⟨i0,o1,a1⟩:=one
  have lt:loss<k:=by
   by_contra! b
   apply pos i0 o1 a1 <;>clear * - b hm hk hl deep i0 o1<;>omega
  omega
 by_cases old:o= -1∧a=0
 ·obtain ⟨o1,a0⟩:=old
  have lt:loss<k+4:=by
   by_contra! b
   apply neg o1 a0 <;>clear * - b hm hk hl deep site o1 ho<;>omega
  omega
 clear * - site bound co hp hp' ha ho one old hah hh hy'
 rcases site with h|h<;>omega

theorem first_four6436 (i o g a h y m k P Q C loss R:ℤ)
  (site:i=0∨i=1)
  (orders : -i≤o∧0≤g∧0≤a ∧ -i≤h ∧
   a+h=2*o+y∧0≤y∧y≤1)
  (plane:let th:=o+2*g
       0 ≤ m∧m≤2*th∧2*((m+1)/2)-2*i≤k ∧
        loss ≤ max 0 (2*m-th)+2*i)
  (payers:0≤P∧o/2≤P∧o/2≤Q ∧
   o/2+(P-o/2)/2≤C∧o/2+(Q-o/2)/2≤C)
  (oddMin:o % 2≠0 → min P Q≤o/2+2*g)
  (pole:let th:=o+2*g
      let e:=(m+1)/2
      th < m → th-m-i-a=2*R ∧
       g-i-R-(max 0 (th-e-h-i)+1)/2≤P ∧
       o+g-a-R-(max 0 (th-e-a)+1)/2≤Q)
  (neg:o = -1 → a=0 → k= -2 → loss=2 → False)
  (pos:i=0 → o=1 → a≤1 → k=0 → loss=0 → False) :
  4*loss+o+a%2≤4*k+2*P+4*C+17*i+a:=by
 dsimp only at plane pole
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases plane with ⟨hm,hm',hk,hl⟩
 rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases deep:o+2*g < m
 ·let sig:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2
  let e:=2*((m+1)/2)-m
  obtain ⟨hr,hb,hw⟩:=pole deep
  have hx:0≤x:=by dsimp[x]; clear * - hm hm'; omega
  have he:e=0∨e=1:=by dsimp[e]; clear * - m; omega
  have hB:=penalty_bound_311 x (h+i) hx (by linarith only[hh])
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=penalty_bound_311 x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2≤P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2≤Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e]; ring
  have hr':2*R = -sig-i-a:=by dsimp[sig]; linarith only[hr]
  have hP:2*sig+a+e-o-i≤2*P:=by linarith only[hr',ht,hB,hb]
  have hQ:2*sig+o+e+i-a≤2*Q:=by linarith only[hr',ht,hA,hw]
  have hpos:0≤2*m-(o+2*g):=by linarith only[deep,hm]
  rw[max_eq_right hpos] at hl
  have extra:0<a → 0<x → 2*sig+o+e+i-a+2≤2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2≤x-1:=by clear * - ap xp; omega
   linarith only[hr',ht,hpa,hw]
  have hs:0<sig:=by unfold sig; omega
  have core:4*sig+o+a%2≤2*P+4*C+i+a+4*e:=by
   clear * - site ha ho he ht hcq hcp hP hQ oddMin hs extra hr' hx hp hp' hq
   by_contra bad
   have small:a+6*e+i<2+o%2+a%2:=by clear * - hP hQ hcq bad; omega
   have e0:e=0:=by clear * - small hs he site ha; omega
   by_cases az:a=0
   ·clear * - site az hr' hcq hcp hs hP hQ e0 bad hp hp' ho hq
    rcases site with h|h<;>omega
   have ap:0< a:=by omega
   by_cases xp:0< x
   ·have q:=extra ap xp
    clear * - ap q hP site hs e0 hcq hcp bad hr'
    rcases site with h|h<;>omega
   by_cases oo:o%2=0
   ·clear * - site hr' hcq hcp hP hQ hs oo e0 ap bad
    rcases site with h|h<;>omega
   have lim:=oddMin oo
   clear * - hP hQ hcp hcq ht xp hx hs oo e0 ap lim site bad hr'
   rcases site with h|h<;>omega
  dsimp only[sig,e] at core
  linarith only[core,hl,hk]
 ·have hc:o/2≤C:=by clear * - hcp hp'; omega
  have ab:a≤2*o+1+i:=by omega
  clear * - hp hp' hc site ho ha neg pos hm hk hl deep ab
  by_contra bad
  have bound:loss≤k+4*i:=by clear * - hk hl hm deep; omega
  have exc:(i=0∧o=1∧a≤1)∨(i=1∧o= -1∧a=0):=by
   clear * - hp hc bound ho ha bad site ab
   rcases site with h|h<;>omega
  rcases exc with ⟨i0,oo,aa⟩|⟨i1,oo,aa⟩
  ·apply pos i0 oo aa
   all_goals clear * - i0 oo aa bad ha hm hk hl hp hc deep; omega
  ·apply neg oo aa
   all_goals clear * - i1 oo aa bad ha hm hk hl hp hc deep; omega
end ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
/- Based on the local and all-place 3/11 proofs in AlphaDiscBreaker6419. -/
namespace ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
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
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0 :=
 fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z => by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega)
-- At a triple site the leading order is exactly one. Two more
-- orders of room in the plane estimate reduce both pole penalties.
private theorem triple_pay65 (o g h y m k P Q C loss R:ℤ)
 (hh:2≤h) (ha:1+h=2*o+y) (hy:y≤1)
 (m0:0≤m) (mc:m+4≤2*(o+2*g))
 (hk:2*((m+1)/2)≤k) (hl:loss≤max 0 (2*m-(o+2*g)))
 (hp:o/2≤P) (hcp:o/2+(P-o/2)/2≤C) (hcq:o/2+(Q-o/2)/2≤C)
 (pole:o+2*g<m → o+2*g-m-1=2*R ∧
  g-R-(max 0 (o+2*g-(m+1)/2-h)+1)/2≤P ∧
  o+g-1-R-(max 0 (o+2*g-(m+1)/2-1)+1)/2≤Q)
 (pos:o=1 → k=0 → loss=0 → False):
 4*loss+2*o+1≤4*k+P+6*C:=by
 have op:1≤o:=by omega
 by_cases deep:o+2*g<m
 ·obtain ⟨hr,bp,bq⟩:=pole deep
  let X₀:=o+2*g-(m+1)/2
  have x:2≤X₀:=by unfold X₀;omega
  have v:(max 0 (X₀-h)+1)/2≤X₀-2:=by clear * - x hh;omega
  have u:(max 0 (X₀-1)+1)/2≤X₀-1:=by clear * - x;omega
  have p1:2*m-2*(o+2*g)+5-o≤2*P:=by unfold X₀ at v;clear * - v bp hr;omega
  have q1:2*m-2*(o+2*g)+1+o≤2*Q:=by unfold X₀ at u;clear * - u bq hr;omega
  have c1:2*Q+o-3≤4*C:=by clear * - hcq;omega
  clear * - m0 p1 q1 c1 op deep hk hl hr hcq
  by_cases oa:o≥3
  ·omega
  have oo:o=1∨o=2:=by omega
  rcases oo with rfl|rfl<;>omega
 have hm:loss≤k:=by omega
 have co:o/2≤C:=by omega
 by_cases oe:o=1
 ·have st:loss<k:=by
   by_contra! h
   apply pos oe <;> clear * - h oe hk hl deep m0 <;> omega
  omega
 omega
theorem first_places6430 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (Cn:A.discriminant≠0) (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) :
  -4*ord x (ext (nativeShiftedQuotient s q r))+ord x (ext A.layer.next)+
   ord x (ext (planeMap (D.gj 2)))%2 ≤
   4*ord x (ext (nativeDeterminantValue p q r))+2*ord x (ext A.P) +
    4*ord x (ext A.discriminant)+17*squarePolarAllowance D x -
    16*alphaThreeCredit D x+ord x (ext (planeMap (D.gj 2))) ∧
  -7*ord x (ext (nativeShiftedQuotient s q r))+4*ord x (ext A.layer.next)+
   4*(ord x (ext (planeMap (D.gj 2)))%2) ≤
   7*ord x (ext (nativeDeterminantValue p q r))+2*ord x (ext A.P) +
    10*ord x (ext A.discriminant)+32*squarePolarAllowance D x -
    28*alphaThreeCredit D x+4*ord x (ext (planeMap (D.gj 2))) ∧
  -4*ord x (ext (nativeShiftedQuotient s q r))+2*ord x (ext A.layer.next)+(
   ord x (ext (planeMap (D.gj 2)))%2) ≤
   4*ord x (ext (nativeDeterminantValue p q r))+ord x (ext A.P) +
    6*ord x (ext A.discriminant)+18*squarePolarAllowance D x-orderOneCredit D x -
    17*alphaThreeCredit D x+ord x (ext (planeMap (D.gj 2))):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let M:=ext (planeMap Ndom)
 let v:=ext (planeValue s)
 let P₀:=ext (planeMap p)
 let Q₀:=ext (planeMap q)
 let B₀:=ext (planeMap r)
 let P:=ext A.P
 let Q:=ext A.Q
 let C₀:=ext A.discriminant
 let f₁:=ext A.layer.next
 let g:=ext (planeMap A.G)
 let γ:=ext (planeMap (C A.gamma))
 let k:=ext (nativeDeterminantValue p q r)
 let u:=ext (nativeShiftedQuotient s q r)
 let r₀:=ext R
 let Y₀:=ext (planeMap A.Y)
 let i₀:=squarePolarAllowance D x
 let c₀:=alphaThreeCredit D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:Q₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
 have uN:u≠0:=(_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero s p0 q r q2 r2)
 have fN:f₁≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have γ0:ord x γ=0:=extended_constant_order x _
 have qeq:Q₀=f₁*g ^ 2:=by
  have h:planeMap q=A.layer.next*(planeMap A.G) ^ 2:=A.layer.wronskian
  simpa only [Q₀,f₁,g,map_mul,map_pow] using congrArg ext h
 have gN:g≠0:=fun z => qN (by rw[qeq,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have θ:=congrArg (ord x) qeq
 rw[ord_mul x fN (pow_ne_zero _ gN),ord_pow x gN] at θ
 change ord x Q₀=ord x f₁+2*ord x g at θ
 have Ysep:A.Y.Separable:=alphaY_separable A.layer.coprime
 have YN:Y₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ Ysep.ne_zero)
 have Yhi:ord x Y₀≤1:=by
  dsimp only[Y₀]
  rw[extended_polynomial_order]
  exact_mod_cast rootMultiplicity_le_one_of_separable (Ysep.map (f:=jK)) x
 have ab:a*b=M*(f₁ ^ 2*Y₀):=by
  have aa:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*nativeBetaCoefficient D:=by
   unfold nativeBetaCoefficient
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn,map_mul]
  rw[A.layer.factor] at aa
  have h:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*(A.layer.next ^ 2*planeMap A.Y):=aa
  simpa only [a,b,M,f₁,Y₀,map_mul,map_pow] using congrArg ext h
 have abOrd:=congrArg (ord x) ab
 rw[ord_mul x aN bN,ord_mul x mN (mul_ne_zero (pow_ne_zero _ fN) YN),
  ord_mul x (pow_ne_zero _ fN) YN,ord_pow x fN] at abOrd
 change ord x a+ord x b=ord x M+(2*ord x f₁+ord x Y₀) at abOrd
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
 have g0:0≤ord x g:=poll _
 have Ylo:0≤ord x Y₀:=poll _
 have pc:0≤ord x P:=A.cross_order_nonnegative bn x (A.P_ne_of_discriminant_ne Cn)
 have fo : -i₀≤ord x f₁:=(A.factor_orders bn x).1
 obtain ⟨pn,Qn,yp,yq,cp,cq⟩:=A.discriminant_payer_orders Cn x
 have oddMin:ord x f₁ % 2≠0 → min (ord x P) (ord x Q)≤ord x f₁/2+2*ord x g :=
  native_odd_order_min_le A qn Cn x
 let shiftedV (y:K):=ext (planeValue s+planeMap (C y))
 let shiftedP (y:K):=ext (planeMap (p+q*C y))
 let shiftedR (y:K):=ext (planeMap (r+q*(C y) ^ 2))
 change -4*ord x u+ord x f₁+ord x a%2 ≤
    4*ord x k+2*ord x P+4*ord x C₀+17*i₀-16*c₀+ord x a ∧
    -7*ord x u+4*ord x f₁+4*(ord x a%2)≤7*ord x k+2*ord x P+10*ord x C₀+32*i₀-28*c₀+4*ord x a ∧
    -4*ord x u+2*ord x f₁+(ord x a%2)≤4*ord x k+ord x P+6*ord x C₀+18*i₀-orderOneCredit D x-17*c₀+ord x a
 have row (e m:ℤ) (y:K) (me:ord x M=e) (sh:i₀≤e) (site:i₀=0∨i₀=1)
   (bH : -i₀≤ord x b-e)
   (m0:0 ≤ m) (mC:m≤2*ord x Q₀) (kC:2*((m+1)/2)-2*i₀+4*c₀≤ord x k)
   (uC : -ord x u ≤ max 0 (2*m-ord x Q₀)+2*i₀)
   (deep:ord x Q₀ < m → shiftedV y≠0∧ord x (shiftedV y)=e-i₀-m ∧
    (shiftedP y=0∨(m+1)/2+(e-i₀)≤ord x (shiftedP y)))
   (bonus:c₀≠0 → c₀=1∧i₀=0∧ord x a=1∧2≤ord x b-e∧m+4≤2*ord x Q₀)
   (ad:rationalDerivative (a*shiftedV y)=0∨0≤ord x (rationalDerivative (a*shiftedV y)))
   (bd:rationalDerivative (b*shiftedV y)=0∨2*(e-i₀)≤ord x (rationalDerivative (b*shiftedV y))) :
   -4*ord x u+ord x f₁+ord x a%2 ≤
    4*ord x k+2*ord x P+4*ord x C₀+17*i₀-16*c₀+ord x a ∧
    -7*ord x u+4*ord x f₁+4*(ord x a%2)≤7*ord x k+2*ord x P+10*ord x C₀+32*i₀-28*c₀+4*ord x a ∧
    -4*ord x u+2*ord x f₁+(ord x a%2)≤4*ord x k+ord x P+6*ord x C₀+18*i₀-orderOneCredit D x-17*c₀+ord x a:=by
  let h:=ord x b-e
  have ha:ord x a+h=2*ord x f₁+ord x Y₀:=by
   unfold h; rw[me] at abOrd; linarith only[abOrd]
  have payoff (hh:ord x f₁+2*ord x g < m) :
    ord x f₁+2*ord x g-m-i₀-ord x a=2*ord x r₀ ∧
    ord x g-i₀-ord x r₀-(max 0 (ord x f₁+2*ord x g-(m+1)/2-h-i₀)+1)/2≤ord x P ∧
    ord x f₁+ord x g-ord x a-ord x r₀ -
     (max 0 (ord x f₁+2*ord x g-(m+1)/2-ord x a)+1)/2≤ord x Q:=by
   obtain ⟨vn,vo,py⟩:=deep (by rw[θ]; exact hh)
   obtain ⟨L₀,B₀,A₀⟩:=A.shifted_odd_plane_equations qn y
   have L₁:Q₀*shiftedV y+shiftedP y=M*a*(γ*r₀) ^ 2:=by
    simpa only [Q₀,shiftedV,shiftedP,M,a,γ,r₀,map_mul,map_add,map_pow] using congrArg ext L₀
   have B₁:rationalOdd (b*shiftedV y)=rationalOdd (b*shiftedP y/Q₀)+γ*M*r₀/g*P:=by
    have H:=congrArg ext B₀
    simp only[map_add,map_mul,map_div₀,← rationalOdd_extend] at H
    rw[mul_div_assoc b (shiftedP y) Q₀]
    simpa only [b,shiftedV,shiftedP,Q₀,γ,M,r₀,g,P,map_add,map_mul,map_div₀] using H
   have A₁:rationalOdd (a*shiftedV y)=rationalOdd (a*shiftedP y/Q₀)+γ*a*r₀/(f₁*g)*Q:=by
    have H:=congrArg ext A₀
    simp only[map_add,map_mul,map_div₀,← rationalOdd_extend] at H
    rw[mul_div_assoc a (shiftedP y) Q₀]
    simpa only [a,shiftedV,shiftedP,Q₀,γ,r₀,f₁,g,Q,map_add,map_mul,map_div₀] using H
   have pay:=alpha_deep_payer_orders (a:=a) (b:=b) (p:=shiftedP y) (q:=Q₀)
    (v:=shiftedV y) (M:=M) (g:=g) (R:=r₀) (gamma:=γ) (f:=f₁) (P:=P) (Q:=Q)
    x aN bN qN vn mN gN γN fN pn Qn
    γ0 L₁ B₁ A₁ e i₀ m me sh m0 vo (by rw[θ]; exact hh) py bd ad
   rw[θ] at pay
   exact ⟨pay.1.symm,pay.2.1,pay.2.2⟩
  have hC:2*((m+1)/2)-2*i₀≤ord x k-4*c₀:=by linarith only[kC]
  rw[θ] at mC uC
  have shal:=first_shallow A p0 bn qn r p2 q2 r2 Rn Tn norm cap x
  have H₂:=first_four6436 i₀ (ord x f₁) (ord x g) (ord x a) h (ord x Y₀) m
   (ord x k-4*c₀) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x r₀)
   site ⟨fo,g0,a0,bH,ha,Ylo,Yhi⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ oddMin payoff shal.1 shal.2
  have limit:=A.first_min41 x fN gN mN YN pn Qn
  have H₅:=seven66 i₀ (ord x f₁) (ord x g) (ord x a) h (ord x Y₀) m
   (ord x k-4*c₀) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x r₀)
   site ⟨fo,g0,a0,bH,ha,Ylo,Yhi⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ oddMin payoff shal.1 shal.2
  have H₆:=first_four_six6461 i₀ (ord x f₁) (ord x g) (ord x a) h (ord x Y₀) m
   (ord x k-4*c₀) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x r₀)
   site ⟨fo,g0,a0,bH,ha,Ylo,Yhi⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ limit payoff shal.1 shal.2
   (orderOneCredit D x) (one_allowance6430 D x) (first_order_one46 A p0 bn qn r p2 q2 r2 Rn Tn norm cap x)
  refine ⟨by linarith only[H₂], by linarith only[H₅], ?_⟩
  by_cases cz:c₀=0
  ·linarith only[H₆,cz]
  obtain ⟨cv,iz,az,hb,mc⟩:=bonus cz
  have hh:2≤h:=hb
  rw[θ] at mc
  rw[az] at ha
  rw[iz,az] at payoff
  rw[iz] at hC uC
  simp only[sub_zero,zero_add,mul_zero,add_zero] at hC uC payoff
  have pay65:=triple_pay65 _ _ _ _ _ _ _ _ _ _ _ hh ha Yhi m0 mc hC uC yp cp cq payoff
   (shal.2 iz · az.le)
  have on:=one_allowance6430 D x
  change 0≤orderOneCredit D x∧orderOneCredit D x ≤ i₀ at on
  have ap:ord x a%2=1:=by rw[az];decide
  linarith only[pay65,cv,iz,az,on.2,ap]
 have off (e:ℤ) (me:ord x M=e) (low:i₀=e) (site:e=0∨e=1) (credit:c₀=0) :
   -4*ord x u+ord x f₁+ord x a%2 ≤
    4*ord x k+2*ord x P+4*ord x C₀+17*i₀-16*c₀+ord x a ∧
    -7*ord x u+4*ord x f₁+4*(ord x a%2)≤7*ord x k+2*ord x P+10*ord x C₀+32*i₀-28*c₀+4*ord x a ∧
    -4*ord x u+2*ord x f₁+(ord x a%2)≤4*ord x k+ord x P+6*ord x C₀+18*i₀-orderOneCredit D x-17*c₀+ord x a:=by
  have Pv:0≤ord x (P₀ ^ 2*v):=polynomial_product_regular s 2 0 p p2 x
  have Qv:0≤ord x (Q₀ ^ 2*v):=polynomial_product_regular s 2 1 q q2 x
  have Bv:0≤ord x (B₀ ^ 2*v):=polynomial_product_regular s 1 0 r r2 x
  obtain ⟨m,m0,mC,kC,uC,deep⟩:=alpha_plane_off_high (p:=P₀) (q:=Q₀) (r:=B₀) (V:=v)
   (M:=M) (k:=k) (U:=u) x qN mN kN uN det quo e me (poll _) (poll _) (poll _) Pv Qv Bv
  have ad:=coefficient_derivative_regular s 2 x
  have bd:=coefficient_derivative_regular s 1 x
  have kC':2*((m+1)/2)-2*i₀+4*c₀≤ord x k:=by rw[low,credit]; simpa using kC
  have uC' : -ord x u ≤ max 0 (2*m-ord x Q₀)+2*i₀:=by rw[low]; exact uC
  have deep':ord x Q₀ < m → shiftedV 0≠0∧ord x (shiftedV 0)=e-i₀-m ∧
    (shiftedP 0=0∨(m+1)/2+(e-i₀)≤ord x (shiftedP 0)):=by
   rw[low,sub_self]
   simpa only [shiftedV,shiftedP,C_0,map_zero,mul_zero,add_zero,zero_sub] using deep
  have ad':rationalDerivative (a*shiftedV 0)=0∨0≤ord x (rationalDerivative (a*shiftedV 0)):=by
   right; simpa only [shiftedV,C_0,map_zero,add_zero] using ad
  have bd':rationalDerivative (b*shiftedV 0)=0∨2*(e-i₀)≤ord x (rationalDerivative (b*shiftedV 0)):=by
   right; rw[low,sub_self,mul_zero]; simpa only [shiftedV,C_0,map_zero,add_zero] using bd
  exact row e m 0 me (by rw[low]) (by rw[low]; exact site) (by rw[low]; linarith only[b0])
   m0 mC kC' uC' deep' (fun ne=>False.elim (ne credit)) ad' bd'
 by_cases loc:∃ j:I,x=jK (BinaryIRSProfile.domain j)
 ·obtain ⟨j,ix⟩:=loc
  have me:ord x M=1:=square_polar_order_locator x ⟨j,ix⟩
  have cr:=alphaThreeCredit_at D j x ix
  by_cases hi:2≤D.k j
  ·have low:i₀=0:=by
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
   obtain ⟨_,e₂,e₃⟩:=translated_sums Q₀ P₀ B₀ v yy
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
   obtain ⟨m,m0,mt,kC,uC,_,ps,vs⟩:=alpha_plane_high_full (p:=shiftedP y) (q:=Q₀)
    (r:=shiftedR y) (V:=shiftedV y) (M:=M) (k:=k) (U:=u)
    x qN mN kN uN dY uY me c₀ c0 pC qC rC mix
   have mC:m≤2*ord x Q₀:=by linarith only[mt,c0]
   have deep (hh:ord x Q₀<m):shiftedV y≠0∧ord x (shiftedV y)=1-m∧
     (shiftedP y=0∨(m+1)/2+1≤ord x (shiftedP y)):=by
    obtain ⟨vn,vo⟩:=vs (by linarith only[hh,qC,c0])
    exact ⟨vn,vo,ps⟩
   have bonus (ne:c₀≠0):c₀=1∧i₀=0∧ord x a=1∧2≤ord x b-1∧m+4≤2*ord x Q₀:=by
    have jk:D.k j=3:=by by_contra hn;exact ne (credit.trans (if_neg hn))
    have cv:c₀=1:=credit.trans (if_pos jk)
    refine ⟨cv,low,?_,?_,by linarith only[mt,cv]⟩
    ·dsimp only[a]
     rw[ix,extended_polynomial_order,← eq_rootMultiplicity_map (jK).injective,
        (B6407HighThreeProfile.order_three_fibre j jk (primitive j)).2.2.2]
     norm_num
    ·dsimp only[b]
     rw[ix,extended_polynomial_order,← eq_rootMultiplicity_map (jK).injective]
     have v:=(le_rootMultiplicity_iff bn).mpr (B6407HighThreeProfile.native_middle_contact (D:=D) j)
     rw[jk] at v
     omega
   have b1:1≤ord x b:=by
    dsimp only[b]
    rw[ix,extended_polynomial_order,← eq_rootMultiplicity_map (jK).injective]
    have d:=(rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site j hi)
    omega
   obtain ⟨ad,bd⟩:=native_high_shifted_contacts s j (cap j)
   have ad':rationalDerivative (a*shiftedV y)=0∨0≤ord x (rationalDerivative (a*shiftedV y)):=by
    dsimp only[a,shiftedV]
    rw[← map_mul,rationalDerivative_extend,ix]
    exact extended_order_at_least _ _ 0 (ad.imp_right ((by positivity:(0:ℤ)≤↑(2*D.k j-4:ℕ)).trans ·))
   have bd':rationalDerivative (b*shiftedV y)=0∨2*(1-i₀)≤ord x (rationalDerivative (b*shiftedV y)):=by
    dsimp only[b,shiftedV]
    rw[low,← map_mul,rationalDerivative_extend,ix]
    have d:(2:ℤ)≤↑(2*D.k j-2:ℕ):=by omega
    exact extended_order_at_least _ _ 2 (bd.imp_right (d.trans ·))
   exact row 1 m y me (by rw[low]; omega) (Or.inl low) (by rw[low]; linarith only[b1]) m0 mC
    (by simpa only [low,mul_zero,sub_zero] using kC)
    (by simpa only [low,mul_zero,add_zero] using uC)
    (by simpa only [low,sub_zero] using deep) bonus ad' bd'
  ·have low:i₀=1:=by
    unfold i₀ squarePolarAllowance
    apply if_pos
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   have credit:c₀=0:=by rw[show c₀=alphaThreeCredit D x from rfl,cr,if_neg (by omega)]
   exact off 1 me low (Or.inr rfl) credit
 ·have me:ord x M=0:=square_polar_order_locator_exterior x loc
  have low:i₀=0:=by
   unfold i₀ squarePolarAllowance
   apply if_neg
   intro h
   obtain ⟨i,_,e⟩:=Finset.mem_map.mp h
   exact loc ⟨i,e.symm⟩
  exact off 0 me low (Or.inl rfl) (alphaThreeCredit_exterior D x loc)
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
end Batch68FirstPlaces6430
