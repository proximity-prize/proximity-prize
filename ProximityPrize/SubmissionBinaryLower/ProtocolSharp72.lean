import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinGraded69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64ProtocolSharp72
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
private theorem source_prefix0:affineMoments 1048575 3806 23064 3807 = ![7248528,18391931712,0,19285310598944544,55054740432336936984,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_prefix1:affineMoments 1048575 3806 23064 23065 = ![80554105,1003289016310,0,1052023631599103350,16306034131624565975185,0,0,0]:=by
 apply extendPairReceipt 1048575 3806 23064 3807 9629 0 3806 0 3807 0 0 (by decide) _ _ source_prefix0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source_moments:affineMoments 1048575 3806 23064 26871 = ![87796923,1179529715109,9192344447,1236825203964820602,20808953464991434479726,240655868323965804413,229507564611369,17495332285761]:=by
 apply extendPairReceipt 1048575 3806 23064 23065 1903 1 3805 2 3805 2 (-2) (by decide) _ _ source_prefix1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactor_prefix0:affineMoments 1048575 3805 23060 3806 = ![7244721,18377442270,0,19270117339544115,54996914887058904210,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactor_prefix1:affineMoments 1048575 3805 23060 23060 = ![80515818,1002591457536,0,1051292189017143390,16291153378694874941655,0,0,0]:=by
 apply extendPairReceipt 1048575 3805 23060 3806 9627 0 3805 0 3806 0 0 (by decide) _ _ cofactor_prefix0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactor_prefix2:affineMoments 1048575 3805 23060 23061 = ![80519623,1002679200836,0,1051384194440703780,16293275023762177535055,0,0,0]:=by
 rw[show (23061:ℕ)=23060+1 by decide,momentsNext,cofactor_prefix1]
 decide +kernel
private theorem cofactor_prefix3:affineMoments 1048575 3805 23060 26865 = ![87758635,1178795915380,9185097824,1236055760030718140,20792224129502279338220,240422803234370661565,229285296183100,17476940361660]:=by
 apply extendPairReceipt 1048575 3805 23060 23061 1902 1 3805 2 3803 2 (-2) (by decide) _ _ cofactor_prefix2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 3805 23060 26866 = ![87758636,1178795942245,9185101629,1236055788200681710,20792224886288350646270,240422910421082045415,229285398404425,17476954839685]:=by
 rw[show (26866:ℕ)=26865+1 by decide,momentsNext,cofactor_prefix3]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,597,10789777135,240,214,428351,6135901380,(if q=1 then 16923581363 else 30780337786),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 7634 38298 40461872076 156174000 q (967279320*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_5552_2820:rankKerD 7634 3806=175746619356∧localMoment 7634 3806=1137786221726869:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5551_2819:rankKerD 7633 3805=175659286396∧localMoment 7633 3805=1137036912591008:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5552_2819:rankKerD 7634 3805=175710147855∧localMoment 7634 3805=1137480415252665:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5550_2819:rankKerD 7632 3805=175608432548∧localMoment 7632 3805=1136593526118877:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6903_2820:rankKerD 7636 3806=175848388037∧localMoment 7636 3806=1138673808860161:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6901_2819:rankKerD 7634 3805=175710147855∧localMoment 7634 3805=1137480415252665:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6840_2820:rankKerD 9418 3806=278625481280∧localMoment 9418 3806=2128683536541157:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6838_2819:rankKerD 9416 3805=278436505776∧localMoment 9416 3805=2126767509748365:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8246_2820:rankKerD 9630 3806=292461724350∧localMoment 9630 3806=2275087539261885:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8243_2819:rankKerD 9627 3805=292200252473∧localMoment 9627 3805=2272366126462342:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B64ProtocolSharp72

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64ProtocolSharp72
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
 30035611855-3568*(n₀+n₁)+424*n₃-3568*E+4*N
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3806:ℤ)*(T+1)-q*(localMoment m 3806) -
  ((rankKerD (m-k) 3805:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 3805))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=967119468*q
 (W+1)*((T+1)*87796923-q*1179529715109-h*9192344447) -
  (T+1)*1236825203964820602+q*20808953464991434479726+h*240655868323965804413 -
  tau*((T+1)*9192344447-q*229507564611369-h*17495332285761)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=967119468*q
 (W-WF+2)*((T-H+1)*87758636-q*1178795942245-h*9185101629) -
  (T-H+1)*1236055788200681710+q*20792224886288350646270+h*240422910421082045415 -
  tau*((T-H+1)*9185101629-q*229285398404425-h*17476954839685)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N:ℤ):ℤ:=
 let T:ℕ:=967119468*q
 n₀*localCost q T H 7634 0 +
 n₁*localCost q T H 7634 1 +
 (E-N)*localCost q T H 7634 2 +
 N*localCost q T H 7636 2 +
 nᵣ*localCost q T H 9418 2 +
 n₃*localCost q T H 9630 3 +
 nᵣ*((feeRows 9418 3806 1784 23064)*((T:ℤ)+3806*H+1)-583706047484*q) +
 N*(7616*((T:ℤ)+1)+204748550*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E N
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*26870+3806*tau≤affineWeight n₀ n₁ n₃ E N ∧
 1048575*26865+3805*tau≤affineWeight n₀ n₁ n₃ E N-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau N:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau) (ht:0≤t)
  (ec:E+3*n₃≤268799) (small:0≤N) (nt:N≤32000)
  (tight:1000*t+1317*(n₀+n₁)≤318477000+1145*n₃) (dt:tau≤t)
  (room:0≤(901326774:ℤ)-t-3806*tau+4*N-3568*n₀-3568*n₁+11128*n₃)
  (row:2897151088037≤10000000*t+23180823*n₀+11589552*n₁-10680301*n₃+15*E-825342*tau+3550*N):
  AffinePassH41 q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;linarith only[room,ec,ht,tight,dt,hv,small]
 ·unfold affineWeight;linarith only[room,ec,hz]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    local_5552_2820.1,local_5552_2820.2,local_5551_2819.1,local_5551_2819.2,local_5552_2819.1,local_5552_2819.2,local_5550_2819.1,local_5550_2819.2,local_6903_2820.1,local_6903_2820.2,local_6901_2819.1,local_6901_2819.2,local_6840_2820.1,local_6840_2820.2,local_6838_2819.1,local_6838_2819.2,local_8246_2820.1,local_8246_2820.2,local_8243_2819.1,local_8243_2819.2] <;>
   linarith only[small,nt,row,hn0,hn1,hv,he,hz,ec,ht,room]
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

end ProximityPrize.SubmissionBinaryLower.B64ProtocolSharp72

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64ProtocolSharp72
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
theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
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
theorem excTwo_eq_exceptions {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(B6407LabelAlphabet.exceptions f).card:=rfl
theorem excTwo_card_eq {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
theorem thin_le65 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):thinTwos46 f ⊆ excTwo f:=by
 intro i hi
 obtain ⟨k,ex,_⟩:=mem_thinTwos46.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩

theorem thinTotalSum (w₀ n:ℕ):
   (∑ j∈Finset.range n,(((w₀:ℤ)+2*j+1)))=(n:ℤ)*(w₀+n):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
theorem thinExtraSum (w₀ J₀ n:ℕ):
   (∑ j∈Finset.range n,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=
     (n:ℤ)*(w₀+n)*(J₀+1)+(n:ℤ)*(n-1)*(3*(w₀:ℤ)+1+4*n):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
theorem tail_debt_general (w₀ J₀:ℕ) (hj:1≤J₀) {U:Type} (E:Finset U) (T H:ℕ) (ht:H≤T) (b:ℕ) (cost extra:ℤ)
 (cs:(b:ℤ)*(w₀+b)=cost) (es:(b:ℤ)*(w₀+b)*(J₀+1)+(b:ℤ)*(b-1)*(3*(w₀:ℤ)+1+4*b)=extra):
  (Fintype.card (ExceptionalRows49 ↥(E) w₀ J₀ T H (fun _=> b)):ℤ) -
   Fintype.card (ExceptionalColumns49 ↥(E) w₀ J₀ T H (fun _=> b) (fun _=>1)) ≤
   ((E).card:ℤ)*(cost*((T:ℤ)+1)+extra*H):=by
 have single:
   (∑ i:Fin b,(((testBox49 w₀ J₀ T H i.val).card:ℤ)-(auxBox49 w₀ J₀ T H 1 i.val).card)) ≤
    cost*((T:ℤ)+1)+extra*H:=by
  have c: (∑ j∈Finset.range b,((w₀:ℤ)+2*j+1))=cost:=by rw[thinTotalSum,cs]
  have d: (∑ j∈Finset.range b,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=extra:=by rw[thinExtraSum,es]
  rw[← c,← d,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1≤J₀+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have h0:0≤((w₀:ℤ)+2*(i:ℕ)+1)*H:=by positivity
  linarith only[h0]
 have all:=(mul_le_mul_of_nonneg_left single (Int.ofNat_zero_le (E).card))
 simp only[ExceptionalRows49,ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,
   Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_sum,Nat.cast_mul]
 rw[Finset.sum_sub_distrib,mul_sub] at all
 exact all
theorem tail_debt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 3806 26880 T H (fun _=> 2)):ℤ) -
   Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 3806 26880 T H (fun _=> 2) (fun _=>1)) ≤
   ((thinTwos46 f).card:ℤ)*(7616*((T:ℤ)+1)+204748550*H):=by
 exact tail_debt_general 3806 26880 (by decide) (thinTwos46 f) T H ht 2 _ _ (by norm_num) (by norm_num)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(7634*A+1784*(regular f).card+1996*(three f).card+2*(thinTwos46 f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 7634+(if i∈regular f then 1784 else 0)+(if i∈three f then 1996 else 0)+(if i∈thinTwos46 f then 2 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1784 else 0)+(if i∈thinTwos46 f then 2 else 0)
theorem weight_affine (nr n₀ n₁ n₃ E N:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(7634*1477140+1784*nr+1996*n₃+2*N)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E N:=by
 have po:1≤2*(7634*1477140+1784*nr+1996*n₃+2*N):=by omega
 zify [po];unfold affineWeight;omega
theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*7634 else 0) +
    (if i∈regular f then 2*1784 else 0) +
    (if i∈three f then 2*1996 else 0) +
    (if i∈thinTwos46 f then 2*2 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈thinTwos46 f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈thinTwos46 f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1477140:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1477140≤a)=>
  (by omega:2*(7634*1477140+1784*r+1996*t+2*e)-1 <
   a*(2*7634)+r*(2*1784)+t*(2*1996)+e*(2*2)))
  Az.card (regular f).card (three f).card (thinTwos46 f).card many
theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (7634+r+t+e) k 3806≤l+2*r):
  (2*7634:ℤ)+2*(t:ℤ)+2*(e:ℤ)+3806*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
theorem cleaned_weight_numeric (w wf nr nt ne:ℕ) (h1:wf≤5660000) (h2:ne≤32000 ∧ nt≤89600)
  (h3:w+2*1784*nr≤2*(7634*1477140+1784*nr+1996*nt+2*ne)-1+3806*(wf-1048574)):
  w≤40461872076:=by
 have up : wf-1048574≤4611426 := Nat.sub_le_sub_right h1 1048574
 have top : w+2*1784*nr≤2*(7634*1477140+1784*nr+1996*nt+2*ne)+3806*4611426 :=
  h3.trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left 3806 up))
 linarith only [top,h2.1,h2.2]
theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5660000) (charge:(thinTwos46 f).card≤32000 ∧ (three f).card≤89600)
  (wt:weightedSupportDegree Q wY+2*1784*(regular f).card≤weight f+3806*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤40461872076:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477140:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ hi charge wt
theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(thinTwos46 f).card≤32000)
  (wt:weightedSupportDegree Q wY+2*1784*(regular f).card≤weight f+3806*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 3806≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 3568 else 0))
  (gapHi:G_val f.WF f.k Az<41001):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7634:ℤ)*((Az.card:ℤ)-(A:ℤ))≤156174000:=by
 classical
 have site (i:I):
   (15268:ℤ)+(if i∈three f then (3992:ℤ) else 0)+(if i∈thinTwos46 f then (4:ℤ) else 0)+3806*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1784 else 0) (if i∈three f then 1996 else 0)
   (if i∈thinTwos46 f then 2 else 0)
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
 have wI:(weightedSupportDegree Q wY:ℤ)+3568*((regular f).card:ℤ) ≤
   2*(7634*1477140+1784*((regular f).card:ℤ)+1996*((three f).card:ℤ)+2*((thinTwos46 f).card:ℤ))-1+3806*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(7634*1477140+1784*(regular f).card+1996*(three f).card+2*(thinTwos46 f).card):=
   (fun r t e=> (by omega:1≤2*(7634*1477140+1784*r+1996*t+2*e))) _ _ _
  have hW:(weight f:ℤ)=2*(7634*1477140+1784*((regular f).card:ℤ)+1996*((three f).card:ℤ)+2*((thinTwos46 f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477140:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤41000:=by omega
 have hEC:((thinTwos46 f).card:ℤ)≤32000:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ thinTwos46 f).card:ℤ):=by positivity
 change _-_+2*(7634:ℤ)*((Az.card:ℤ)-(1477140:ℕ))≤(156174000:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 7634 0 +
   (count f.k 1:ℤ)*localCost q T H 7634 1 +
   ((exceptionalCount f:ℤ)-(thinTwos46 f).card)*localCost q T H 7634 2 +
   ((thinTwos46 f).card:ℤ)*localCost q T H 7636 2 +
   ((regular f).card:ℤ)*localCost q T H 9418 2 +
   (count f.k 3:ℤ)*localCost q T H 9630 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 7634 0 else 0) +
   (if i∈s1 then localCost q T H 7634 1 else 0) +
   (if i∈s2e then localCost q T H 7634 2 else 0) +
   (if i∈thinTwos46 f then localCost q T H 7636 2 - localCost q T H 7634 2 else 0) +
   (if i∈s2r then localCost q T H 9418 2 else 0) +
   (if i∈s3 then localCost q T H 9630 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉excTwo f):i∉thinTwos46 f:=fun hi=>ne (thin_le65 f hi)
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈thinTwos46 f <;> simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth,hx] <;> ring
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[excTwo_card_eq]; unfold count; ring
theorem sum_int_sub {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
theorem enum_finset (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
theorem regular_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=9418∧missDepth f i=1784:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ thinTwos46 f:=fun he=> fibre.2 (Finset.mem_filter.mp (thin_le65 f he)).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈thinTwos46 f):f.k i=2∧exceptional f i∧missDepth f i=2:=by
 have fibre:=(Finset.mem_filter.mp (thin_le65 f h)).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤11416:=by
 unfold primaryDepth;split_ifs<;>omega
theorem partition_counts {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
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
theorem three_mem {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤967119468*q:=by
 rcases hq with rfl | rfl<;>omega
theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5660000):
  wf≤2*(7634*1477140+1784*r+1996*t+2*e)-1:=by omega
theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(23064+3806)+h*3806≤967119468*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(23064+3806-5)+h*3805≤967119468*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤11416):
  q*(3806+2*pd)≤967119468*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤11416):
  q*(3805+2*(pd-k))≤967119468*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤967119468*q+3806*H):d≤967279320*q:=by
 rcases hq with rfl | rfl<;>omega
theorem card_graded_congr {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
theorem sum_test_card48 {n b:ℕ} (a:Fin n→ℕ) (s v J q T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (B6402RegularSystem.TightTests (a j) s v J q T)) =
  n*Fintype.card (B6402RegularSystem.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]

end ProximityPrize.SubmissionBinaryLower.B64ProtocolSharp72

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64ProtocolSharp72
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
theorem payment_of_affine_H41 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5660000) (n3:(three f).card≤89600)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<41001)
  (hexc:(thinTwos46 f).card≤32000)
  (pass:AffinePassH41 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (thinTwos46 f).card):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=967119468*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (thinTwos46 f).card:=by
  unfold weight;have hA:A=1477140:=rfl
  rw[hA,h3];exact weight_affine (regular f).card _ _ _ _ _ part
 have roomS:1048575*(23064+3806)+3806*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477140:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(23064+3806-5)+3805*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(23064+3806)+h*3806≤T+1:=sr_bound_aux hq height hseed
 have cr:q*(23064+3806-5)+h*3805≤T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 3806 q T 23064 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 3806 q T 23064 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 3806 q T 23064 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 3805 q (T-H) 23060 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 3805 q (T-H) 23060 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 3805 q (T-H) 23060 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 3806 q T 23064 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 3805 q (T-H) 23060 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 3806 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 3805 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(3806+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(3805+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 3806 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 3805 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 3805 q (T-H) 23060 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*((feeRows 9418 3806 1784 23064)*((T:ℤ)+3806*H+1)-583706047484*q)+
    ((thinTwos46 f).card:ℤ)*(7616*((T:ℤ)+1)+204748550*H)) <
   rectangleDimension 1048575 (weight f) 3806 q T 23064 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.TightTests 9418 3806 1784 23064 q (T+3806*H)):ℤ) =
   (feeRows 9418 3806 1784 23064:ℤ)*((T:ℤ)+3806*H+1)-583706047484*q:=by
  have hc:q*(23064+4*3806)≤T+3806*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=B6402RegularSystem.card_tight_tests 9418 3806 1784 23064 q (T+3806*H) (by decide) (by decide) hc
  have tm:B6402RegularSystem.tightRegJSum6 9418 3806 1784 23064=3502236284904:=by decide
  rw[tm] at ct
  generalize Fintype.card (B6402RegularSystem.TightTests 9418 3806 1784 23064 q (T+3806*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=tail_debt f T H hT
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3806 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.TightTests 9418 3806 1784 23064 q (T+3806*H)) +
    Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 3806 26880 T H (fun _=> 2)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 3805 q (T-H) 23060 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3806 q T 23064 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3805 q (T-H))) +
    Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 3806 26880 T H (fun _=> 2) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 let e:↥(thinTwos46 f)→I:=Subtype.val
 have emem (i:↥(thinTwos46 f)):e i∈thinTwos46 f:=i.property
 have eonto (i:I) (hi:i∈thinTwos46 f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(thinTwos46 f)):∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 1 H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Fibre K)^r*L:=by
  exact thin_fibre46 f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3806 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.TightTests (primaryDepth f (r j)) 3806 1784 23064 q (T+3806*H))) +
    Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 3806 26880 T H (fun _=> 2)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3805 q (T-mixed q f.F) 23060 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3806 q T 23064 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3805 q (T-H))) +
    Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 3806 26880 T H (fun _=> 2) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.TightTests (primaryDepth f (r j)) 3806 1784 23064 q (T+3806*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.TightTests 9418 3806 1784 23064 q (T+3806*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3805 q (T-mixed q f.F) 23060 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 3805 q (T-H) 23060 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1784:ℕ)=1784:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1784=missDepth f i)∨(∃ j,e j=i∧2=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈thinTwos46 f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_clearedThin69
  (J:=23064) (JB:=26880) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1784 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1784) (fun _=> 2) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=>1) (fun _=> by decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤967279320*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge: (thinTwos46 f).card≤32000 ∧ (three f).card≤89600:=⟨hexc,n3⟩
 have qw:weightedSupportDegree Q wY≤40461872076:=cleaned_weight hi hcharge wt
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
    2*(7634:ℤ)*((Az z).card-(A:ℤ))≤156174000:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 7634 38298 (967279320*q) 40461872076 156174000
   (priceWitness q) (priced q hq) proper (qcap.trans (by decide)) upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost

end ProximityPrize.SubmissionBinaryLower.B64ProtocolSharp72


namespace ProximityPrize.SubmissionBinaryLower.B64ProtocolSharp72
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6407NativeLabelAssembly B6407MixedTotal B6407GateOrdinary B6407HybridP64
open B6401FactorBound (G_val)
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem linear_gap72 {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {p:K[X]} {a:Finset I}
    (d:NativeAt f z p a) (cap:∀ i,f.k i≤3)
    (bound:((f.WF:ℤ)-5242874)+4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ)≤278120):
    G_val f.WF f.k a<41001:=by
 classical
 have many:A≤a.card:=d.fitSet ▸ d.D.hAz_card
 have Aeq:A=1477140:=rfl
 rw[Aeq] at many
 have sumk:a.card=(a.filter fun i=>f.k i=0).card+(a.filter fun i=>f.k i=1).card+
    (a.filter fun i=>f.k i=2).card+(a.filter fun i=>f.k i=3).card:=by
  simpa using sum_by_k a f.k cap (fun _=>1)
 have small (j:ℕ):(a.filter fun i=>f.k i=j).card≤count f.k j:=by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
 have hd:count f.k 3≤(a.filter fun i=>3≤f.k i).card:=by
  apply Finset.card_le_card
  intro i hi
  have eq:f.k i=3:=(Finset.mem_filter.mp hi).2
  refine Finset.mem_filter.mpr ⟨?_,eq.ge⟩
  rw[← d.fitSet]
  apply d.forcedFits i
  rw[d.orders]
  exact eq
 have hw:(wY-1:ℕ)=1048574:=by decide
 unfold G_val
 rw[hw]
 have c₀:=small 0
 have c₁:=small 1
 have c₃:=small 3
 omega

end ProximityPrize.SubmissionBinaryLower.B64ProtocolSharp72
