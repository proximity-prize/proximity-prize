import ProximityPrize.SubmissionBinaryLower.BlockCrossExtraMoments501
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order
import ProximityPrize.SubmissionBinaryLower.Z43Native

set_option Elab.async false
section Batch68BlockZ50Interpolation
set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6450Supplement1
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
private theorem tail_col_sum:(∑ i∈Finset.range 1,((3024:ℤ)+3*i+1))=3025:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 1,((3024:ℤ)+3*i+1)*(2*(i:ℤ)+23847+5*i+1))=72140200:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows (Fin n) 3024 23847 T H (fun _=> 1)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 3024 23847 T H (fun _=> 1) (fun _=> 2)) ≤
   n*(6050*((T:ℤ)+1)+72140200*H):=by
 have single:
   (∑ i:Fin 1,(((testBox 3024 23847 T H i.val).card:ℤ)-(auxBox 3024 23847 T H 2 i.val).card)) ≤
    6050*((T:ℤ)+1)+72140200*H:=by
  have hsum:(∑ i∈Finset.range 1,((3024:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(23847+5*(i:ℤ)+1)*H)) =
    6050*((T:ℤ)+1)+72140200*H:=by
   have hsplit:(∑ i∈Finset.range 1,((3024:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(23847+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((3024:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((3024:ℤ)+3*i+1)*(2*(i:ℤ)+23847+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤23847+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((3024:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 3024 23847 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((testBox 3024 23847 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 3024 23847 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((auxBox 3024 23847 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(7200*A+1440*(regular f).card+1800*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 7200+(if i∈regular f then 1440 else 0)+(if i∈three f then 1800 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1440 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (27315221759:ℤ)-2880*(n₀+n₁)+720*n₃-2878*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3024:ℤ)*(T+1)-q*(localMoment m 3024) -
  ((rankKerD (m-k) 3023:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 3023))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=661291687*q
 (W+1)*((T+1)*62982188-q*750952370468-h*4611151944) -
  (T+1)*787429786650157788+q*11825581339916494246968+h*107994019468049529444 -
  tau*((T+1)*4611151944-q*102991230885312-h*6973213955400)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=661291687*q
 (W-WF+2)*((T-H+1)*62949270-q*750402507750-h*4606579656) -
  (T-H+1)*786853214431869360+q*11814516420731430620970+h*107865199103708070612 -
  tau*((T-H+1)*4606579656-q*102868378082064-h*6963996223800)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=661291687*q
 n₀*localCost q T H 7200 0 +
 n₁*localCost q T H 7200 1 +
 nₑ*localCost q T H 7201 2 +
 nᵣ*localCost q T H 8640 2 +
 n₃*localCost q T H 9000 3 +
 nᵣ*(feeRows 8640 3024 1440 20823)*((T:ℤ)+3024*H+1) +
 nₑ*(6050*((T:ℤ)+1)+72140200*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(20823+3024)+3024*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(20823+3024-5)+3023*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤510260) (ec:E+3*n₃≤255599)
  (tight42:1000*t+1317*(n₀+n₁)≤315700000+1145*n₃) (upper:t≤408626) (ht:tau≤t)
  (row:291820*1000000≤1000000*t+2476003*n₀+1237926*n₁-1146104*n₃-72630*tau+149*E):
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
    local_7200_3024.1,local_7200_3024.2,
    local_7200_3023.1,local_7200_3023.2,
    local_7201_3024.1,local_7201_3024.2,
    local_7199_3023.1,local_7199_3023.2,
    local_8640_3024.1,local_8640_3024.2,
    local_8638_3023.1,local_8638_3023.2,
    local_9000_3024.1,local_9000_3024.2,
    local_8997_3023.1,local_8997_3023.2] <;>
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
  ((2*(7200*1477460+1440*nr+1800*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(7200*1477460+1440*nr+1800*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*7200 else 0) +
    (if i∈regular f then 2*1440 else 0) +
    (if i∈three f then 2*1800 else 0) +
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
  (by omega:2*(7200*1477460+1440*r+1800*t+1*e)-1 <
   a*(2*7200)+r*(2*1440)+t*(2*1800)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (7200+r+t+e) k 3024≤l+2*r):
  (2*7200:ℤ)+2*(t:ℤ)+2*(e:ℤ)+3024*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem cleaned_weight_numeric (w wf nr nt ne:ℕ) (h1:wf≤5651500) (h2:ne+3*nt≤255599)
  (h3:w+2*1440*nr≤2*(7200*1477460+1440*nr+1800*nt+1*ne)-1+3024*(wf-1048574)):
  w≤35501392227:=by
 omega
private theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5651500) (charge:(excTwo f).card+3*(three f).card≤255599)
  (wt:weightedSupportDegree Q wY+2*1440*(regular f).card≤weight f+3024*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤35501392227:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477460:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ hi charge wt
private theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤255599)
  (wt:weightedSupportDegree Q wY+2*1440*(regular f).card≤weight f+3024*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 3024≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2880 else 0))
  (gapHi:G_val f.WF f.k Az<75501):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7200:ℤ)*((Az.card:ℤ)-(A:ℤ))≤228823198:=by
 classical
 have site (i:I):
   (14400:ℤ)+(if i∈three f then (3600:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+3024*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1440 else 0) (if i∈three f then 1800 else 0)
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
 have wI:(weightedSupportDegree Q wY:ℤ)+2880*((regular f).card:ℤ) ≤
   2*(7200*1477460+1440*((regular f).card:ℤ)+1800*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+3024*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(7200*1477460+1440*(regular f).card+1800*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(7200*1477460+1440*r+1800*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(7200*1477460+1440*((regular f).card:ℤ)+1800*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477460:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤75500:=by omega
 have hEC:((excTwo f).card:ℤ)≤255599:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(7200:ℤ)*((Az.card:ℤ)-(1477460:ℕ))≤(228823198:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 7200 0 +
   (count f.k 1:ℤ)*localCost q T H 7200 1 +
   (exceptionalCount f:ℤ)*localCost q T H 7201 2 +
   ((regular f).card:ℤ)*localCost q T H 8640 2 +
   (count f.k 3:ℤ)*localCost q T H 9000 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 7200 0 else 0) +
   (if i∈s1 then localCost q T H 7200 1 else 0) +
   (if i∈s2e then localCost q T H 7201 2 else 0) +
   (if i∈s2r then localCost q T H 8640 2 else 0) +
   (if i∈s3 then localCost q T H 9000 3 else 0):=by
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=8640∧missDepth f i=1440:=by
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
  primaryDepth f i≤10441:=by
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
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤661291687*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5651500):
  wf≤2*(7200*1477460+1440*r+1800*t+1*e)-1:=by omega
private theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(20823+3024)+h*3024≤661291687*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(20823+3024-5)+h*3023≤661291687*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤10441):
  q*(3024+2*pd)≤661291687*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤10441):
  q*(3023+2*(pd-k))≤661291687*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤661291687*q+3024*H):d≤661418695*q:=by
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
 let T:=661291687*q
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
 have roomS:1048575*(20823+3024)+3024*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477460:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(20823+3024-5)+3023*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(20823+3024)+h*3024≤T+1:=sr_bound_aux hq height hseed
 have cr:q*(20823+3024-5)+h*3023≤T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 3024 q T 20823 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 3024 q T 20823 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 3024 q T 20823 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 3023 q (T-H) 20819 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 3023 q (T-H) 20819 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 3023 q (T-H) 20819 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 3024 q T 20823 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 3023 q (T-H) 20819 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 3024 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 3023 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(3024+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(3023+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 3024 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 3023 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 3023 q (T-H) 20819 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 8640 3024 1440 20823)*((T:ℤ)+3024*H+1) +
    (exceptionalCount f:ℤ)*(6050*((T:ℤ)+1)+72140200*H)) <
   rectangleDimension 1048575 (weight f) 3024 q T 20823 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.Tests 8640 3024 1440 20823 (T+3024*H)):ℤ) =
   (feeRows 8640 3024 1440 20823:ℤ)*((T:ℤ)+3024*H+1):=by
  rw[B6402RegularSystem.card_tests 8640 3024 1440 20823 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[excTwo_card_eq])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3024 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 8640 3024 1440 20823 (T+3024*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 3024 23847 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 3023 q (T-H) 20819 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3024 q T 20823 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3023 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 3024 23847 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 obtain ⟨e,emem,eonto⟩:=enum_finset (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3024 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 3024 1440 20823 (T+3024*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 3024 23847 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3023 q (T-mixed q f.F) 20819 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3024 q T 20823 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3023 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 3024 23847 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 3024 1440 20823 (T+3024*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 8640 3024 1440 20823 (T+3024*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3023 q (T-mixed q f.F) 20819 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 3023 q (T-H) 20819 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1440:ℕ)=1440:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1440=missDepth f i)∨(∃ j,e j=i∧1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_cleared
  (J:=20823) (JB:=23847) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1440 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1440) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤661418695*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤255599:=by
  rw[excTwo_eq_exceptions,h3]
  have he:count f.k 3=(B6407LabelAlphabet.forced f).card:=by unfold count B6407LabelAlphabet.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold B6407LabelAlphabet.charge at ch
  omega
 have qw:weightedSupportDegree Q wY≤35501392227:=cleaned_weight hi hcharge wt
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
    2*(7200:ℤ)*((Az z).card-(A:ℤ))≤228823198:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 7200 32919 (661418695*q) 35501392227 228823198
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.B6450Supplement1
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402ExceptionalSupport
open B6402ExceptionalSystem hiding Aux
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open P64LineOrder B6402InterpolationPrice B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (BadRows)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem interpolate_with_exterior_rows6411Z50 {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth regularPrimary:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B→ Fibre K) (db:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
  {A : Type*} [Fintype A] (externalRows : Global K w W s q T →ₗ[K] (A → K))
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)))+
    Fintype.card (ExceptionalRows49 B s JB T H exceptionalDepth)+Fintype.card A+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns49 B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),externalRows u=0 ∧
   resultant F (source q T u) 1 s≠0∧(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s≤2*l+j → j≤ J+4*s →
    ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)→ K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ExceptionalColumns49 B s JB T H exceptionalDepth db→ K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)→ K) :=
  LinearMap.pi (fun i =>
   (B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i : B) : C→ₗ[K] ACols49 K s JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs49 K s JB T H (exceptionalDepth i) :=
  (B6402ExceptionalInterpolation.tests49 (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](ExceptionalRows49 B s JB T H exceptionalDepth→ K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=(primaryRows.prod (regularRows.prod BRows)).prod (externalRows.comp sourceRead)
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H :=
  B6402LocalInput.Sharp.shifted_factor49 (by omega) _ _ (hy (bad r)) fc F heq height fdeg slope (bad0 r) j
 have unique:∀ u,rows u=0 → out u=0 → u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ both eu
  have eq:=congrArg Prod.fst both
  have p:primary primaryOrder orders x y fc (gradedNative d w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:gradedNative d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (gradedNative d w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change B6402ExceptionalInterpolation.tests49 (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=B6402ExceptionalInterpolation.unique_aux49 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K ((Rows K primaryOrder s q T ×
    (((r:R)→ B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)→ K)×(ExceptionalRows49 B s JB T H exceptionalDepth→ K))) × (A → K))+
    Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (seedDegree d)→ K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 obtain ⟨co,inj⟩:=gradedBad_inj dn dp w W s q T J hw F hirr.ne_zero slope inv cap
 obtain ⟨⟨⟨u,v⟩,z⟩,both,notBad⟩:=exists_outside_bad rows out _ co inj unique sz
 let U':=gradedNative d w W s q T J u
 have zero:=congrArg Prod.fst both
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=graded_proper dn dp w W s q T J hw F hirr hirrK slope inv u notBad
 have cap':=(gradedSource_bounds dn dp w W s q T J hw u).2.2.2.2
 have r:=reconstructed_native dn dp w W s q T J hw u
 refine ⟨U',v,congrArg Prod.snd both,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_⟩
 ·exact kernel_contact primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0 :=
   congrFun er i
  exact B6402RegularSystem.tests_zero F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change B6402ExceptionalInterpolation.tests49 (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=by
   rcases hJB with h | h
   ·exact (shifted_source49 hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   ·exact (shifted_graded_native49 dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
  exact B6402ExceptionalInterpolation.detects49 (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
end
end Batch68BlockZ50Interpolation

section Batch68BlockZ50Capture
set_option linter.all false

section UnitGroupOfReceiverPoleCount6411
set_option autoImplicit false
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option maxHeartbeats 900000
theorem seed_pencil_generic_denominator6411 {L:Type*} [Field L] [IsAlgClosed L]
  {κ:Type*} [DecidableEq κ] (S:Finset κ) (t:κ → L) (inj:Function.Injective t)
  (D U V:L[X]) (dn:D≠0) (primitive:∀ x:L,D.eval x=0 → U.eval x≠0∨V.eval x≠0)
  (a c:κ → L[X]) (identity:∀ z∈S,(U+C (t z)*V)*a z=D*c z) :
  ∃ E:Finset κ,E⊆S∧E.card≤ D.natDegree ∧
   ∀ z∈S,z∉E → IsCoprime D (U+C (t z)*V)∧D∣a z:=by
 classical
 let roots:=D.roots.toFinset
 let bad:=roots.image (fun x => -U.eval x/V.eval x)
 let E:=S.filter fun z => t z∈bad
 have ecard:E.card≤ bad.card:=Finset.card_le_card_of_injOn t
  (fun _ hz => (Finset.mem_filter.mp hz).2) (Set.injOn_of_injective inj)
 refine ⟨E,Finset.filter_subset _ _,ecard.trans ((Finset.card_image_le).trans
   ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))),?_⟩
 intro z hz good
 have cop:IsCoprime D (U+C (t z)*V):=by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L _ _).mpr
  intro x
  simp only[aeval_def,Algebra.algebraMap_self,eval₂_id]
  by_cases root:D.eval x=0
  ·right
   intro zero
   have van:U.eval x+t z*V.eval x=0:=by simpa using zero
   have vn:V.eval x≠0:=by
    intro v
    rw[v,mul_zero,add_zero] at van
    exact (primitive x root).elim (fun u => u van) (fun n => n v)
   have bt:t z= -U.eval x/V.eval x:=(eq_div_iff vn).mpr (by linear_combination van)
   apply good
   apply Finset.mem_filter.mpr ⟨hz,?_⟩
   apply Finset.mem_image.mpr
   exact ⟨x,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots dn).mpr root),bt.symm⟩
  ·exact Or.inl root
 refine ⟨cop,cop.dvd_of_dvd_mul_left ?_⟩
 exact ⟨c z,identity z hz⟩
private theorem remove_common_factors {L:Type*} [Field L] [IsAlgClosed L]
  (D U V:L[X]) (dn:D≠0):∃ g d u v:L[X],g≠0∧d≠0∧D=g*d∧U=g*u∧V=g*v ∧
   ∀ x:L,d.eval x=0 → u.eval x≠0∨v.eval x≠0:=by
 classical
 obtain ⟨u',v',hu,hv,huv⟩:=extract_gcd U V
 let h:=gcd U V
 obtain ⟨d',h',hd,hh,hdh⟩:=extract_gcd D h
 let g:=gcd D h
 have gn:g≠0:=fun eq => dn (by simpa [g,eq] using hd)
 have d'n:d'≠0:=fun eq => dn (by simpa [eq] using hd)
 refine ⟨g,d',h'*u',h'*v',gn,d'n,hd,?_,?_,?_⟩
 ·change U=g*(h'*u'); rw[←mul_assoc,←hh]; exact hu
 ·change V=g*(h'*v'); rw[←mul_assoc,←hh]; exact hv
 intro x dx
 have elim1:=(Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L d' h').mp
  ((gcd_isUnit_iff_isRelPrime.mp hdh).isCoprime) x
 have elim2:=(Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L u' v').mp
  ((gcd_isUnit_iff_isRelPrime.mp huv).isCoprime) x
 simp only[aeval_def,Algebra.algebraMap_self,eval₂_id] at elim1 elim2
 let n:=elim1.resolve_left (not_not_intro dx)
 rw[eval_mul,eval_mul]
 exact elim2.imp (mul_ne_zero n) (mul_ne_zero n)
theorem seed_pencil_primitive_cap6411 {L:Type*} [Field L] [IsAlgClosed L]
  {κ:Type*} [DecidableEq κ] (S:Finset κ) (t:κ → L) (inj:Function.Injective t)
  (D U V:L[X]) (dn:D≠0) (max:ℕ) (many:D.natDegree< S.card)
  (a c:κ → L[X]) (an:∀ z∈S,a z≠0) (bound:∀ z∈S,(a z).natDegree≤ max)
  (identity:∀ z∈S,(U+C (t z)*V)*a z=D*c z) :
  ∃ (d u v:L[X]) (E:Finset κ),d≠0∧d.natDegree≤ max∧E⊆S∧E.card≤ d.natDegree ∧
   (∀ z∈S,(u+C (t z)*v)*a z=d*c z)∧(∀ z∈S,z∉E → IsCoprime d (u+C (t z)*v)∧d∣a z):=by
 classical
 obtain ⟨g,d,u,v,gn,dn',dd,uu,vv,prim⟩:=remove_common_factors D U V dn
 have rep (z:κ) (hz:z∈S):(u+C (t z)*v)*a z=d*c z:=by
  have h:=identity z hz
  rw[dd,uu,vv] at h
  apply mul_left_cancel₀ gn
  linear_combination h
 obtain ⟨E,sub,card,good⟩:=seed_pencil_generic_denominator6411 S t inj d u v dn' prim a c rep
 have le:d.natDegree≤ D.natDegree:=natDegree_le_of_dvd ⟨g,dd.trans (mul_comm _ _)⟩ dn
 have alive:∃ z∈S,z∉E:=by
  by_contra! dead
  have all:S⊆E:=fun _ hz => dead _ hz
  have hcard:=Finset.card_le_card all
  omega
 obtain ⟨z,hz,keep⟩:=alive
 exact ⟨d,u,v,E,dn',(natDegree_le_of_dvd (good z hz keep).2 (an z hz)).trans
  (bound z hz),sub,card,rep,good⟩
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
variable {K:Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 1200000
private lemma dFrob4 (p:K[X]):(p^4).derivative=0:=by
 rw[derivative_pow]
 have h2:(2:K)=0:=CharP.cast_eq_zero _ 2
 have h4:(4:K)=0:=by linear_combination 2*h2
 simp[h4]
private lemma expandReceiver (a c b t N:K[X]) (μ:K) (h:C μ*b^4=(a^3*(N*c)).derivative) :
  C μ*(b*t)^4=((a*t)^3*(N*(c*t))).derivative:=by
 rw[show (a*t)^3*(N*(c*t))=t^4*(a^3*(N*c)) by ring,derivative_mul,dFrob4,zero_mul,zero_add,←h]
 ring
theorem receiver_secant (a b c u v w x y z N:K[X]) (l m n μ:K) (hn:μ≠0)
  (r0:C μ*x^4=(a^3*(N*u)).derivative)
  (r1:C μ*y^4=(b^3*(N*v)).derivative)
  (r2:C μ*z^4=(c^3*(N*w)).derivative)
  (sec:C (l^4)*u*b*c+C (m^4)*v*c*a+C (n^4)*w*a*b=0) :
  C l*x*b*c+C m*y*c*a+C n*z*a*b=0:=by
 have f0:=expandReceiver a u x (b*c) N μ r0
 have f1:=expandReceiver b v y (c*a) N μ r1
 have f2:=expandReceiver c w z (a*b) N μ r2
 have cs (s:K) (h:K[X]):(C s*h).derivative=C s*h.derivative:=by simp
 have df:=congrArg Polynomial.derivative (show
   C (l^4)*((a*(b*c))^3*(N*(u*(b*c))))+
   C (m^4)*((b*(c*a))^3*(N*(v*(c*a))))+
   C (n^4)*((c*(a*b))^3*(N*(w*(a*b))))=0 by
  linear_combination (a*b*c)^3*N*sec)
 simp only[derivative_add,cs,derivative_zero] at df
 rw[←f0,←f1,←f2] at df
 simp only[map_pow] at df
 have frob (p q:K[X]):(p+q)^4=p^4+q^4:=by
  simpa using add_pow_char_pow p q 2 2
 have hpow:C μ*(C l*x*b*c+C m*y*c*a+C n*z*a*b)^4=0:=by
  simp only[frob,mul_pow]
  linear_combination df
 exact (pow_eq_zero_iff (by decide:4≠0)).mp ((mul_eq_zero.mp hpow).resolve_left (C_ne_zero.mpr hn))
theorem coprime_den_square {L:Type*} [Field L] (a b u d:L[X]) (an:a≠0)
  (q:a∣b^2) (cop:IsCoprime d u) (div:d∣a) (rep:u*a=d*b):d^2∣a:=by
 obtain ⟨g,ag⟩:=div
 have gn:g≠0:=fun hg => an (by simp[ag,hg])
 have dn:d≠0:=fun hd => an (by simp[ag,hd])
 have bg:b=g*u:=by
  apply mul_left_cancel₀ dn
  calc
   d*b=u*a:=rep.symm
   _=d*(g*u):=by rw[ag]; ring
 obtain ⟨k,hk⟩:=q
 have raw:d∣g*u^2:=by
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ gn
  calc
   g*(g*u^2)=(g*u)^2:=by ring
   _=b^2:=congrArg (fun p:L[X] => p^2) bg.symm
   _=a*k:=hk
   _=g*(d*k):=by rw[ag]; ring
 obtain ⟨l,hg⟩:=(cop.pow_right (n:=2)).dvd_of_dvd_mul_right raw
 exact ⟨l,by rw[ag,hg]; ring⟩
theorem raw_den_dvd_receiver_square (a c b N:K[X]) (μ:K) (hm:μ≠0)
  (h:C μ*b^4=(a^3*(N*c)).derivative):a∣b^2:=by
 classical
 have d2:a^2∣(a^3*(N*c)).derivative:=by
  rw[derivative_mul,derivative_pow]
  refine ⟨C (3:K)*a.derivative*(N*c)+a*(N*c).derivative,?_⟩
  ring
 rw[←h] at d2
 have unit:IsUnit (C μ:K[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr hm)
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[←pow_mul]
 exact unit.dvd_mul_left.mp d2
theorem coprime_den_cube (a b u d c N:K[X]) (μ:K) (hm:μ≠0) (an:a≠0)
  (h:C μ*b^4=(a^3*(N*c)).derivative)
  (cop:IsCoprime d u) (div:d∣a) (rep:u*a=d*b):d^3∣a:=by
 classical
 have sq:=coprime_den_square a b u d an (raw_den_dvd_receiver_square a c b N μ hm h) cop div rep
 obtain ⟨e,ae⟩:=sq
 have dn:d≠0:=fun hd => an (by simp[ae,hd])
 have en:e≠0:=fun he => an (by simp[ae,he])
 have be:b=d*e*u:=by
  apply mul_left_cancel₀ dn
  calc
   d*b=u*a:=rep.symm
   _=d*(d*e*u):=by rw[ae]; ring
 have ds:(d^6).derivative=0:=by
  rw[derivative_pow]
  have h2:(2:K)=0:=CharP.cast_eq_zero _ 2
  have h6:(6:K)=0:=by linear_combination 3*h2
  simp[h6]
 have extracted:C μ*(e*u)^4=d^2*(e^3*(N*c)).derivative:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 dn)
  calc
   d^4*(C μ*(e*u)^4)=C μ*b^4:=by rw[be]; ring
   _=(a^3*(N*c)).derivative:=h
   _=d^4*(d^2*(e^3*(N*c)).derivative):=by
    rw[ae,show (d^2*e)^3*(N*c)=d^6*(e^3*(N*c)) by ring,derivative_mul,ds,zero_mul,zero_add]
    ring
 have fac:e^2∣(e^3*(N*c)).derivative:=by
  rw[derivative_mul,derivative_pow]
  exact ⟨C (3:K)*e.derivative*(N*c)+e*(N*c).derivative,by ring⟩
 obtain ⟨k,hk⟩:=fac
 have step:d^2∣C μ*(e^2*(u^2)^2):=by
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 en)
  calc
   e^2*(C μ*(e^2*(u^2)^2))=C μ*(e*u)^4:=by ring
   _=d^2*(e^3*(N*c)).derivative:=extracted
   _=e^2*(d^2*k):=by rw[hk]; ring
 have unit:IsUnit (C μ:K[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr hm)
 have divide:d^2∣(e*(u^2))^2:=by
  rw[mul_pow]; exact unit.dvd_mul_left.mp step
 have du:=(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp divide
 obtain ⟨l,el⟩:=(cop.pow_right (n:=2)).dvd_of_dvd_mul_right du
 exact ⟨l,by rw[ae,el]; ring⟩
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
private theorem fourth_add (a b:K):(a+b)^4=a^4+b^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  ← pow_mul,← pow_mul]
private theorem term_bound (l:K) (c a b:K[X]) (hc:c.natDegree≤4602926)
  (ha:a.natDegree≤408626) (hb:b.natDegree≤408626):(C l*c*a*b).natDegree≤5420178:=by
 have t:=natDegree_mul_le (p:=C l*c*a) (q:=b)
 have u:=natDegree_mul_le (p:=C l*c) (q:=a)
 have v:=natDegree_C_mul_le l c
 omega
private theorem determinant_zero (A B C₀ a b c:K[X]) (l m n:K)
  (degA:A.natDegree≤4602926) (degB:B.natDegree≤4602926) (degC:C₀.natDegree≤4602926)
  (dega:a.natDegree≤408626) (degb:b.natDegree≤408626) (degc:c.natDegree≤408626)
  (T:Finset I) (many:5420178<3*T.card)
  (atSite:∀ i∈T,∃ y₀ y₁ y₂:K,
   (X-C (BinaryIRSProfile.domain i))^3∣A+a*C y₀ ∧
   (X-C (BinaryIRSProfile.domain i))^3∣B+b*C y₁ ∧
   (X-C (BinaryIRSProfile.domain i))^3∣C₀+c*C y₂∧l*y₀+m*y₁+n*y₂=0):
  C l*A*b*c+C m*B*c*a+C n*C₀*a*b=0:=by
 let Q:=C l*A*b*c+C m*B*c*a+C n*C₀*a*b
 have deg:Q.natDegree≤5420178:=
  (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le (term_bound l A b c degA degb degc) (term_bound m B c a degB degc dega)))
    (term_bound n C₀ a b degC dega degb))
 have van (i:I) (hi:i∈T):(X-C (BinaryIRSProfile.domain i))^3∣Q:=by
  obtain ⟨u,v,w,du,dv,dw,zero⟩:=atSite i hi
  have z:=congrArg (fun k:K=> (C k:K[X])) zero
  simp only[map_add,map_mul,map_zero] at z
  have total:=dvd_add (dvd_add (dvd_mul_of_dvd_left du (C l*b*c))
   (dvd_mul_of_dvd_left dv (C m*c*a))) (dvd_mul_of_dvd_left dw (C n*a*b))
  have same:(A+a*C u)*(C l*b*c)+(B+b*C v)*(C m*c*a)+(C₀+c*C w)*(C n*a*b)=Q:=by
   dsimp[Q]
   linear_combination a*b*c*z
  rwa [same] at total
 by_contra bad
 change Q≠0 at bad
 have h:=sum_ord_le_natDegree_of_dvd T BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  Q bad (fun _=> 3) van
 have exactCount:T.card*3≤ Q.natDegree:=by simpa using h
 omega
private theorem source_degrees (D:KerD45Data) (hi:D.W_F≤5651500):
  (D.gj 0).natDegree≤4602926∧(D.gj 2).natDegree≤408626:=by
 have c:=D.natDegree_gj_le 0
 have a:=D.natDegree_gj_le 2
 change (D.gj 0).natDegree≤ D.W_F+1-1048575 at c
 change (D.gj 2).natDegree≤ D.W_F+1-5242875 at a
 omega
private theorem high_count {A:Type*} [DecidableEq A] (T:Finset A) (k:A→ℕ):
  (T.filter fun i=> 2≤ k i).card=(T.filter fun i=> k i=2).card+(T.filter fun i=> 3≤ k i).card:=by
 rw[←Finset.card_union_of_disjoint (s:=T.filter fun i=> k i=2)
  (t:=T.filter fun i=> 3≤ k i)]
 ·apply congrArg Finset.card
  ext i
  simp only[Finset.mem_union,Finset.mem_filter]
  by_cases hi:i∈T<;>simp only[hi,false_and,true_and,or_self]<;>omega
 ·apply Finset.disjoint_left.mpr
  intro i x y
  have a:=(Finset.mem_filter.mp x).2
  have b:=(Finset.mem_filter.mp y).2
  omega
private theorem local_cube {D:KerD45Data} (mid:D.gj 1=0) (i:I) (hi:2≤ D.k i):
  (X-C (BinaryIRSProfile.domain i))^3∣D.gj 0+D.gj 2*C ((D.y i)^4):=by
 have h:=native_receiver_power D mid i
 rw[add_comm,←map_pow] at h
 exact (pow_dvd_pow _ (by omega:3≤2*D.k i-1)).trans h
theorem zero_middle_seed_secant6411 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z₀ z₁ z₂:K} {P₀ P₁ P₂:K[X]} {A₀ A₁ A₂:Finset I}
  (d₀:NativeAt f z₀ P₀ A₀) (d₁:NativeAt f z₁ P₁ A₁) (d₂:NativeAt f z₂ P₂ A₂)
  (low:LowRepresentative d₀) (geom:B6407SmallGateOrdinary.Geometry f)
  (clean:MiddleStable f z₀) (mid:d₀.D.gj 1=0):
  C ((z₁^q)^4-(z₂^q)^4)*d₀.D.gj 0*d₁.D.gj 2*d₂.D.gj 2+
  C ((z₂^q)^4-(z₀^q)^4)*d₁.D.gj 0*d₂.D.gj 2*d₀.D.gj 2+
  C ((z₀^q)^4-(z₁^q)^4)*d₂.D.gj 0*d₀.D.gj 2*d₁.D.gj 2=0:=by
 classical
 let T:=(Finset.univ:Finset I).filter fun i=> 2≤ d₀.D.k i
 have card:T.card=d₀.D.n2+d₀.D.n3:=by
  unfold T KerD45Data.n2 KerD45Data.n3
  exact high_count Finset.univ d₀.D.k
 have plane:=(native_representative_beta_gates d₀ ⟨low.gapLo,low.degreeHi,low.orderCap⟩ geom).2
 have plane:d₀.D.W_F+1-5*1048575+2*(d₀.D.n0+d₀.D.n1)<510261:=by unfold wY at plane;omega
 have part:=d₀.D.n_sum_eq_N
 change d₀.D.n0+d₀.D.n1+d₀.D.n2+d₀.D.n3=2097152 at part
 have lo:=d₀.D.hWF_lo
 change 5242875≤ d₀.D.W_F+1 at lo
 have many:5420178<3*T.card:=by omega
 have hz:=d₀.generic_middle_zero clean mid
 have m₁:d₁.D.gj 1=0:=by rw[d₁.middle_specialization,hz,Polynomial.map_zero]
 have m₂:d₂.D.gj 1=0:=by rw[d₂.middle_specialization,hz,Polynomial.map_zero]
 have dh:d₀.D.W_F≤5651500:=by have:=low.degreeHi;omega
 have b₀:=source_degrees d₀.D dh
 have cap:f.WF≤5651500:=d₀.weight ▸ dh
 have b₁:=source_degrees d₁.D (d₁.weight.trans_le cap)
 have b₂:=source_degrees d₂.D (d₂.weight.trans_le cap)
 apply determinant_zero _ _ _ _ _ _ _ _ _ b₀.1 b₁.1 b₂.1 b₀.2 b₁.2 b₂.2 T many
 intro i hi
 have h₀:2≤ d₀.D.k i:=(Finset.mem_filter.mp hi).2
 have h₁:2≤ d₁.D.k i:=by rw[d₁.orders,←d₀.orders];exact h₀
 have h₂:2≤ d₂.D.k i:=by rw[d₂.orders,←d₀.orders];exact h₀
 refine ⟨(d₀.D.y i)^4,(d₁.D.y i)^4,(d₂.D.y i)^4,local_cube mid i h₀,
  local_cube m₁ i h₁,local_cube m₂ i h₂,?_⟩
 rw[d₀.received,d₁.received,d₂.received]
 simp only[fourth_add,mul_pow]
 ring
end
section
open B6407ExteriorNative B6407ExteriorHasse B6407HasseEliminant B6407Table4Common.KerD45Data
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1200000
private theorem cube_flat (a κ J:K[X]):
  L κ (a^3*J)=a*op a κ J:=by
 unfold L op
 rw[show a^3=a^2*a by ring]
 simp only[hasse2_mul,hasse2_square,derivative_mul,derivative_square,zero_mul,zero_add]
 ring
theorem zero_middle_unshifted_receiver6411 (D:KerD45Data) (mid:D.gj 1=0)
  (κ:K[X]) (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (kill:op (D.gj 2) κ (Ndom*D.gj 0)=0): ∃ B:K[X],
  C (Ndom.coeff 1)*B^4=((D.gj 2)^3*(Ndom*D.gj 0)).derivative ∧
  (∀ i:I,1≤ D.k i→B.eval (BinaryIRSProfile.domain i)=
   (D.gj 2).eval (BinaryIRSProfile.domain i)*D.y i) ∧
  4*B.natDegree≤3*(D.gj 2).natDegree+Ndom.natDegree+(D.gj 0).natDegree:=by
 obtain ⟨md,μn,_⟩:=locator_structure
 let a:=D.gj 2
 let c:=D.gj 0
 let Q:=a^3*(Ndom*c)
 have flat:L κ Q=0:=by change L κ (a^3*(Ndom*c))=0;rw[cube_flat,show op a κ (Ndom*c)=0 from kill,mul_zero]
 obtain ⟨A,B,parts⟩:=polynomial_fourth_components Q Ndom κ _ μn md
  (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero kd)) mh flat
 have der:=congrArg Polynomial.derivative parts
 simp only[derivative_add,derivative_mul,derivative_fourth,md,zero_add,mul_zero,add_zero] at der
 refine ⟨B,der.symm,?_,?_⟩
 ·intro i hi
  let x:=BinaryIRSProfile.domain i
  have dv:=native_receiver_power D mid i
  have vd:=(pow_dvd_pow (X-C x) (by omega:1≤2*D.k i-1)).trans dv
  rw[pow_one] at vd
  have zero:=dvd_iff_isRoot.mp vd
  have receiver:a.eval x*(D.y i)^4+c.eval x=0:=by
   simpa only [IsRoot,a,c,eval_add,eval_mul,eval_pow,eval_C] using zero
  have mz:Ndom.eval x=0:=locator_root i
  have val:=congrArg (fun p:K[X]=> p.eval x) der
  simp only[Q,derivative_mul,md,eval_add,eval_mul,eval_pow,eval_C,mz,zero_mul,
   mul_zero,add_zero,zero_add] at val
  apply (iterateFrobenius_inj K 2 2)
  change (B.eval x)^4=(a.eval x*D.y i)^4
  rw[mul_pow]
  apply mul_left_cancel₀ μn
  have cz:c.eval x=a.eval x*(D.y i)^4:=by
   linear_combination receiver-CharTwo.add_self_eq_zero (a.eval x*(D.y i)^4)
  rw[cz] at val
  linear_combination -val
 ·have bd:=natDegree_derivative_le Q
  have qd:=natDegree_mul_le (p:=a^3) (q:=Ndom*c)
  have cd:=natDegree_mul_le (p:=Ndom) (q:=c)
  have eq:=congrArg natDegree der
  rw[natDegree_C_mul μn,natDegree_pow] at eq
  rw[natDegree_pow] at qd
  change 4*B.natDegree≤3*a.natDegree+Ndom.natDegree+c.natDegree
  change Q.natDegree≤3*a.natDegree+(Ndom*c).natDegree at qd
  omega
end
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
open B6407ExteriorNative B6407ExteriorHasse B6407HasseEliminant
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
private theorem countHigh {A:Type*} [DecidableEq A] (T:Finset A) (k:A→ℕ):
  (T.filter fun i=> 2≤ k i).card=(T.filter fun i=> k i=2).card+(T.filter fun i=> 3≤ k i).card:=by
 rw[←Finset.card_union_of_disjoint (s:=T.filter fun i=> k i=2)
  (t:=T.filter fun i=> 3≤ k i)]
 ·apply congrArg Finset.card
  ext i
  simp only[Finset.mem_union,Finset.mem_filter]
  by_cases hi:i∈T<;>simp only[hi,false_and,true_and,or_self]<;>omega
 ·apply Finset.disjoint_left.mpr
  intro i x y
  have a:=(Finset.mem_filter.mp x).2
  have b:=(Finset.mem_filter.mp y).2
  omega
theorem receiver_at_seed {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z z₀:K} {p p₀:K[X]} {A A₀:Finset I} (d₀:NativeAt f z₀ p₀ A₀)
  (low:LowRepresentative d₀) (geom:B6407SmallGateOrdinary.Geometry f)
  (clean:MiddleStable f z₀) (mid:d₀.D.gj 1=0) (d:NativeAt f z p A):
  ∃ b:K[X],C (Ndom.coeff 1)*b^4=((d.D.gj 2)^3*(Ndom*d.D.gj 0)).derivative ∧
   (∀ i:I,1≤ d.D.k i→b.eval (BinaryIRSProfile.domain i)=
    (d.D.gj 2).eval (BinaryIRSProfile.domain i)*d.D.y i) ∧
   4*b.natDegree≤3*(d.D.gj 2).natDegree+Ndom.natDegree+(d.D.gj 0).natDegree:=by
 classical
 have m:d.D.gj 1=0:=by rw[d.middle_specialization,d₀.generic_middle_zero clean mid,Polynomial.map_zero]
 have cc:((Finset.univ:Finset I).filter fun i=>2≤ d.D.k i).card=d₀.D.n2+d₀.D.n3:=by
  rw[d.orders,←d₀.orders]
  unfold KerD45Data.n2 KerD45Data.n3
  exact countHigh _ _
 have plane:=(native_representative_beta_gates d₀ ⟨low.gapLo,low.degreeHi,low.orderCap⟩ geom).2
 have plane:d₀.D.W_F+1-5*1048575+2*(d₀.D.n0+d₀.D.n1)<510261:=by unfold wY at plane;omega
 have part:=d₀.D.n_sum_eq_N
 change d₀.D.n0+d₀.D.n1+d₀.D.n2+d₀.D.n3=2097152 at part
 have wf:d.D.W_F=d₀.D.W_F:=d.weight.trans d₀.weight.symm
 have hmin:=d.D.hWF_lo
 change 5242875≤ d.D.W_F+1 at hmin
 have load:2*(d.D.W_F+1-5*wY)+2097152+(d.D.W_F+1-wY)<
   4*((Finset.univ:Finset I).filter fun i=>2≤ d.D.k i).card:=by
  rw[cc];change 2*(d.D.W_F+1-5*1048575)+2097152+(d.D.W_F+1-1048575)<_;omega
 obtain ⟨k,mh,kill⟩:=native_operator_zero d.D m load
 obtain ⟨κ,kd,krel⟩:=locator_operator_coefficient
 obtain ⟨md,μn,_⟩:=locator_structure
 have der:Ndom.derivative≠0:=by rw[md];exact C_ne_zero.mpr μn
 have eq:k=κ:=mul_right_cancel₀ der (mh.symm.trans krel)
 exact zero_middle_unshifted_receiver6411 d.D m k (by rw[eq];exact kd) mh kill
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
variable {F T:Type*} [Field F] [Field T]
theorem divisor_interpolate (ι:F →+* T) (A:F[X][X]) (g:T[X]) (s:Finset F)
  (short: ∀ n:ℕ,(A.coeff n).natDegree< s.card)
  (good: ∀ z∈s,g∣(A.map (evalRingHom z)).map ι) (t:F):
  g∣(A.map (evalRingHom t)).map ι:=by
 classical
 have interp (n:ℕ):=Lagrange.eq_interpolate (s:=s) (v:=id) (f:=A.coeff n)
  (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast short n))
 have e:(A.map (evalRingHom t)).map ι =
   ∑ z∈s,C (ι ((Lagrange.basis s id z).eval t))*(A.map (evalRingHom z)).map ι:=by
  ext n
  have h:=congrArg (fun p:F[X]=> ι (p.eval t)) (interp n)
  simp only[Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,map_sum,map_mul,id_eq] at h
  simp only[Polynomial.coeff_map,Polynomial.coe_evalRingHom,finsetSum_coeff,coeff_C_mul]
  simpa only [mul_comm] using h
 rw[e]
 apply Finset.dvd_sum
 intro z hz
 exact dvd_mul_of_dvd_right (good z hz) _
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6402MixedDegree ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
variable {K:Type*} [CommRing K]
local notation "B" => K[X][X]
local notation (priority := high) "Y" => (Polynomial.X : B)
end
section
open B6402SeedCoordinates B6401ResLineOrd B6407HomogeneousShear B6407GradedShear B6402QuotientSpace
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
local notation (priority := high) "X" => Polynomial.X
end
end ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
theorem generic_divisor_interpolate6411 {F L:Type*} [Field F] [Field L]
  (ι:F→+*L) (A:F[X][X]) (g:L[X]) (s:Finset F)
  (short: ∀ i:ℕ,(A.coeff i).natDegree< s.card)
  (good: ∀ z∈s,g∣(A.map (evalRingHom z)).map ι):
  g.map (C:L→+*L[X])∣A.map (Polynomial.mapRingHom ι):=by
 classical
 let B (z:F):=((A.map (evalRingHom z)).map ι).map (C:L→+*L[X])
 let w (z:F):=(Lagrange.basis s id z).map ι
 have identity:A.map (Polynomial.mapRingHom ι) = ∑ z∈s,C (w z)*B z:=by
  apply Polynomial.ext
  intro i
  have h:=congrArg (Polynomial.map ι)
   (Lagrange.eq_interpolate (s:=s) (v:=id) (f:=A.coeff i)
    (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast short i)))
  simp only[Lagrange.interpolate_apply,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,id_eq] at h
  simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom,finsetSum_coeff,coeff_C_mul,
   B,w,Polynomial.coe_evalRingHom]
  simpa only [mul_comm] using h
 rw[identity]
 apply Finset.dvd_sum
 intro z hz
 exact dvd_mul_of_dvd_right (_root_.map_dvd (Polynomial.mapRingHom (C:L→+*L[X])) (good z hz)) _
theorem log_relation_at_odd6411 {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  (a d r:R[X]) (x:R) (m:ℕ) (odd:m%2=1)
  (ar:a=(X-C x)^m*r) (rx:r.eval x≠0)
  (relation:d*a.derivative=d.derivative*a):d.eval x=0:=by
 have n:m=m-1+1:=by omega
 let t:R[X]:=X-C x
 have dt:t.derivative=1:=by simp[t,derivative_sub]
 have tz:t.eval x=0:=by simp[t]
 have tn:t≠0:=X_sub_C_ne_zero x
 have cast:(m:R[X])=1:=by rw[CharP.cast_eq_mod _ 2,odd,Nat.cast_one]
 change a=t^m*r at ar
 have fact:t^m=t^(m-1)*t:=by rw[←pow_succ];congr 1
 have da:a.derivative=t^(m-1)*(r+t*r.derivative):=by
  rw[ar,derivative_mul,derivative_pow,dt,mul_one,map_natCast,cast,one_mul,fact]
  ring
 rw[da,ar,fact] at relation
 have short:d*(r+t*r.derivative)=d.derivative*(t*r):=by
  apply mul_left_cancel₀ (pow_ne_zero (m-1) tn)
  linear_combination relation
 have e:=congrArg (Polynomial.eval x) short
 simp only[eval_mul,eval_add,tz,zero_mul,add_zero,mul_zero] at e
 exact (mul_eq_zero.mp e).resolve_right rx
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6407ExteriorNative ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
variable {L:Type*} [Field L] [CharP L 2]
private theorem ordPower (x:L) (p:L[X]) (pn:p≠0) (k:ℕ):
  (p^k).rootMultiplicity x=k*(p.rootMultiplicity x):=by
 induction k with
 | zero=> simp
 | succ k ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k pn) pn),ih,Nat.succ_mul]
theorem receiver_odd_exterior_pole (a c N b d u:L[X]) (μ x:L) (hn:μ≠0)
  (an:a≠0) (dn:d≠0) (hx:N.eval x≠0) (cx:c.eval x≠0)
  (odd:a.rootMultiplicity x%2=1)
  (m:C μ*b^4=(a^3*(N*c)).derivative) (rep:u*a=d*b):
  d.eval x=0∧4*b.rootMultiplicity x+1=3*a.rootMultiplicity x:=by
 have cn:c≠0:=fun hz=> cx (by simp[hz])
 have Nn:N≠0:=fun hz=> hx (by simp[hz])
 let Q:=a^3*(N*c)
 have Qn:Q≠0:=mul_ne_zero (pow_ne_zero _ an) (mul_ne_zero Nn cn)
 have od:Q.rootMultiplicity x=3*a.rootMultiplicity x:=by
  dsimp only[Q]
  rw[rootMultiplicity_mul Qn,rootMultiplicity_mul (mul_ne_zero Nn cn),ordPower _ _ an,
   rootMultiplicity_eq_zero cx,rootMultiplicity_eq_zero hx,zero_add,add_zero]
 obtain ⟨neq,dord⟩:=(derivative_local_orders x Q Qn).1 (by rw[od];omega)
 have bn:b≠0:=fun hz=> neq (by rw[←m,hz,zero_pow (by decide),mul_zero])
 have un:u≠0:=by
  intro hz
  rw[hz,zero_mul] at rep
  exact mul_ne_zero dn bn rep.symm
 have h:=congrArg (Polynomial.rootMultiplicity x) m
 change (C μ*b^4).rootMultiplicity x=Q.derivative.rootMultiplicity x at h
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ bn)),
   rootMultiplicity_C,zero_add,ordPower _ _ bn,dord,od] at h
 have count:=congrArg (Polynomial.rootMultiplicity x) rep
 rw[rootMultiplicity_mul (mul_ne_zero un an),rootMultiplicity_mul (mul_ne_zero dn bn)] at count
 constructor
 ·by_contra none
  rw[rootMultiplicity_eq_zero none] at count
  omega
 ·omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
end UnitGroupOfReceiverPoleCount6411

section UnitGroupOfZeroMiddleHybridDebt6407
section
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count)
open scoped BigOperators Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def pointClass {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):Fin 6:=
 if f.k i=0 then 0 else if f.k i=1 then (if exceptional f i then 2 else 1) else
  if f.k i=2 then (if exceptional f i then 4 else 3) else 5
noncomputable def classSites {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (c:Fin 6):=
 Finset.univ.filter fun i=> pointClass f i=c
noncomputable def classCount {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (c:Fin 6):=
 (classSites f c).card
def classOrder:Fin 6→ℕ:= ![0,1,1,2,2,3]
def classMiss (p:Plan):Fin 6→ℕ:= ![0,p.r,p.u,p.b,p.v,0]
def classPrimary (p:Plan):Fin 6→ℕ:=
 ![p.base+4*p.tilt,p.base+2*p.tilt+p.r,p.base+2*p.tilt+p.u,
   p.base+p.b,p.base+p.v,p.base+p.b+p.boost]
theorem classify_site {u₀ u₁:I→ K} {q:ℕ} (p:Plan) (f:Model u₀ u₁ q) (i:I)
  (cap:f.k i≤3):
  classOrder (pointClass f i)=f.k i∧classMiss p (pointClass f i)=missed p f i ∧
   classPrimary p (pointClass f i)=primary p f i:=by
 interval_cases v:f.k i<;>by_cases e:exceptional f i <;>
  norm_num[pointClass,classOrder,classMiss,classPrimary,primary,missed,v,e,add_assoc]
private theorem sum_fibers {J M:Type} [Fintype J] [Semiring M] (classes:J→ Fin 6) (g:Fin 6→ M):
  (∑ i,g (classes i))=∑ c,((Finset.univ.filter fun i=> classes i=c).card:M)*g c:=by
 classical
 have h:=(Finset.sum_fiberwise_eq_sum_filter' Finset.univ Finset.univ classes g).symm
 simpa only [Finset.mem_univ,Finset.filter_true,Finset.sum_const,nsmul_eq_mul] using h
theorem sum_class {M:Type} [Semiring M] {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (g:Fin 6→ M):(∑ i,g (pointClass f i))=∑ c,(classCount f c:M)*g c:=
 sum_fibers (pointClass f) g
theorem class_counts {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (cap: ∀ i,f.k i≤3):
  classCount f 0=count f.k 0 ∧
  classCount f 1=(B6407LowTangent.regularOnes f).card ∧
  classCount f 2=(B6407BetaMarked.finiteOnes f).card ∧
  classCount f 3=(B6407MixedTotal.regular f).card ∧
  classCount f 4=B6407H16Total.exceptionalCount f ∧
  classCount f 5=count f.k 3:=by
 classical
 let E₂:Finset I:=Finset.univ.filter (fun i=> f.k i=2∧exceptional f i)
 have ex₂:E₂.card=B6407H16Total.exceptionalCount f:=by
  let two:=Finset.univ.filter (fun i:I=> f.k i=2)
  have eq:=Finset.card_filter_add_card_filter_not (s:=two) (exceptional f)
  have a:two.filter (exceptional f)=E₂:=by simp only[two,E₂,Finset.filter_filter]
  have b:two.filter (fun i=> ¬exceptional f i)=B6407MixedTotal.regular f:=by
   simp only[two,B6407MixedTotal.regular,Finset.filter_filter]
  rw[a,b] at eq
  unfold B6407H16Total.exceptionalCount count
  change E₂.card=two.card-(B6407MixedTotal.regular f).card
  omega
 have p (i:I) (c:Fin 6):
   pointClass f i=c ↔
    ![f.k i=0,f.k i=1∧¬exceptional f i,f.k i=1∧exceptional f i,
     f.k i=2∧¬exceptional f i,f.k i=2∧exceptional f i,f.k i=3] c:=by
  have h:=cap i
  fin_cases c<;>interval_cases k:f.k i<;>by_cases ex:exceptional f i <;>
   simp[pointClass,k,ex]
 have eq (c:Fin 6):
   classSites f c=![Finset.univ.filter (fun i=> f.k i=0),
    B6407LowTangent.regularOnes f,B6407BetaMarked.finiteOnes f,B6407MixedTotal.regular f,E₂,
    Finset.univ.filter (fun i=> f.k i=3)] c:=by
  fin_cases c <;>
   (simp only[classSites,B6407LowTangent.regularOnes,B6407BetaMarked.finiteOnes,
    B6407MixedTotal.regular,E₂,ite_true,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons]
    apply Finset.filter_congr
    intro i _
    exact p i _)
 unfold classCount count
 simp only[eq]
 exact ⟨rfl,rfl,rfl,rfl,ex₂,rfl⟩
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6402HardFactor B6402MixedDegree B6402PrimarySystem
open B6402LocalMoments B6402ExceptionalSystem B6407MixedGradedShear
open B6407TotalDegree (seeds_exact)
open B6407LabelFibre (exceptional)
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def primaryDebt (p:Plan) (q H:ℕ) (c:Fin 6):ℤ:=
 let m:=classPrimary p c
 let a:=m-classOrder c
 let T:ℤ:=q*p.seed
 (rankKerD m p.s:ℤ)*(T+1)-q*localMoment m p.s-
  ((rankKerD a (p.s-1):ℤ)*(T-H+1)-q*localMoment a (p.s-1))
def regularDebt (p:Plan) (q H:ℕ) (c:Fin 6):ℤ:=
 if c=1∨c=3 then
  Fintype.card (B6402RegularSystem.Tests
   (classPrimary p c-(if c=1 then p.s else 0)) p.s (classMiss p c) p.J (q*p.seed+p.s*H))
 else 0
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407ZeroMiddle B6407P0Profile B6407ScaledShearPullback
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
private theorem mapsGCD (p q:K[X]) (x:L) (a:(p.map jK).eval x=0) (b:(q.map jK).eval x=0):
  ((EuclideanDomain.gcd p q).map jK).eval x=0:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab]
 simp[a,b]
def ExteriorLoss6430 (D:KerD45Data) (r:ℕ):Prop:=
 ∃ B:Finset L,
  B.card≤ D.W_F-wY+1-fitLoad D ∧
  (denominator (D.gj 2)).natDegree≤ r+D.n0+(nativeFiniteOneSites D).card+
    B6407H16Total.nativeExceptional D+D.n3+B.card ∧
  ∀ x∈B,(∀ i:I,jK (BinaryIRSProfile.domain i)≠x) ∧
   ((D.gj 2).map jK).eval x=0∧((D.gj 0).map jK).eval x=0
theorem odd_exterior_supply6411 (D:KerD45Data) (mid:D.gj 1=0):
  ∃ E:Finset L,
   ExteriorLoss6430 D E.card ∧
   ∀ x∈E,((D.gj 2).map jK).rootMultiplicity x%2=1 ∧
     (∀ i:I,jK (BinaryIRSProfile.domain i)≠x)∧((D.gj 0).map jK).eval x≠0:=by
 classical
 let a:=(D.gj 2).map jK
 let c:=(D.gj 0).map jK
 let U:=a.roots.toFinset
 let O:=U.filter fun x=> a.rootMultiplicity x%2=1
 let node:I ↪ L:=⟨fun i=> jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
 let dom:=(Finset.univ:Finset I).map node
 let Good:=(O \ dom).filter fun x=> c.eval x≠0
 let Bad:=(O \ dom).filter fun x=> c.eval x=0
 let Occ:=Finset.univ.filter fun i:I=> (D.gj 2).eval (BinaryIRSProfile.domain i)=0
 let Sites₂:=Finset.univ.filter fun i:I=>D.k i=2∧D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 let Sites₀:=Finset.univ.filter fun i:I=>D.k i=0
 let Sites₃:=Finset.univ.filter fun i:I=>3≤ D.k i
 have an:a≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr D.g2_ne_zero
 have oCard:(denominator (D.gj 2)).natDegree=O.card:=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero U (Finset.Subset.refl _)
  have e (x:L):a.rootMultiplicity x%2=(if a.rootMultiplicity x%2=1 then 1 else 0):=by split_ifs<;>omega
  change (denominator (D.gj 2)).natDegree=∑ x∈U,a.rootMultiplicity x%2 at h
  rw[h]
  calc
   _ = ∑ x∈U,if a.rootMultiplicity x%2=1 then 1 else 0:=Finset.sum_congr rfl (fun x _=> e x)
   _=_:=by rw[←Finset.sum_filter];simp[O]
 have away (x:L) (hx:x∉dom) (i:I):jK (BinaryIRSProfile.domain i)≠x:=
  fun eq=> hx (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
 have badPrice:Bad.card≤ D.W_F-wY+1-fitLoad D:=by
  apply exterior_content_card_le
  ·intro x hx;exact away _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
  ·intro x hx
   obtain ⟨mm,cx⟩:=Finset.mem_filter.mp hx
   have hO:=Finset.mem_filter.mp (Finset.mem_sdiff.mp mm).1
   have ax:a.eval x=0:=(rootMultiplicity_pos an).mp (by omega)
   apply mapsGCD _ _ _ ax
   apply mapsGCD _ _ _ _ cx
   simp[mid]
 have occBound:Occ.card≤ D.n0+(nativeFiniteOneSites D).card+B6407H16Total.nativeExceptional D+D.n3:=by
  have ineq:Occ⊆Sites₀∪nativeFiniteOneSites D∪Sites₂∪Sites₃:=by
   intro i hi
   have az:=(Finset.mem_filter.mp hi).2
   by_cases k0:D.k i=0
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k0⟩)))
   by_cases k3:3≤ D.k i
   ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k3⟩)
   have fibre:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0:=
    (slope_fibre_zero_iff_of_positive i (by omega) (by omega)).mpr ⟨az,by simp[mid]⟩
   by_cases k1:D.k i=1
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k1,fibre⟩)))
   exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,fibre⟩))
  have h₀:=Finset.card_le_card ineq
  have h₁:=Finset.card_union_le (Sites₀∪nativeFiniteOneSites D∪Sites₂) Sites₃
  have h₂:=Finset.card_union_le (Sites₀∪nativeFiniteOneSites D) Sites₂
  have h₃:=Finset.card_union_le Sites₀ (nativeFiniteOneSites D)
  have e₀:D.n0=Sites₀.card:=by unfold KerD45Data.n0;congr 1
  have e₂:B6407H16Total.nativeExceptional D=Sites₂.card:=by unfold B6407H16Total.nativeExceptional;congr 1
  have e₃:D.n3=Sites₃.card:=by unfold KerD45Data.n3;congr 1
  rw[e₀,e₂,e₃]
  omega
 have cov:O⊆Good∪Bad∪Occ.map node:=by
  intro x hx
  by_cases inside:x∈dom
  ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp inside
   have odd:=(Finset.mem_filter.mp hx).2
   have root:(a.eval (node i))=0:=(rootMultiplicity_pos an).mp (by omega)
   change ((D.gj 2).map jK).eval (jK (BinaryIRSProfile.domain i))=0 at root
   rw[eval_map_apply] at root
   have az:(D.gj 2).eval (BinaryIRSProfile.domain i)=0:=(jK).injective (by simpa using root)
   exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,az⟩,rfl⟩)
  ·have ff:=Finset.mem_sdiff.mpr ⟨hx,inside⟩
   by_cases cc:c.eval x=0
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ff,cc⟩))
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ff,cc⟩))
 have n:=Finset.card_le_card cov
 have h:=Finset.card_union_le (Good∪Bad) (Occ.map node)
 rw[Finset.card_map] at h
 have h':=Finset.card_union_le Good Bad
 refine ⟨Good,⟨Bad,badPrice,by omega,?_⟩,?_⟩
 ·intro x hx
  obtain ⟨mm,cx⟩:=Finset.mem_filter.mp hx
  obtain ⟨ho,hd⟩:=Finset.mem_sdiff.mp mm
  have odd:=(Finset.mem_filter.mp ho).2
  exact ⟨away x hd,(rootMultiplicity_pos an).mp (by omega),cx⟩
 intro x hx
 obtain ⟨hh,hc⟩:=Finset.mem_filter.mp hx
 obtain ⟨ho,hd⟩:=Finset.mem_sdiff.mp hh
 exact ⟨(Finset.mem_filter.mp ho).2,away x hd,hc⟩
end
section
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
open B6407ExteriorNative B6407ExteriorHasse B6407HasseEliminant
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
private lemma q_injective (q:ℕ) (hq:q=1∨q=2):Function.Injective (fun z:K=> z^q):=by
 rcases hq with rfl|rfl
 ·intro z w h;simpa using h
 ·exact frobenius_inj K 2
theorem native_receiver_pencil_full6411 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  (hq:q=1∨q=2) (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,NativeAt f z (P z) (Az z)) {z₀ z₁:K} (h₀:z₀∈S) (h₁:z₁∈S)
  (sep:z₀≠z₁) (low:LowRepresentative (native z₀ h₀))
  (geom:B6407SmallGateOrdinary.Geometry f) (clean:MiddleStable f z₀)
  (mid:(native z₀ h₀).D.gj 1=0) (large:2*(f.WF-5242874)< S.card):
  ∃ (recv: ↥S→K[X]) (d u v:L[X]) (E:Finset (↥S)),d≠0∧3*d.natDegree≤ f.WF-5242874∧E.card≤ d.natDegree ∧
   (∀ (z:↥S) (i:I),1≤(native z.val z.property).D.k i →
     (recv z).eval (BinaryIRSProfile.domain i)=((native z.val z.property).D.gj 2).eval (BinaryIRSProfile.domain i)*(native z.val z.property).D.y i) ∧
   (∀ z: ↥S,(u+C (jK (z.val^q))*v)*((native z.val z.property).D.gj 2).map jK=
     d*(recv z).map jK) ∧
   (∀ z: ↥S,C (jK (Ndom.coeff 1))*((recv z).map jK)^4 =
     ((((native z.val z.property).D.gj 2).map jK)^3*(Ndom.map jK*((native z.val z.property).D.gj 0).map jK)).derivative) ∧
   (∀ z: ↥S,z∉E→IsCoprime d (u+C (jK (z.val^q))*v)) ∧
   (∀ z: ↥S,z∉E→d^3∣((native z.val z.property).D.gj 2).map jK):=by
 classical
 let make (z:↥S):=receiver_at_seed (native z₀ h₀) low geom clean mid (native z.val z.property)
 let recv (z:↥S):=(make z).choose
 have recid (z:↥S):C (Ndom.coeff 1)*(recv z)^4 =
   (((native z.val z.property).D.gj 2)^3*(Ndom*(native z.val z.property).D.gj 0)).derivative:=
  (make z).choose_spec.1
 let t (z:K):=z^q
 let a (z:↥S):=(native z.val z.property).D.gj 2
 let c (z:↥S):=recv z
 let z0: ↥S:=⟨z₀,h₀⟩
 let z1: ↥S:=⟨z₁,h₁⟩
 let D:=C (t z₁-t z₀)*a z0*a z1
 let U:=C (t z₁)*c z0*a z1-C (t z₀)*c z1*a z0
 let V:=c z1*a z0-c z0*a z1
 let am (z:↥S):=(a z).map jK
 let cm (z:↥S):=(c z).map jK
 let tm (z:↥S):=jK (t z.val)
 have ti:Function.Injective t:=q_injective q hq
 have tmj:Function.Injective tm:=by
  intro z w h
  exact Subtype.ext (ti ((jK).injective h))
 have neq:t z₁-t z₀≠0:=sub_ne_zero.mpr (fun h=> sep (ti h).symm)
 have anz (z:↥S):a z≠0:=(native z.val z.property).D.g2_ne_zero
 have an (z:↥S) (_:z∈(Finset.univ:Finset (↥S))):am z≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr (anz z)
 have bound0 (z:↥S):(a z).natDegree≤ f.WF-5242874:=by
  have h:=(native z.val z.property).D.natDegree_gj_le 2
  change (a z).natDegree≤(native z.val z.property).D.W_F+1-5242875 at h
  rw[(native z.val z.property).weight] at h
  have exactSub (n:ℕ):n+1-5242875=n-5242874:=by omega
  exact (exactSub f.WF) ▸ h
 have bound (z:↥S) (_:z∈(Finset.univ:Finset (↥S))):(am z).natDegree≤ f.WF-5242874:=
  natDegree_map_le.trans (bound0 z)
 have dn:D≠0:=mul_ne_zero (mul_ne_zero (C_ne_zero.mpr neq) (anz z0)) (anz z1)
 have size:(D.map jK).natDegree<(Finset.univ:Finset (↥S)).card:=by
  have h:=natDegree_mul_le (p:=C (t z₁-t z₀)*a z0) (q:=a z1)
  have h':=natDegree_C_mul_le (t z₁-t z₀) (a z0)
  have hb:=bound0 z0
  have hc:=bound0 z1
  rw[Finset.card_univ,Fintype.card_coe]
  apply lt_of_le_of_lt natDegree_map_le
  dsimp only[D]
  omega
 have ids (z:↥S) (_:z∈(Finset.univ:Finset (↥S))):
   (U.map jK+C (tm z)*V.map jK)*am z=D.map jK*cm z:=by
  have quart:=zero_middle_seed_secant6411 (native z₀ h₀) (native z₁ h₁) (native z.val z.property)
   low geom clean mid
  have four (x y:K):(x-y)^4=x^4-y^4:=by
   simpa using sub_pow_char_pow x y 2
  have mu:Ndom.coeff 1≠0:=locator_structure.2.1
  have raw:=receiver_secant (a z0) (a z1) (a z) _ _ _ _ _ _ Ndom
   (t z₁-t z.val) (t z.val-t z₀) (t z₀-t z₁) (Ndom.coeff 1) mu
   (recid z0) (recid z1) (recid z) (by simpa only [four,t] using quart)
  change C (t z₁-t z.val)*c z0*a z1*a z+C (t z.val-t z₀)*c z1*a z*a z0 +
   C (t z₀-t z₁)*c z*a z0*a z1=0 at raw
  simp only[map_sub] at raw
  have rr:(U+C (t z.val)*V)*a z=D*c z:=by
   dsimp only[D,U,V]
   rw[map_sub]
   linear_combination raw
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,am,cm,tm] using
   congrArg (Polynomial.map jK) rr
 obtain ⟨d,u,v,E,dn',cap,_,exc,rep,good⟩:=seed_pencil_primitive_cap6411 Finset.univ tm tmj
  (D.map jK) (U.map jK) (V.map jK) ((Polynomial.map_ne_zero_iff (jK).injective).mpr dn)
  (f.WF-5242874) size am cm an bound ids
 have midata (z:↥S):C (jK (Ndom.coeff 1))*(cm z)^4 =
   ((am z)^3*(Ndom.map jK*((native z.val z.property).D.gj 0).map jK)).derivative:=by
  have hm:=congrArg (fun p:K[X]=> p.map jK) (recid z)
  simp only[Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,←derivative_map] at hm
  exact hm
 have sq (z:↥S) (hz:z∉E):d^3∣am z:=
  coprime_den_cube (am z) (cm z) (u+C (tm z)*v) d _ _ (jK (Ndom.coeff 1))
   ((_root_.map_ne_zero jK).mpr locator_structure.2.1) (an z (Finset.mem_univ z)) (midata z)
   (good z (Finset.mem_univ z) hz).1 (good z (Finset.mem_univ z) hz).2
   (rep z (Finset.mem_univ z))
 have live: ∃ z: ↥S,z∉E:=by
  by_contra! dead
  have h:(Finset.univ:Finset (↥S))⊆E:=fun z _=> dead z
  have cnt:=Finset.card_le_card h
  rw[Finset.card_univ,Fintype.card_coe] at cnt
  omega
 obtain ⟨z,hz⟩:=live
 have boundSq:=natDegree_le_of_dvd (sq z hz) (an z (Finset.mem_univ z))
 rw[natDegree_pow] at boundSq
 refine ⟨recv,d,u,v,E,dn',boundSq.trans (bound z (Finset.mem_univ z)),exc,?_,?_,midata,(fun z nz=> (good z (Finset.mem_univ _) nz).1),sq⟩
 ·intro label;exact (make label).choose_spec.2.1
 ·intro label;exact rep label (Finset.mem_univ _)
end
section
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
variable {L:Type*} [Field L] [CharP L 2]
private lemma mul_orders (x:L) (p:L[X]) (pn:p≠0) (k:ℕ):
  (p^k).rootMultiplicity x=k*p.rootMultiplicity x:=by
 induction k with
 | zero=> simp
 | succ k ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k pn) pn),ih,Nat.succ_mul]
private theorem order_derivative (x:L) (p:L[X]) (dn:p.derivative≠0):
  p.rootMultiplicity x≤ p.derivative.rootMultiplicity x+1:=by
 have pn:p≠0:=fun eq=> dn (by simp[eq])
 by_cases h:p.rootMultiplicity x%2=1
 ·have d:=(derivative_local_orders x p pn).1 h;omega
 ·have d:=(derivative_local_orders x p pn).2 (by omega)
  have e:=(le_rootMultiplicity_iff dn).mpr d
  omega
theorem generic_pole_order6411 (a c N b d u:L[X]) (μ x:L) (hn:μ≠0)
  (an:a≠0) (dn:d≠0) (dx:d.eval x=0) (cop:IsCoprime d u)
  (der:C μ*b^4=(a^3*(N*c)).derivative) (rep:u*a=d*b):
  4*d.rootMultiplicity x≤ a.rootMultiplicity x+1:=by
 have ux:u.eval x≠0:=by
  intro v
  obtain ⟨r,s,h⟩:=cop
  have e:=congrArg (eval x) h
  simp only[eval_add,eval_mul,eval_one,dx,v,mul_zero,zero_add] at e
  exact zero_ne_one e
 have un:u≠0:=fun z=> ux (by simp[z])
 have bn:b≠0:=by
  intro z
  apply mul_ne_zero un an
  rw[rep,z,mul_zero]
 have cd:C μ*b^4≠0:=mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ bn)
 have Qd:(a^3*(N*c)).derivative≠0:=der ▸ cd
 have Qn:a^3*(N*c)≠0:=fun hz=> Qd (by rw[hz,derivative_zero])
 have dh:=order_derivative x _ Qd
 have e:=congrArg (Polynomial.rootMultiplicity x) der
 rw[rootMultiplicity_mul cd,rootMultiplicity_C,zero_add,mul_orders _ _ bn] at e
 rw[rootMultiplicity_mul Qn,mul_orders _ _ an] at dh
 have re:=congrArg (Polynomial.rootMultiplicity x) rep
 rw[rootMultiplicity_mul (mul_ne_zero un an),rootMultiplicity_eq_zero ux,zero_add,
  rootMultiplicity_mul (mul_ne_zero dn bn)] at re
 omega
theorem anchor_pole_persists6411 (a c N b d u a' c' b' u':L[X]) (μ x:L)
  (hn:μ≠0) (an:a≠0) (dn:d≠0) (hx:N.eval x≠0) (cx:c.eval x≠0)
  (odd:a.rootMultiplicity x%2=1) (der:C μ*b^4=(a^3*(N*c)).derivative)
  (rep:u*a=d*b) (an':a'≠0) (cop:IsCoprime d u')
  (der':C μ*b'^4=(a'^3*(N*c')).derivative) (rep':u'*a'=d*b'):
  (X-C x)^a.rootMultiplicity x∣a':=by
 obtain ⟨dx,eq⟩:=receiver_odd_exterior_pole a c N b d u μ x hn an dn hx cx odd der rep
 have bo:b≠0:=by
  intro bz
  rw[bz,rootMultiplicity_zero] at eq
  omega
 have un:u≠0:=by
  intro uz
  rw[uz,zero_mul] at rep
  exact mul_ne_zero dn bo rep.symm
 have eq':=congrArg (Polynomial.rootMultiplicity x) rep
 rw[rootMultiplicity_mul (mul_ne_zero un an),rootMultiplicity_mul (mul_ne_zero dn bo)] at eq'
 have p:=generic_pole_order6411 a' c' N b' d u' μ x hn an' dn dx cop der' rep'
 apply (le_rootMultiplicity_iff an').mp
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
open B6407GradedShear
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {F L:Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
theorem native_odd_fixed_jet6411 (ι:F→+*L) (a d:F[X][X]) (red:IsReduced a d)
  (G:Finset F) (short:∀ i:ℕ,(a.coeff i).natDegree< G.card) (z:F) (x:L)
  (an:((a.map (evalRingHom z)).map ι)≠0)
  (m:ℕ) (em:((a.map (evalRingHom z)).map ι).rootMultiplicity x=m)
  (odd:m%2=1) (en:2≤ m)
  (free:∀ z'∈G,(X-C x)^m∣(a.map (evalRingHom z')).map ι):
  ((a.map (Polynomial.mapRingHom ι)).eval (C x))=0 ∧
  ((a.derivative.map (Polynomial.mapRingHom ι)).eval (C x))=0 ∧
  ((d.map (Polynomial.mapRingHom ι)).eval (C x))=0:=by
 let j:=Polynomial.mapRingHom ι
 let y:L[X]:=C x
 let t:L[X][X]:=X-C y
 have cdiv:=generic_divisor_interpolate6411 ι a ((X-C x)^m) G short free
 have ex:t^m∣a.map j:=by simpa only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using cdiv
 obtain ⟨r,ar⟩:=ex
 have sp:(a.map j).map (evalRingHom (ι z))=(a.map (evalRingHom z)).map ι:=by
  apply Polynomial.ext
  intro i
  simp only[coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,j,eval_map_apply]
 have rx:r.eval y≠0:=by
  intro nz
  have dv:=dvd_iff_isRoot.mpr nz
  change t∣r at dv
  have gr:t^(m+1)∣a.map j:=by obtain ⟨u,ur⟩:=dv;exact ⟨u,by rw[ar,ur,pow_succ];ring⟩
  have gr':=_root_.map_dvd (Polynomial.mapRingHom (evalRingHom (ι z))) gr
  have gsp:(X-C x)^(m+1)∣(a.map (evalRingHom z)).map ι:=by
   rw[←sp]
   simpa only [t,y,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Polynomial.coe_evalRingHom,eval_C] using gr'
  have e:=(le_rootMultiplicity_iff an).mpr gsp
  omega
 obtain ⟨g,_,ag,ad⟩:=red.2.2
 have rel:d*a.derivative=d.derivative*a:=by rw[ad,ag];ring
 have mapped:=congrArg (Polynomial.map j) rel
 simp only[Polynomial.map_mul,←derivative_map] at mapped
 have e:(d.map j).eval y=0:=log_relation_at_odd6411 (a.map j) (d.map j) r y m odd ar rx mapped
 have ty:t.eval y=0:=by simp[t]
 have dt:t.derivative=1:=by simp[t,derivative_sub]
 have az:(a.map j).eval y=0:=by rw[ar,eval_mul,eval_pow,ty,zero_pow (by omega),zero_mul]
 refine ⟨az,?_,e⟩
 change (a.derivative.map j).eval y=0
 rw[←derivative_map,ar,derivative_mul,derivative_pow,dt,mul_one,eval_add,eval_mul,eval_mul,eval_mul,
  eval_pow,eval_pow,ty,zero_pow (show m-1≠0 by omega),zero_pow (show m≠0 by omega),mul_zero,zero_mul,zero_mul,add_zero]
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
namespace ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
open B6401ResLineOrd B6401ContactKerD B6401QuotInterp B6407HomogeneousShear B6407GradedShear
open B6402QuotientSpace B6402SeedCoordinates B6402PrimarySystem
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
local notation (priority := high) "X" => Polynomial.X
variable {K L:Type*} [Field K] [Field L] [CharP K 2] [CharP L 2]
noncomputable def exteriorChart6411 (e:K→+*L) (x:L):K[X][X]→+*L[X][X]:=
  (taylorAlgHom (C x)).toRingHom.comp (Polynomial.mapRingHom (Polynomial.mapRingHom e))
end ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402LocatorDivision
section
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
variable {K L:Type} [Field K] [Field L] [CharP L 2]
local notation (priority := high) "X" => Polynomial.X
noncomputable def liftExterior6411 (e:K→+*L):
  BiPoly (Polynomial K) →+* BiPoly (Polynomial L):=
 Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom e))
theorem exterior_divisor_descends6411 (e:K→+*L) (rho:K[X]) (hr:rho.Monic)
  (roots:Finset L) (split:rho.map e=∏ a∈roots,(X-C a)) (b:ℕ)
  (Q:BiPoly (Polynomial K))
  (div: ∀ a∈roots,fibre a^(2*b)∣liftExterior6411 e Q):
  spatialEmbed6411 (rho^(2*b))∣Q:=by
 classical
 let χ:K[X]→+*L[X]:=Polynomial.mapRingHom e
 have comm:χ.comp C=C.comp e:=by ext u;simp[χ]
 have pp:spatialEmbed6411 ((rho.map e)^(2*b))=locator (Function.Embedding.refl L) roots b:=by
  rw[split,←Finset.prod_pow]
  simp[spatialEmbed6411,locator,fibre]
 have mapped:spatialEmbed6411 ((rho.map e)^(2*b))∣liftExterior6411 e Q:=by
  rw[pp]
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ h
   have hu:IsUnit (i-j):=(sub_ne_zero.mpr h).isUnit
   have huu:IsUnit (C i-C j):=by rw[←map_sub];exact hu.map C
   exact ((isCoprime_X_sub_C_of_isUnit_sub huu).map C).pow
  ·exact div
 change C (((rho.map e)^(2*b)).map C)∣Q.map (Polynomial.mapRingHom χ) at mapped
 change C ((rho^(2*b)).map C)∣Q
 rw[C_dvd_iff_dvd_coeff] at mapped ⊢
 intro j
 apply (map_dvd_map χ (Polynomial.map_injective e e.injective) ((hr.pow _).map C)).mp
 have h:=mapped j
 rw[coeff_map] at h
 have e1:(((rho^(2*b)).map C).map χ)=(((rho.map e)^(2*b)).map C):=by
  rw[Polynomial.map_map,comm,←Polynomial.map_map,Polynomial.map_pow]
 rw[e1]
 exact h
end
section
open B6402SeedCoordinates B6402PrimarySystem P64LineOrder
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
variable {K L:Type} [Field K] [Field L] [CharP K 2] [CharP L 2]
theorem exterior_shift_seed6411 (e:K→+*L) (p:Polynomial (Polynomial K))
  (x:L) (n l:ℕ):
  (((taylor (Polynomial.C x) (p.map (Polynomial.mapRingHom e))).coeff n).coeff l) =
   (taylor x (((Polynomial.Bivariate.swap p).coeff l).map e)).coeff n:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=> simp only[Polynomial.map_add,map_add,coeff_add,hp,hq]
 | monomial j a=>
  induction a using Polynomial.induction_on' with
  | add a b ha hb=> simp only[map_add,Polynomial.map_add,coeff_add,ha,hb]
  | monomial i c=>
   simp only[Polynomial.map_monomial,
    Polynomial.Bivariate.swap_monomial_monomial,coeff_monomial,Finsupp.single_apply,
    taylor_coeff,hasseDeriv_monomial,eval_monomial]
   by_cases h:i=l
   ·subst l
    simp only[ite_true,←C_pow,coeff_mul_C,nsmul_eq_mul,coeff_C_mul,coeff_monomial,Finsupp.single_apply]
    simp only[coe_mapRingHom,map_monomial,hasseDeriv_monomial,eval_monomial,←C_eq_natCast,coeff_C_mul,coeff_monomial,Finsupp.single_eq_same]
   ·simp only[h,Ne.symm h,ite_false,←C_pow,coeff_mul_C,nsmul_eq_mul,coeff_C_mul,coeff_monomial,Finsupp.single_apply]
    simp only[coe_mapRingHom,map_monomial,←C_eq_natCast,coeff_C_mul,coeff_monomial,Finsupp.single_apply,h,ite_false,mul_zero,zero_mul,Polynomial.map_zero,map_zero,eval_zero]
theorem exterior_shift_coord6411 (e:K→+*L) (Q:BiPoly (Polynomial K))
  (x:L) (j n l:ℕ):
  ((((lineShiftHom x 0 (liftExterior6411 e Q)).coeff j).coeff n).coeff l) =
   (taylor x (((Polynomial.Bivariate.swap (Q.coeff j)).coeff l).map e)).coeff n:=by
 simpa [lineShiftHom,liftExterior6411,taylor_apply,coeff_map] using
  exterior_shift_seed6411 e (Q.coeff j) x n l
end
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open B6401Params B6407ScaledShearPullback B6407ExteriorNative B6407ZeroMiddle B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
theorem native_odd_root_polynomial6411 (a b:K[X]) (an:a≠0):
  ∃ ρ:K[X],ρ.Monic∧(∀ x:L,((ρ.map jK).rootMultiplicity x≤1)) ∧
  (∀ x:L,(ρ.map jK).eval x=0↔(a.map jK).rootMultiplicity x%2=1∧(b.map jK).eval x≠0):=by
 classical
 let t:=denominator a
 let g:=EuclideanDomain.gcd t b
 have tn:t≠0:=(denominator_nonzero_and_relation a an).1
 have gd:g∣t:=EuclideanDomain.gcd_dvd_left _ _
 have gb:g∣b:=EuclideanDomain.gcd_dvd_right _ _
 obtain ⟨r,tr⟩:=gd
 have gn:g≠0:=fun z=> tn (by simp[tr,z])
 have rn:r≠0:=fun z=> tn (by simp[tr,z])
 let c:=r.leadingCoeff⁻¹
 have cn:c≠0:=inv_ne_zero (leadingCoeff_ne_zero.mpr rn)
 let ρ:=C c*r
 have mon:ρ.Monic:=monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr rn))
 have jn (p:K[X]) (n:p≠0):p.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr n
 have ord (x:L):(g.map jK).rootMultiplicity x+(r.map jK).rootMultiplicity x=(a.map jK).rootMultiplicity x%2:=by
  have e:=congrArg (fun v:K[X]=> (v.map jK).rootMultiplicity x) tr
  simp only[Polynomial.map_mul,rootMultiplicity_mul (mul_ne_zero (jn g gn) (jn r rn))] at e
  exact e.symm.trans (reduced_leading_root_order jK a an x)
 have cc:(jK c)≠0:=(_root_.map_ne_zero jK).mpr cn
 have ordr (x:L):(ρ.map jK).rootMultiplicity x=(r.map jK).rootMultiplicity x:=by
  simp only[ρ,Polynomial.map_mul,Polynomial.map_C,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr cc) (jn r rn)),
   rootMultiplicity_C,zero_add]
 refine ⟨ρ,mon,(fun x=> by rw[ordr];have p:=ord x;omega),?_⟩
 intro x
 change (ρ.map jK).IsRoot x↔_
 rw[←rootMultiplicity_pos (jn ρ mon.ne_zero),ordr]
 have eq:=ord x
 constructor
 ·intro rpos
  have gr:(g.map jK).eval x≠0:=fun z=> by have q:=(rootMultiplicity_pos (jn g gn)).mpr z;omega
  have rt:(t.map jK).eval x=0:=by
   rw[tr,Polynomial.map_mul,eval_mul,(rootMultiplicity_pos (jn r rn)).mp rpos,mul_zero]
  refine ⟨by omega,?_⟩
  intro bx
  apply gr
  dsimp only[g]
  rw[EuclideanDomain.gcd_eq_gcd_ab]
  simp[rt,bx]
 ·rintro ⟨h,bx⟩
  have gx:(g.map jK).eval x≠0:=by
   intro z
   obtain ⟨l,v⟩:=gb
   apply bx
   rw[v,Polynomial.map_mul,eval_mul,z,zero_mul]
  rw[rootMultiplicity_eq_zero gx] at eq
  omega
private theorem deg_simple_of_subset {F:Type*} [Field F] [IsAlgClosed F] (r a:F[X])
  (rn:r≠0) (an:a≠0) (simple:∀ x:F,r.rootMultiplicity x≤1)
  (imp:∀ x:F,r.eval x=0→a.eval x=0):r.natDegree≤ a.natDegree:=by
 classical
 let R:=r.roots.toFinset
 let A:=a.roots.toFinset
 have sub:R⊆A:=by
  intro x hx
  exact Multiset.mem_toFinset.mpr ((mem_roots an).mpr (imp x ((mem_roots rn).mp (Multiset.mem_toFinset.mp hx))))
 have low:=sum_multiplicities_eq_degree r R (Finset.Subset.refl R)
 have hj: ∑ x∈R,r.rootMultiplicity x ≤ ∑ x∈R,a.rootMultiplicity x:=by
  apply Finset.sum_le_sum
  intro x hx
  have e:=(rootMultiplicity_pos an).mpr (imp x ((mem_roots rn).mp (Multiset.mem_toFinset.mp hx)))
  exact (simple x).trans e
 have all:=sum_multiplicities_eq_degree a A (Finset.Subset.refl A)
 have compare: ∑ x∈R,a.rootMultiplicity x ≤ ∑ x∈A,a.rootMultiplicity x:=
  Finset.sum_le_sum_of_subset_of_nonneg sub (by intros;omega)
 omega
theorem native_exterior_rho6411 (D:KerD45Data) (mid:D.gj 1=0):
  ∃ ρ:K[X],ρ.Monic∧ρ.natDegree≤(D.gj 2).natDegree∧(∀ x:L,(ρ.map jK).rootMultiplicity x≤1) ∧
   ExteriorLoss6430 D ρ.natDegree ∧
   ∀ x:L,(ρ.map jK).eval x=0→((D.gj 2).map jK).rootMultiplicity x%2=1 ∧
    (∀ i:I,jK (BinaryIRSProfile.domain i)≠x)∧((D.gj 0).map jK).eval x≠0:=by
 classical
 obtain ⟨E,count,each⟩:=odd_exterior_supply6411 D mid
 obtain ⟨ρ,mon,simple,eq⟩:=native_odd_root_polynomial6411 (D.gj 2) (Ndom*D.gj 0) D.g2_ne_zero
 have rn:ρ.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
 have an:=(Polynomial.map_ne_zero_iff (jK).injective).mpr D.g2_ne_zero
 have bound:ρ.natDegree≤(D.gj 2).natDegree:=by
  have bd:=deg_simple_of_subset (ρ.map jK) ((D.gj 2).map jK) rn an simple (by
   intro x hx
   have o:=((eq x).mp hx).1
   exact (rootMultiplicity_pos an).mp (by omega))
  simpa only [natDegree_map] using bd
 have sub:E⊆(ρ.map jK).roots.toFinset:=by
  intro x hx
  obtain ⟨o,far,c⟩:=each x hx
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots rn).mpr
  apply (eq x).mpr
  refine ⟨o,?_⟩
  rw[Polynomial.map_mul,eval_mul]
  apply mul_ne_zero _ c
  unfold Ndom
  rw[Polynomial.map_prod,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp only[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (Ne.symm (far i))
 have le:=(Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
 rw[natDegree_map] at le
 obtain ⟨B,budget,tax,common⟩:=count
 refine ⟨ρ,mon,bound,simple,⟨B,budget,by omega,common⟩,?_⟩
 intro x hx
 obtain ⟨o,n⟩:=(eq x).mp hx
 rw[Polynomial.map_mul,eval_mul] at n
 refine ⟨o,?_,right_ne_zero_of_mul n⟩
 rintro i rfl
 have e:=B6407ExteriorNative.locator_root i
 apply left_ne_zero_of_mul n
 rw[eval_map_apply,e,map_zero]
end
section
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6401ListAndMCA (evalZBiPoly)
open B6401ContactKerD B6401QuotInterp B6407GradedShear B6407ScaledShearPullback B6402MixedDegree B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
theorem spatial_eval_seed6411 (p:K[X][X]) (z:K) (x:L):
  ((p.map (Polynomial.mapRingHom jK)).eval (C x)).eval (jK z) =
  ((p.map (evalRingHom z)).map jK).eval x:=by
 have sp:(p.map (Polynomial.mapRingHom jK)).map (evalRingHom (jK z))=
   (p.map (evalRingHom z)).map jK:=by
  apply Polynomial.ext
  intro i
  simp only[coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,eval_map_apply]
 rw[←sp]
 have h:=Polynomial.eval_map_apply (p:=p.map (Polynomial.mapRingHom jK)) (evalRingHom (jK z)) (C x)
 simpa only [Polynomial.coe_evalRingHom,eval_C] using h.symm
theorem NativeAt.constant_specialization6411 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {p:K[X]} {A:Finset I} (h:NativeAt f z p A):
  h.D.gj 0=((f.F.coeff 1).coeff 0).map (evalRingHom z):=by
 have ev:h.D.f1.coeff 0=h.D.gj 0:=by simpa only [Fin.val_zero,Nat.mul_zero] using h.D.f1_coeff_even 0
 have eq:h.D.f1=(evalZContact f.F z).coeff 1:=by
  rw[←h.contact]
  unfold B6407Table4Common.KerD45Data.f1
  rfl
 rw[←ev,eq]
 simp only[evalZContact,evalZBiPoly,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
theorem native_exterior_family6430 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  (hq:q=1∨q=2) (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,NativeAt f z (P z) (Az z)) {z₀ z₁:K} (h₀:z₀∈S) (h₁:z₁∈S)
  (sep:z₀≠z₁) (low:LowRepresentative (native z₀ h₀))
  (geom:B6407SmallGateOrdinary.Geometry f) (clean:MiddleStable f z₀)
  (mid:(native z₀ h₀).D.gj 1=0) (large:2*(f.WF-5242874)< S.card)
  (many:mixed q f.F+(f.WF-5242874)/3<S.card)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d):
  let D:=(native z₀ h₀).D
  ∃ ρ:K[X],ρ.Monic∧ρ.natDegree≤(D.gj 2).natDegree ∧
   (∀ x:L,(ρ.map jK).rootMultiplicity x≤1) ∧
   ExteriorLoss6430 D ρ.natDegree ∧
   ∀ x:L,(ρ.map jK).eval x=0 →
    (∀ i:I,jK (BinaryIRSProfile.domain i)≠x)∧((D.gj 0).map jK).eval x≠0 ∧
    ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0 ∧
    ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0 ∧
    (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x)=0 ∧
    (d.map (Polynomial.mapRingHom jK)).eval (C x)=0:=by
 classical
 let n₀:=native z₀ h₀
 let a:=(f.F.coeff 1).coeff 4
 obtain ⟨ρ,mon,bounded,simple,count,good⟩:=native_exterior_rho6411 n₀.D mid
 obtain ⟨recv,g,u,v,E,gn,cap,exc,_,rep,der,cop,_⟩:=
  native_receiver_pencil_full6411 hq S P Az native h₀ h₁ sep low geom clean mid large
 let z0: ↥S:=⟨z₀,h₀⟩
 let G:Finset K:=((Finset.univ:Finset (↥S)) \ E).image Subtype.val
 have gcard:G.card=S.card-E.card:=by
  rw[show G=((Finset.univ:Finset (↥S)) \ E).image Subtype.val from rfl,
   Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_sdiff_of_subset (Finset.subset_univ _),
   Finset.card_univ,Fintype.card_coe]
 have room:mixed q f.F< G.card:=by rw[gcard];omega
 have μn:jK (Ndom.coeff 1)≠0:=(_root_.map_ne_zero jK).mpr locator_structure.2.1
 have anz (z:↥S):((native z.val z.property).D.gj 2).map jK≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr (native z.val z.property).D.g2_ne_zero
 refine ⟨ρ,mon,bounded,simple,count,?_⟩
 intro x hx
 obtain ⟨odd,away,cx⟩:=good x hx
 have nx:(Ndom.map jK).eval x≠0:=map_locator_at x away
 let m:=((n₀.D.gj 2).map jK).rootMultiplicity x
 have two:2≤ m:=by
  have key:=(receiver_odd_exterior_pole _ _ _ _ _ _ _ x μn (anz z0) gn nx cx odd (der z0) (rep z0)).2
  change 4*_+1=3*m at key
  omega
 have fixed (z':K) (hz:z'∈G):(X-C x)^m∣(a.map (evalRingHom z')).map jK:=by
  obtain ⟨s,hs,rs⟩:=Finset.mem_image.mp hz
  subst z'
  have hh:s∉E:=(Finset.mem_sdiff.mp hs).2
  dsimp only[a]
  rw[←(native s.val s.property).leading_specialization]
  exact anchor_pole_persists6411 _ _ _ _ _ _ _ _ _ _ _ x μn (anz z0) gn nx cx odd
   (der z0) (rep z0) (anz s) (cop s hh) (der s) (rep s)
 have spec:n₀.D.gj 2=a.map (evalRingHom z₀):=n₀.leading_specialization
 have em:((a.map (evalRingHom z₀)).map jK).rootMultiplicity x=m:=by rw[←spec]
 have un:((a.map (evalRingHom z₀)).map jK)≠0:=by rw[←spec];exact anz z0
 have van:=native_odd_fixed_jet6411 jK a d red G (fun i=>(coefficient_mixed_height f.F q _ 1 4 i le_rfl).trans_lt room)
  z₀ x un m em odd two fixed
 have nz:((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0:=by
  intro z
  have eq:=spatial_eval_seed6411 ((f.F.coeff 1).coeff 0) z₀ x
  rw[z,eval_zero,←NativeAt.constant_specialization6411 n₀] at eq
  exact cx eq.symm
 exact ⟨away,cx,nz,van⟩
end
section
open B6401Params B6401ListAndMCA B6401ContactKerD B6401QuotInterp B6402HardFactor B6407Table4Common
open B6407NativeLabelAssembly B6407ZeroMiddle B6407GradedShear B6402MixedDegree B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
theorem native_exterior_units6411 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I) (native:∀ z∈S,NativeAt f z (P z) (Az z))
  (z₀:K) {p₀:K[X]} {A₀:Finset I} (base:NativeAt f z₀ p₀ A₀)
  (mid:(f.F.coeff 1).coeff 2=0)
  (r:K[X]) (mon:r.Monic)
  (roots:∀ x:L,(r.map jK).eval x=0→((base.D.gj 0).map jK).eval x≠0 ∧
    ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0):
  ∃ bad:Finset K,bad.card≤ r.natDegree*mixed q f.F ∧
   ∀ z∈S,z∉bad→IsCoprime r (((evalZContact f.F z).coeff 1).eval (P z)):=by
 classical
 let c:=(f.F.coeff 1).coeff 0
 let a:=(f.F.coeff 1).coeff 4
 let E:=(r.map jK).roots.toFinset
 let zeroSeeds (x:L):=S.filter fun z=> ((c.map (evalRingHom z)).map jK).eval x=0
 have rn:(r.map jK)≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
 have root (x:L) (hx:x∈E):(r.map jK).eval x=0:=(mem_roots rn).mp (Multiset.mem_toFinset.mp hx)
 have cnt (x:L) (hx:x∈E):(zeroSeeds x).card≤ mixed q f.F:=by
  by_contra! large
  have short (n:ℕ):(c.coeff n).natDegree<(zeroSeeds x).card:=
   (coefficient_mixed_height f.F q _ 1 0 n le_rfl).trans_lt large
  have ev (z:K) (hz:z∈zeroSeeds x):X-C x∣(c.map (evalRingHom z)).map jK:=
   dvd_iff_isRoot.mpr (Finset.mem_filter.mp hz).2
  have div:=divisor_interpolate jK c (X-C x) (zeroSeeds x) short ev z₀
  apply (roots x (root x hx)).1
  rw[NativeAt.constant_specialization6411 base]
  exact dvd_iff_isRoot.mp div
 let bad:=E.biUnion zeroSeeds
 have price:bad.card≤ r.natDegree*mixed q f.F:=by
  have n:=Finset.card_biUnion_le (s:=E) (t:=zeroSeeds)
  have le:=Finset.sum_le_sum cnt
  have rc:E.card≤ r.natDegree:=(Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw[natDegree_map]))
  exact n.trans (le.trans (by simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (mixed q f.F) rc))
 refine ⟨bad,price,?_⟩
 intro z hz good
 let nz:=native z hz
 have mid':nz.D.gj 1=0:=by rw[nz.middle_specialization,mid,Polynomial.map_zero]
 apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr
 intro x
 simp only[aeval_def,eval₂_eq_eval_map]
 by_cases hx:(r.map jK).eval x=0
 ·right
  have xmem:x∈E:=Multiset.mem_toFinset.mpr ((mem_roots rn).mpr hx)
  have cc:((c.map (evalRingHom z)).map jK).eval x≠0:=by
   intro zz
   exact good (Finset.mem_biUnion.mpr ⟨x,xmem,Finset.mem_filter.mpr ⟨hz,zz⟩⟩)
  have ax:((nz.D.gj 2).map jK).eval x=0:=by
   rw[nz.leading_specialization,←spatial_eval_seed6411,(roots x hx).2,eval_zero]
  have eq:nz.D.f1=(evalZContact f.F z).coeff 1:=by
   rw[←nz.contact]
   unfold KerD45Data.f1
   rfl
  rw[←eq,native_zero_middle_slope nz.D mid',eval_add,eval_mul,eval_C,eval_C,
   Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,ax,zero_mul,zero_add,
   NativeAt.constant_specialization6411 nz]
  exact cc
 ·exact Or.inl hx
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
section
/-! ### `JetCap1` Exterior Structural Breaker (`64.19+`):
Proves `JetCap1 p n` (`n + i < j → (p.coeff j).coeff i = 0`) for the graded shear resultant
at exterior common roots of `((F.coeff 1).coeff 4)` and its derivative, cutting the imposed
exterior test slope in half again from `4*h` (`JetCap2`) to `2*h` (`j ≤ J + 3*s + 2*h`)
with the exact same intercept `J + 3*s`. -/
namespace ProximityPrize.SubmissionBinaryLower.B6419ExteriorBreaker
open Polynomial
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401Params
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open B6402LocatorDivision B6402LocatorOrder B6402FibreSlice B6402ExceptionalSystem
open B6402ExceptionalFibres B6402ExceptionalSupport B6402HardFactor
open B6407HomogeneousShear B6407GradedShear B6407MixedGradedShear B6407MixedRegular B6407ScaledShearPullback B6402QuotientSpace
open B6407NativeLabelAssembly B6407NativePlace B6407Table4Common B6407ZeroMiddle
open ReceiverExteriorJets6411 P64LineOrder P64Caps.Weighted BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
section ExteriorTestsSlope2
variable {K₀:Type} [Field K₀] [CharP K₀ 2]
variable {w W s q T:ℕ}
abbrev ExteriorTests2 (b J s cap deg:ℕ):=
 Σ h:Fin b,Fin (J+3*s+2*h.val+1) × Fin (cap+1) × Fin deg
noncomputable def exteriorTests2 (F:ContactPoly (Polynomial K₀)) (rho:K₀[X]) (b J cap:ℕ):
  Global K₀ w W s q T →ₗ[K₀] (ExteriorTests2 b J s cap rho.natDegree→K₀):=
 LinearMap.pi fun ⟨h,j,l,i⟩=>
  (lcoeff K₀ i.val).comp ((modByMonicHom rho).comp ((hasseDeriv (2*h.val)).comp
   (((lcoeff (Polynomial K₀) l.val).restrictScalars K₀).comp (Polynomial.Bivariate.swap.toLinearMap.comp
    (((lcoeff (Polynomial (Polynomial K₀)) j.val).restrictScalars K₀).comp (nativeResMap6411 F))))))
theorem exteriorTests2_dvd (F:ContactPoly (Polynomial K₀)) (rho:K₀[X]) (hm:rho.Monic)
  (b J cap:ℕ) (u:Global K₀ w W s q T) (hu:exteriorTests2 F rho b J cap u=0)
  {h j l:ℕ} (hh:h<b) (hj:j≤ J+3*s+2*h) (hl:l≤ cap):
  rho∣hasseDeriv (2*h) ((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l):=by
 by_cases one:rho=1
 ·rw[one];exact one_dvd _
 apply (modByMonic_eq_zero_iff_dvd hm).mp
 ext i
 rw[coeff_zero]
 by_cases hi:i < rho.natDegree
 ·exact congrFun hu ⟨⟨h,hh⟩,⟨j,Nat.lt_succ_of_le hj⟩,⟨l,by omega⟩,⟨i,hi⟩⟩
 ·exact coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt _ hm one).trans_le (by omega))
theorem exteriorTests2_root {L₀:Type*} [Field L₀] (e:K₀ →+* L₀)
  (F:ContactPoly (Polynomial K₀)) (rho:K₀[X]) (hm:rho.Monic) (b J cap:ℕ)
  (u:Global K₀ w W s q T) (hu:exteriorTests2 F rho b J cap u=0)
  {h j l:ℕ} (hh:h<b) (hj:j≤ J+3*s+2*h) (hl:l≤ cap)
  {x:L₀} (hx:(rho.map e).eval x=0):
  (taylor x ((((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l)).map e)).coeff (2*h)=0:=by
 obtain ⟨v,hv⟩:=exteriorTests2_dvd F rho hm b J cap u hu hh hj hl
 rw[taylor_coeff,hasseDeriv_map,hv,Polynomial.map_mul,eval_mul,hx,zero_mul]
theorem exteriorTests2_card (b J s cap deg:ℕ):
  Fintype.card (ExteriorTests2 b J s cap deg) =
  (∑ h:Fin b,(J+3*s+2*h.val+1))*(cap+1)*deg:=by
 simp only[ExteriorTests2,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 simp only[Finset.sum_mul,Nat.mul_assoc]
private theorem exterior_swap_coeff2 {R:Type*} [CommRing R] (P:Polynomial R[X]) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,Polynomial.map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
theorem exteriorTests2_low {L₀:Type} [Field L₀] [CharP L₀ 2] {H:ℕ}
  (e:K₀ →+* L₀) (F:ContactPoly (Polynomial K₀)) (rho:K₀[X]) (hr:rho.Monic)
  (b J:ℕ) (u:Global K₀ w W s q T) (hw:0<w) (height:B6402MixedDegree.mixed q F≤ H)
  (hu:exteriorTests2 F rho b J (T+s*H) u=0) {x:L₀} (hx:(rho.map e).eval x=0)
  {h j:ℕ} (hh:h<b) (hj:j≤ J+3*s+2*h):
  ((lineShiftHom x 0 (liftExterior6411 e (resultant F (source q T u) 1 s))).coeff j).coeff (2*h)=0:=by
 ext l
 rw[coeff_zero,exterior_shift_coord6411]
 by_cases good:l≤ T+s*H
 ·exact exteriorTests2_root e F rho hr b J (T+s*H) u hu hh hj good hx
 ·have hz:(Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l=0:=by
   ext a
   rw[coeff_zero,exterior_swap_coeff2]
   by_contra ne
   have z:=B6402RegularSystem.resultant_weight F (source q T u) q H T s height
    (source_bounds hw u).2.2.2 a j l ne
   simp only[zero_mul,zero_add,one_mul] at z
   omega
  rw[hz,Polynomial.map_zero,map_zero,coeff_zero]
end ExteriorTestsSlope2
section TightJetCap1
private def JetCap1 {R:Type*} [CommRing R] (p:R[X][X]) (n:ℕ):Prop:=
 ∀ (i j:ℕ),n+i<j→(p.coeff j).coeff i=0
private theorem jet1_add {R:Type*} [CommRing R] {p q:R[X][X]} {n:ℕ}
  (hp:JetCap1 p n) (hq:JetCap1 q n):JetCap1 (p+q) n:=by
 intro i j e;simp only[coeff_add,hp i j e,hq i j e,zero_add]
private theorem jet1_mul {R:Type*} [CommRing R] {p q:R[X][X]} {m n:ℕ}
  (hp:JetCap1 p m) (hq:JetCap1 q n):JetCap1 (p*q) (m+n):=by
 intro i j e
 rw[coeff_mul,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro ab hab
 have eq:=Finset.HasAntidiagonal.mem_antidiagonal.mp hab
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 intro xy hxy
 have eq':=Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
 by_cases h:m+xy.1<ab.1
 ·rw[hp _ _ h,zero_mul]
 ·rw[hq _ _ (by omega),mul_zero]
private theorem jet1_pow {R:Type*} [CommRing R] {p:R[X][X]} {n:ℕ}
  (hp:JetCap1 p n) (k:ℕ):JetCap1 (p^k) (k*n):=by
 induction k with
 | zero=>
  intro i j hj
  have pos:j≠0:=by omega
  have e:(1:R[X][X]).coeff j=0:=coeff_eq_zero_of_natDegree_lt (by simpa using Nat.pos_of_ne_zero pos)
  rw[pow_zero,e,coeff_zero]
 | succ k ih=> rw[pow_succ,Nat.succ_mul];exact jet1_mul ih hp
private theorem jet1_mono {R:Type*} [CommRing R] {p:R[X][X]} {m n:ℕ}
  (hp:JetCap1 p m) (h:m≤ n):JetCap1 p n:=by
 intro i j e;exact hp _ _ (by omega)
private theorem jet1_constant {R:Type*} [CommRing R] (p:R[X]):JetCap1 (C p:R[X][X]) 0:=by
 intro i j h
 have e:j≠0:=by omega
 simp[coeff_C,e]
private theorem jet1_Y {R:Type*} [CommRing R]:JetCap1 (X:R[X][X]) 1:=by
 intro i j h
 have e:j≠1:=by omega
 simp[coeff_X,Ne.symm e]
private theorem jet1_sum {R ι:Type*} [CommRing R] (s:Finset ι) (p:ι→R[X][X]) (n:ℕ)
  (h: ∀ a∈s,JetCap1 (p a) n):JetCap1 (∑ a∈s,p a) n:=by
 intro i j b
 rw[finsetSum_coeff,finsetSum_coeff]
 exact Finset.sum_eq_zero (fun a ha=> h a ha i j b)
private theorem jet1_scored_block {R:Type*} [CommRing R] (A B₁ lin:R[X][X]) (c:R[X])
  (J s d e k:ℕ) (free:JetCap1 A 4) (slope:JetCap1 B₁ 2) (shear:JetCap1 lin 3)
  (edge:e=d-J) (grade:d≤ J+s) (kr:k+e≤ s) (kn:k+e≤ d):
  JetCap1 (C c*lin^e*A^k*B₁^(s-e-k)*(X:R[X][X])^(d-e-k)) (J+3*s):=by
 have h:=jet1_mul (jet1_mul (jet1_mul (jet1_mul (jet1_constant c) (jet1_pow shear e))
  (jet1_pow free k)) (jet1_pow slope (s-e-k))) (jet1_pow jet1_Y (d-e-k))
 apply jet1_mono h
 simp only[zero_add,Nat.mul_one]
 omega
private theorem padded_mul1 {R:Type*} [CommRing R] (F G H:R[X]) (n m:ℕ)
  (hn:G.natDegree≤ n) (hm:H.natDegree≤ m) (hf:F.natDegree≤1):
  resultant F (G*H) 1 (n+m)=resultant F G 1 n*resultant F H 1 m:=by
 let g:=G.natDegree
 let h:=H.natDegree
 have nr:n=g+(n-g):=by dsimp only[g];omega
 have mr:m=h+(m-h):=by dsimp only[h];omega
 have lhs:n+m=(g+h)+((n-g)+(m-h)):=by dsimp only[g,h];omega
 have mul:=resultant_mul_right F G H 1 hf
 rw[lhs,resultant_add_right_deg _ _ _ _ _ natDegree_mul_le,mul]
 rw[nr,resultant_add_right_deg _ _ _ _ _ (by rfl:G.natDegree≤ g)]
 rw[mr,resultant_add_right_deg _ _ _ _ _ (by rfl:H.natDegree≤ h)]
 simp only[← nr,← mr,pow_add]
 ring
private theorem padded_pow1 {R:Type*} [CommRing R] (F H:R[X]) (n:ℕ)
  (hH:H.natDegree≤1) (hf:F.natDegree≤1):
  resultant F (H^n) 1 n=(resultant F H 1 1)^n:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[pow_succ,padded_mul1 F (H^n) H n 1 ((natDegree_pow_le_of_le n hH).trans (by simp)) hH hf,
   ih,pow_succ]
private theorem diagonal_coeff1 {R:Type*} [CommRing R] (G:R[X][X]) (d k:ℕ) (h:Homogeneous d G):
  G.coeff k=C ((G.coeff k).coeff (d-k))*X^(d-k):=by
 rw[C_mul_X_pow_eq_monomial]
 apply Polynomial.ext
 intro j
 by_cases e:j=d-k
 ·subst j;simp
 ·rw[coeff_monomial,Finsupp.single_apply,if_neg (Ne.symm e),h _ _ (by omega)]
private theorem diagonal_vanish1 {R:Type*} [CommRing R] (G:R[X][X]) (d k:ℕ)
  (h:Homogeneous d G) (dk:d<k):G.coeff k=0:=by
 apply Polynomial.ext
 intro j
 rw[h _ _ (by omega),coeff_zero]
private theorem mapped_homogeneous1 {R B:Type*} [CommRing R] [CommRing B] (φ:R →+* B)
  (G:R[X][X]) (d:ℕ) (h:Homogeneous d G):Homogeneous d (G.map (Polynomial.mapRingHom φ)):=by
 intro k j e
 simp only[coeff_map,Polynomial.coe_mapRingHom,h k j e,map_zero]
private theorem res_mapped_shear1 {R:Type*} [CommRing R] [CharP R 2] (F:R[X][X][X])
  (a b:R[X]):resultant F (nativeLinear a b) 1 1=C a*F.coeff 0+C b*X*F.coeff 1:=by
 rw[resultant_deg1_char2]
 simp[Finset.sum_range_succ,nativeLinear,coeff_mul_X,add_comm]
private theorem mapped_line1 {R B:Type*} [CommRing R] [CommRing B] (φ:R →+* B) (a b:R):
  (nativeLinear a b).map (Polynomial.mapRingHom φ)=nativeLinear (φ a) (φ b):=by
 simp only[nativeLinear,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
  Polynomial.coe_mapRingHom]
private theorem resolved_graded_jets1 {R:Type*} [CommRing R] [CharP R 2]
  (F G:R[X][X][X]) (a b:R[X]) (J s d e:ℕ)
  (linear:F.natDegree≤1) (gdeg:G.natDegree≤ s-e) (graded:Homogeneous (d-e) G)
  (ee:e=d-J) (es:e≤ s) (ds:d≤ J+s)
  (free:JetCap1 (F.coeff 0) 4) (slope:JetCap1 (F.coeff 1) 2)
  (shear:JetCap1 (C a*F.coeff 0+C b*X*F.coeff 1) 3):
  JetCap1 (resultant F (nativeLinear a b^e*G) 1 s) (J+3*s):=by
 classical
 let lin:=nativeLinear a b
 have ldeg:lin.natDegree≤1:=by
  dsimp only[lin,nativeLinear]
  apply (natDegree_add_le _ _).trans
  apply max_le
  ·exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  ·rw[natDegree_C];decide
 have lp:(lin^e).natDegree≤ e:=(natDegree_pow_le_of_le e ldeg).trans (by simp)
 change JetCap1 (resultant F (lin^e*G) 1 s) _
 have h:=padded_mul1 F (lin^e) G e (s-e) lp gdeg linear
 rw[Nat.add_sub_of_le es] at h
 rw[h,padded_pow1 F lin e ldeg linear,show resultant F lin 1 1=_ from res_mapped_shear1 F a b,
  resultant_deg1_char2,Finset.mul_sum]
 apply jet1_sum
 intro k hk
 have ks:k≤ s-e:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
 by_cases dk:k≤ d-e
 ·rw[diagonal_coeff1 G _ _ graded]
  have ej:=jet1_scored_block (F.coeff 0) (F.coeff 1) (C a*F.coeff 0+C b*X*F.coeff 1)
   ((G.coeff k).coeff (d-e-k)) J s d e k free slope shear ee ds (by omega) (by omega)
  convert ej using 1<;>ring
 ·rw[diagonal_vanish1 G _ _ graded (by omega),zero_mul,zero_mul,mul_zero]
  intro i j _;simp
private theorem native_graded_jet1_cap {R F:Type*} [CommRing R] [CharP R 2] [Field F] [CharP F 2]
  (φ:F[X][X] →+* R[X]) (f:R[X][X][X]) (a:F[X][X]) (w W s q T J:ℕ) (hw:0<w)
  (u:GradedSlots w W s q T J a.natDegree (seedDegree a)→F)
  (linear:f.natDegree≤1) (free:JetCap1 (f.coeff 0) 4) (slope:JetCap1 (f.coeff 1) 2)
  (shear:JetCap1 (C (φ a)*f.coeff 0+C (φ a.derivative)*X*f.coeff 1) 3):
  JetCap1 (resultant f ((gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ)) 1 s) (J+3*s):=by
 classical
 let Ds:=Grades w W s q T J a.natDegree (seedDegree a)
 let r:Ds→ℕ:=fun d=> cut J d.val.val
 let B (d:Ds):=(gradedSlice a w W s q T J u d).map (Polynomial.mapRingHom φ)
 let H (d:Ds):=nativeLinear (φ a) (φ a.derivative)^(r d)*B d
 have term (d:Ds):JetCap1 (resultant f (H d) 1 s) (J+3*s):=by
  obtain ⟨_,sl,_,_⟩:=source_bounds hw
   (B6407GradedShear.extend w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
    (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val) (fun i=> u ⟨d,i⟩))
  have gr:=diagonal_source hw (fun i=> u ⟨d,i⟩)
  change Homogeneous (d.val.val-r d) (gradedSlice a w W s q T J u d) at gr
  change (gradedSlice a w W s q T J u d).natDegree≤ s-r d at sl
  have rr:=d.property.2.1
  change r d≤ s at rr
  exact resolved_graded_jets1 f (B d) (φ a) (φ a.derivative) J s d.val.val (r d) linear
   (natDegree_map_le.trans sl) (mapped_homogeneous1 φ _ _ gr) rfl rr
   (by dsimp only[r,cut] at rr;omega) free slope shear
 have gs:(gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ) = ∑ d:Ds,H d:=by
  change (∑ d:Ds,nativeLinear a a.derivative^(r d)*gradedSlice a w W s q T J u d).map _=_
  simp only[Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,mapped_line1,H,B]
 rw[gs]
 have addRes:resultant f (∑ d:Ds,H d) 1 s = ∑ d:Ds,resultant f (H d) 1 s:=by
  simp only[resultant_deg1_char2,finsetSum_coeff,Finset.sum_mul]
  rw[Finset.sum_comm]
 rw[addRes]
 exact jet1_sum _ _ _ (fun d _=> term d)
private theorem chart_zero1 (e:K →+* L) (x:L) (p:K[X][X]):
  (exteriorChart6411 e x p).coeff 0=(p.map (Polynomial.mapRingHom e)).eval (C x):=by
 change (taylor (C x) _).coeff 0=_
 rw[taylor_coeff_zero,Polynomial.coe_mapRingHom]
private theorem chart_one1 (e:K →+* L) (x:L) (p:K[X][X]):
  (exteriorChart6411 e x p).coeff 1=(p.derivative.map (Polynomial.mapRingHom e)).eval (C x):=by
 change (taylor (C x) _).coeff 1=_
 rw[taylor_coeff,hasseDeriv_one,Polynomial.coe_mapRingHom,derivative_map]
private theorem slope_odd_coeffs1 (F:ContactPoly (Polynomial K)) (lin:F.natDegree≤1)
  (inv:contactDeriv F=0):(F.coeff 1).coeff 1=0∧(F.coeff 1).coeff 3=0:=by
 have d:=(contact_coefficients F lin inv).1
 have eq0:=congrArg (fun p:BiPoly (Polynomial K)=> p.coeff 0) d
 have eq2:=congrArg (fun p:BiPoly (Polynomial K)=> p.coeff 2) d
 simp only[coeff_derivative,coeff_zero] at eq0 eq2
 constructor
 ·simpa using eq0
 ·have cast:((2:ℕ):K[X][X])+1=1:=by rw[Nat.cast_ofNat,CharTwo.two_eq_zero,zero_add]
  rw[cast,mul_one] at eq2
  exact eq2
theorem source_exterior_high_jetcap1 (e:K →+* L) (x:L) (F:ContactPoly (Polynomial K))
  (d:K[X][X]) (red:IsReduced ((F.coeff 1).coeff 4) d)
  (lin:F.natDegree≤1) (inv:contactDeriv F=0) (f0:(F.coeff 0).natDegree≤5)
  (f1:(F.coeff 1).natDegree≤4) (mid:(F.coeff 1).coeff 2=0)
  (van:((((F.coeff 1).coeff 4).map (Polynomial.mapRingHom e)).eval (C x))=0 ∧
      (((F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom e)).eval (C x)=0 ∧
      (d.map (Polynomial.mapRingHom e)).eval (C x)=0)
  (w W s q T J:ℕ) (hw:1<w) (u:Global K w W s q T)
  (cap:(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J):
  JetCap1 ((resultant F (source q T u) 1 s).map (exteriorChart6411 e x)) (J+3*s):=by
 let φ:=exteriorChart6411 e x
 let f:=F.map (Polynomial.mapRingHom φ)
 have Fcoef0 (k n:ℕ):((f.coeff k).coeff n).coeff 0 =
   ((((F.coeff k).coeff n).map (Polynomial.mapRingHom e)).eval (C x)):=by
  simp only[f,coeff_map,Polynomial.coe_mapRingHom,φ,chart_zero1]
 have Fcoef1 (k n:ℕ):((f.coeff k).coeff n).coeff 1 =
   ((((F.coeff k).coeff n).derivative.map (Polynomial.mapRingHom e)).eval (C x)):=by
  simp only[f,coeff_map,Polynomial.coe_mapRingHom,φ,chart_one1]
 have top (k:ℕ):(f.coeff k).natDegree≤(F.coeff k).natDegree:=by
  change ((F.map (Polynomial.mapRingHom φ)).coeff k).natDegree≤_
  simp only[coeff_map,Polynomial.coe_mapRingHom]
  exact natDegree_map_le
 obtain ⟨one,three⟩:=slope_odd_coeffs1 F lin inv
 have fa (j:ℕ) (small:4<j):((f.coeff 0).coeff j).coeff 0=0:=by
  by_cases h:5<j
  ·rw[coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt h)),coeff_zero]
  ·have z:j=5:=by omega
   rw[z,Fcoef0,contact_leading F lin inv]
   exact van.2.1
 have fb0 (j:ℕ) (small:0<j):((f.coeff 1).coeff j).coeff 0=0:=by
  by_cases h:4<j
  ·rw[coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt h)),coeff_zero]
  ·rw[Fcoef0]
   have cases:j=1∨j=2∨j=3∨j=4:=by omega
   rcases cases with rfl | rfl | rfl | rfl
   ·simp[one]
   ·simp[mid]
   ·simp[three]
   ·exact van.1
 have fb1 (j:ℕ) (small:0<j):((f.coeff 1).coeff j).coeff 1=0:=by
  by_cases h:4<j
  ·rw[coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt h)),coeff_zero]
  ·rw[Fcoef1]
   have cases:j=1∨j=2∨j=3∨j=4:=by omega
   rcases cases with rfl | rfl | rfl | rfl
   ·simp[one]
   ·simp[mid]
   ·simp[three]
   ·exact van.2.1
 have capA:JetCap1 (f.coeff 0) 4:=by
  intro i j hj
  cases i with
  | zero=> exact fa j (by omega)
  | succ i'=>
   rw[coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt (by omega))),coeff_zero]
 have capB:JetCap1 (f.coeff 1) 2:=by
  intro i j hj
  match i with
  | 0=> exact fb0 j (by omega)
  | 1=> exact fb1 j (by omega)
  | i'+2=>
   rw[coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt (by omega))),coeff_zero]
 have den0:(φ d).coeff 0=0:=(chart_zero1 e x d).trans van.2.2
 have capLin:JetCap1 (C (φ d)*f.coeff 0+C (φ d.derivative)*X*f.coeff 1) 3:=by
  apply jet1_add
  ·intro i j hj
   rw[coeff_C_mul]
   match i with
   | 0=> rw[mul_coeff_zero,den0,zero_mul]
   | 1=>
    rw[coeff_mul,Finset.Nat.sum_antidiagonal_succ]
    simp only[Finset.Nat.antidiagonal_zero,Finset.sum_singleton,den0,zero_mul,zero_add,fa j (by omega),mul_zero]
   | i'+2=>
    rw[coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt (by omega))),mul_zero,coeff_zero]
  ·exact jet1_mono (jet1_mul (jet1_mul (jet1_constant (φ d.derivative)) jet1_Y) capB) (by decide)
 obtain ⟨ci,cs,cw,ct⟩:=source_bounds (show 0<w by omega) u
 obtain ⟨v,ve⟩:=gradedSource_complete red.1 red.2.1 w W s q T J hw (source q T u) ci cw cs ct cap
 have bound:=native_graded_jet1_cap φ f d w W s q T J (by omega) v (natDegree_map_le.trans lin) capA capB capLin
 rw[ve] at bound
 have eq:=resultant_map_map (R:=BiPoly (Polynomial K)) (S:=BiPoly (Polynomial L))
  F (source q T u) 1 s (Polynomial.mapRingHom (exteriorChart6411 e x))
 exact (congrArg (fun p:L[X][X][X]=> JetCap1 p (J+3*s)) eq).mp bound
end TightJetCap1
section DescentAndCapture
private theorem exterior_factorization_jetcap1 (r:K[X]) (mon:r.Monic)
  (simple: ∀ x:L,(r.map jK).rootMultiplicity x≤1):
  r.map jK = ∏ x∈(r.map jK).roots.toFinset,(X-C x):=by
 classical
 let p:=r.map jK
 have nd:p.roots.Nodup:=Multiset.nodup_iff_count_le_one.mpr (by
  intro x
  rw[count_roots];exact simple x)
 change p=(p.roots.toFinset.val.map (fun x:L=> X-C x)).prod
 rw[Multiset.toFinset_val,Multiset.dedup_eq_self.mpr nd]
 exact (IsAlgClosed.splits p).eq_prod_roots_of_monic (mon.map _)
private theorem shift_chart_spatial_jetcap1 (x:L) (Q:BiPoly (Polynomial K)) (n j:ℕ):
  ((lineShiftHom x 0 (liftExterior6411 jK Q)).coeff j).coeff n =
  ((Q.map (exteriorChart6411 jK x)).coeff j).coeff n:=by
 apply Polynomial.ext
 intro l
 rw[exterior_shift_coord6411]
 rw[coeff_map]
 change _=((taylor (C x) ((Q.coeff j).map (Polynomial.mapRingHom jK))).coeff n).coeff l
 exact (exterior_shift_seed6411 jK (Q.coeff j) x n l).symm
theorem native_exterior_factor_jetcap1 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (mid:(f.F.coeff 1).coeff 2=0)
  (W s T J depthE:ℕ)
  (ρ:K[X]) (mon:ρ.Monic) (simple: ∀ x:L,(ρ.map jK).rootMultiplicity x≤1)
  (root: ∀ x:L,(ρ.map jK).eval x=0 →
    ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0 ∧
    ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0 ∧
    (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x)=0 ∧
    (den.map (Polynomial.mapRingHom jK)).eval (C x)=0)
  (u:Global K wY W s q T)
  (cap:(changedOrdinate (shearRatio den) (source q T u)).natDegree≤ J)
  (tests:exteriorTests2 f.F ρ depthE J (T+s*mixed q f.F) u=0):
  spatialEmbed6411 (ρ^(2*depthE))∣resultant f.F (source q T u) 1 s:=by
 classical
 let G:=source q T u
 let Q:=resultant f.F G 1 s
 let e:=Polynomial.mapRingHom jK
 let FL:=mapCPoly e f.F
 let sourceL:=mapCPoly e G
 have ci:=source_bounds (wY:=wY) (by decide) u
 have lin:FL.natDegree≤1:=by
  dsimp only[FL,mapCPoly,Polynomial.coe_mapRingHom]
  exact natDegree_map_le.trans f.slope.le
 have dg:sourceL.natDegree≤ s:=by
  dsimp only[sourceL,mapCPoly,Polynomial.coe_mapRingHom]
  exact natDegree_map_le.trans ci.2.1
 have invF:contactDeriv FL=0:=by rw[← mapCPoly_contact,f.invariant,map_zero]
 have invG:contactDeriv sourceL=0:=by
  change contactDeriv (mapCPoly e G)=0
  rw[← mapCPoly_contact,show contactDeriv G=0 from ci.1,map_zero]
 have equiv:resultant FL sourceL 1 s=liftExterior6411 jK Q:=by
  exact resultant_map_map (R:=BiPoly (Polynomial K)) (S:=BiPoly (Polynomial L)) f.F G 1 s
   (liftExterior6411 jK)
 have rn:ρ.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
 apply exterior_divisor_descends6411 jK ρ mon (ρ.map jK).roots.toFinset
  (exterior_factorization_jetcap1 ρ mon simple) depthE
 intro x hx
 have z:(ρ.map jK).eval x=0:=(mem_roots rn).mp (Multiset.mem_toFinset.mp hx)
 obtain ⟨un,van⟩:=root x z
 have regular: ¬C ((X:L[X][X])-C (C x))∣FL.coeff 1:=by
  intro hyp
  rw[C_dvd_iff_dvd_coeff] at hyp
  have div:=hyp 0
  have zz:=dvd_iff_isRoot.mp div
  apply un
  change ((FL.coeff 1).coeff 0).eval (C x)=0 at zz
  simpa only [FL,mapCPoly,Polynomial.coe_mapRingHom,coeff_map,e] using zz
 have high:=source_exterior_high_jetcap1 jK x f.F den red f.slope.le f.invariant (f.degree 0) f.quartic.le mid van
  wY W s q T J (by decide) u cap
 let QL:=resultant FL sourceL 1 s
 rw[← equiv]
 apply B6402RegularLocator.locator_of_tests FL sourceL x 0 depthE s QL.natDegree 0 lin dg invF invG regular
 ·change QL.natDegree≤ QL.natDegree+4*s;omega
 ·intro i j h;omega
 ·intro i hi j _ _
  rw[equiv]
  by_cases low:j≤ J+3*s+2*i
  ·exact exteriorTests2_low jK f.F ρ mon depthE J u (by decide) le_rfl tests z hi low
  ·rw[shift_chart_spatial_jetcap1]
   exact high (2*i) j (by omega)
end DescentAndCapture
end ProximityPrize.SubmissionBinaryLower.B6419ExteriorBreaker
end
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport
open B6407MixedGradedShear B6407NativeLabelAssembly
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407HybridP64 (linePow eval_linePow)
open B6407LabelFibre (exceptional)
open B6407MixedTotal (regular three)
open B6401FactorBound (G_val)
open B6419ExteriorBreaker
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
end
end UnitGroupOfZeroMiddleHybridDebt6407

section UnitBlockZ50Capture
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6402HardFactor B6402MixedDegree B6402PrimarySystem
open B6402LocalMoments B6402ExceptionalSystem B6407MixedGradedShear
open B6407TotalDegree (seeds_exact)
open B6407LabelFibre (exceptional)
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def tailBillZ50 (s J T H depth d:ℕ):ℤ:=
 ∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*((T:ℤ)+i*H+1)+((J:ℤ)+5*i+1)*H))
def tailDebtZ50 (p:Plan) (q H:ℕ) (c:Fin 6):ℤ:=
 if c=2 then tailBillZ50 p.s (p.J+p.s) (q*p.seed) H p.u 4 else
 if c=4 then tailBillZ50 p.s (p.J+p.s) (q*p.seed) H p.v 1 else 0
def classDebtZ50 (p:Plan) (q H:ℕ) (n:Fin 6→ℕ):ℤ:=
 ∑ c,(n c:ℤ)*(primaryDebt p q H c+regularDebt p q H c+tailDebtZ50 p q H c)
theorem tail_bill_boundZ50 (s J T H depth d:ℕ) (hT:H≤ T) (hJ:d≤ J):
  (∑ i:Fin depth,(((testBox49 s J T H i.val).card:ℤ)-(auxBox49 s J T H d i.val).card))≤
   tailBillZ50 s J T H depth d:=by
 unfold tailBillZ50
 rw[←Fin.sum_univ_eq_sum_range]
 apply Finset.sum_le_sum
 intro i _
 unfold testBox49 auxBox49
 rw[card_box,card_box]
 have h:H≤ T+i.val*H:=hT.trans (Nat.le_add_right ..)
 have j:d≤ J+5*i.val:=hJ.trans (Nat.le_add_right ..)
 push_cast [Nat.cast_sub h,Nat.cast_sub j]
 have nn:0≤((s:ℤ)+2*(i:ℕ)+1)*((d:ℤ)*H):=by positivity
 nlinarith only[nn]
private theorem class_regular {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (cap:f.k i≤3):
  i∈regularSites f↔pointClass f i=1∨pointClass f i=3:=by
 interval_cases k:f.k i<;>by_cases ex:exceptional f i<;>simp[regularSites,pointClass,k,ex]
private theorem class_exceptional {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (cap:f.k i≤3):
  i∈exceptionalSites f↔pointClass f i=2∨pointClass f i=4:=by
 interval_cases k:f.k i<;>by_cases ex:exceptional f i<;>simp[exceptionalSites,pointClass,k,ex]
private theorem class_tail_values {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (cap:f.k i≤3) (ex:i∈exceptionalSites f):
  (pointClass f i=2∧tailDegree f i=4)∨(pointClass f i=4∧tailDegree f i=1):=by
 have h:=(Finset.mem_filter.mp ex).2
 rcases h.1 with one|two
 ·exact Or.inl ⟨by simp[pointClass,one,h.2],by simp[tailDegree,one]⟩
 ·exact Or.inr ⟨by simp[pointClass,two,h.2],by simp[tailDegree,two]⟩
private theorem cast_sum_sub {J:Type*} [Fintype J] (a b:J→ℕ):
  ((∑ i,a i:ℕ):ℤ)-(∑ i,b i:ℕ)=∑ i,((a i:ℤ)-b i):=by
 simp only[Nat.cast_sum,Finset.sum_sub_distrib]
theorem native_debt_leZ50 {u₀ u₁:I→ K} {q:ℕ} (p:Plan) (f:Model u₀ u₁ q)
  (cap: ∀ i,f.k i≤3) (H:ℕ) (hT:H≤ q*p.seed) (Jroom:4≤ p.J+p.s)
  (roomA: ∀ i,q*(p.s+2*primary p f i)≤ q*p.seed+1)
  (roomB: ∀ i,q*(p.s-1+2*(primary p f i-f.k i))≤ q*p.seed-H+1):
  let T:=q*p.seed
  let R:= ↥(regularSites f)
  let E:= ↥(exceptionalSites f)
  ((∑ i,Fintype.card (Seeds (primary p f i) p.s q T):ℕ):ℤ)-
   (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H)):ℕ)+
   (∑ r:R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f r.val) p.s (missed p f r.val) p.J
    (T+p.s*H)):ℕ)+
   Fintype.card (ExceptionalRows49 E p.s (p.J+p.s) T H (fun e=> missed p f e.val))-
   Fintype.card (ExceptionalColumns49 E p.s (p.J+p.s) T H (fun e=> missed p f e.val) (fun e=> tailDegree f e.val)) ≤
   classDebtZ50 p q H (classCount f):=by
 classical
 let T:=q*p.seed
 let R₀:=regularSites f
 let E₀:=exceptionalSites f
 let R:= ↥R₀
 let E:= ↥E₀
 have pFee (i:I):
   (Fintype.card (Seeds (primary p f i) p.s q T):ℤ)-
    Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H))=primaryDebt p q H (pointClass f i):=by
  have A:=seeds_exact (primary p f i) p.s q T (roomA i)
  have B:=seeds_exact (primary p f i-f.k i) (p.s-1) q (T-H) (roomB i)
  obtain ⟨k,_,pri⟩:=classify_site p f i (cap i)
  unfold primaryDebt
  rw[k,pri]
  dsimp only[T] at A B ⊢
  zify [hT] at A B
  omega
 have rFee (i:I) (hi:i∈R₀):
   (Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T+p.s*H)):ℤ)=
    regularDebt p q H (pointClass f i):=by
  have selection:=(class_regular f i (cap i)).mp hi
  obtain ⟨o,m,pri⟩:=classify_site p f i (cap i)
  unfold regularDebt primaryTest
  rw[ite_eq_left selection,m,pri,←o]
  rcases selection with eq|eq<;>simp[eq,classOrder,T]
 have rZero (i:I) (hi:i∉R₀):regularDebt p q H (pointClass f i)=0:=by
  exact ite_eq_right (fun h=> hi ((class_regular f i (cap i)).mpr h))
 have eFee (i:I) (hi:i∈E₀):
   tailBillZ50 p.s (p.J+p.s) T H (missed p f i) (tailDegree f i)=tailDebtZ50 p q H (pointClass f i):=by
  obtain ⟨_,m,_⟩:=classify_site p f i (cap i)
  rcases class_tail_values f i (cap i) hi with ⟨a,b⟩|⟨a,b⟩ <;>
   rw[←m,a,b]<;>simp[tailDebtZ50,classMiss,T]
 have eZero (i:I) (hi:i∉E₀):tailDebtZ50 p q H (pointClass f i)=0:=by
  have off: ¬(pointClass f i=2∨pointClass f i=4):=
   fun h=> hi ((class_exceptional f i (cap i)).mpr h)
  simp[tailDebtZ50,(not_or.mp off).1,(not_or.mp off).2]
 have regEq:((∑ r:R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f r.val) p.s (missed p f r.val) p.J
    (T+p.s*H)):ℕ):ℤ)=∑ i,regularDebt p q H (pointClass f i):=by
  simp only[Nat.cast_sum]
  rw[Finset.sum_coe_sort R₀
   (fun r:I=> (Fintype.card (B6402RegularSystem.Tests (primaryTest p f r) p.s (missed p f r) p.J
    (T+p.s*H)):ℤ))]
  calc
   _=∑ i∈R₀,regularDebt p q H (pointClass f i):=Finset.sum_congr rfl rFee
   _=_:=Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=> rZero i hi)
 have exLe:(Fintype.card (ExceptionalRows49 E p.s (p.J+p.s) T H (fun e=> missed p f e.val)):ℤ)-
   Fintype.card (ExceptionalColumns49 E p.s (p.J+p.s) T H (fun e=> missed p f e.val) (fun e=> tailDegree f e.val)) ≤
    ∑ i,tailDebtZ50 p q H (pointClass f i):=by
  simp only[ExceptionalRows49,ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum,
   ←Finset.sum_sub_distrib]
  calc
   _≤∑ i:E,tailDebtZ50 p q H (pointClass f i.val):=by
    apply Finset.sum_le_sum
    intro i _
    apply (tail_bill_boundZ50 p.s (p.J+p.s) T H _ _ hT
     ((show tailDegree f i.val≤4 by unfold tailDegree;split_ifs<;>decide).trans Jroom)).trans
    rw[eFee i.val i.property]
   _ = ∑ i∈E₀,tailDebtZ50 p q H (pointClass f i):=
    Finset.sum_coe_sort E₀ (fun i:I=> tailDebtZ50 p q H (pointClass f i))
   _=_:=Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=> eZero i hi)
 have pEq:((∑ i,Fintype.card (Seeds (primary p f i) p.s q T):ℕ):ℤ)-
   (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H)):ℕ)=
   ∑ i,primaryDebt p q H (pointClass f i):=by
  rw[cast_sum_sub]
  exact Finset.sum_congr rfl (fun i _=> pFee i)
 dsimp only
 dsimp only[T] at pEq regEq exLe
 rw[pEq,regEq]
 unfold classDebtZ50
 rw[←sum_class f (fun c=> primaryDebt p q H c+regularDebt p q H c+tailDebtZ50 p q H c)]
 simp only[Finset.sum_add_distrib]
 linarith only[exLe]
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6419ExteriorBreaker
open Polynomial
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401Params
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open B6402LocatorDivision B6402LocatorOrder B6402FibreSlice B6402ExceptionalSystem
open B6402ExceptionalFibres B6402ExceptionalSupport B6402HardFactor
open B6407HomogeneousShear B6407GradedShear B6407MixedGradedShear B6407MixedRegular B6407ScaledShearPullback B6402QuotientSpace
open B6407NativeLabelAssembly B6407NativePlace B6407Table4Common B6407ZeroMiddle
open ReceiverExteriorJets6411 P64LineOrder P64Caps.Weighted BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
private theorem exterior_generic_power6419 {K₀:Type} [Field K₀] [CharP K₀ 2] (n:ℕ) (h:n≤5):
  Bounds ((X:Fibre K₀)^n) 0 5 0:=by
 have o:B6402LocalSupport.Series (locW:LocalPoly (Polynomial K₀)) 0 1 0:=
  B6402LocalSupport.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K₀))^n).coeff 0) _ _ _ at b
 rw[← map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem interpolate_cleared_exterior6419Z50 {K₀:Type} [Field K₀] [CharP K₀ 2]
  {I₀ R E:Type*} [Fintype I₀] [DecidableEq I₀] [Fintype R] [Fintype E]
  {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I₀ ↪ K₀) (y:I₀→K₀[X]) (reg:R→I₀) (ex:E→I₀)
  (regularSites:Finset I₀) (depth:ℕ)
  (k m b:I₀→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i∧br r=depth)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→K₀[X]) (F:ContactPoly (Polynomial K₀))
  (heq:F = ∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (hirrK:Irreducible (liftCRat F))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree≤ q)
  (d:K₀[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L₀:E→Fibre K₀) (db:E→ℕ)
  (hd: ∀ i,db i≤ JB) (hLne: ∀ i,L₀ i≠0)
  (er5: ∀ i,er i≤5) (hL: ∀ i,Bounds (L₀ i) 0 (db i) H)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=(X:Fibre K₀)^(er r)*L₀ r)
  (rho:K₀[X]) (pn:rho≠0) (away: ∀ i,rho.eval (x i)≠0) (depthE old:ℕ)
  (wide:W=old+2*depthE*rho.natDegree)
  (jetFactor: ∀ u:Global K₀ w W s q T,(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J →
   exteriorTests2 F rho depthE J (T+s*H) u=0 →
   spatialEmbed6411 (rho^(2*depthE))∣resultant F (source q T u) 1 s)
  (bad0: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ExceptionalRows49 E s JB T H be) +
    Fintype.card (ExteriorTests2 depthE J s (T+s*H) rho.natDegree) +
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns49 E s JB T H be db)):
  ∃ (Q':BiPoly (Polynomial K₀)) (excluded:Finset K₀),Q'≠0∧Q'.natDegree≤ J+4*s ∧
   excluded.card≤ Fintype.card R*H ∧
   (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q' w+2*depth*regularSites.card≤ old+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s ≤
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
   ∀ z ∉ excluded,∀ (P:K₀[X]) (fits:Finset I₀),P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) →
    IsCoprime rho (((evalZContact F z).coeff 1).eval P) →
    old<(∑ i,if i∈fits then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,paid,proper,capG,primary,rtests,etests⟩:=
  interpolate_with_exterior_rows6411Z50 hw hs hH hJB x y hy k m reg ex br (fun r=> m (reg r)) be
   fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i=> (X:Fibre K₀)^er i) L₀ db hd hLne
   (fun i=> exterior_generic_power6419 (er i) (er5 i)) hL bad0 (exteriorTests2 F rho depthE J (T+s*H)) surplus
 have gs:=(source_bounds ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree≤ J+4*s:=
  B6407GradedShear.native_resultant_cap (R:=K₀[X][X]) (F:=FractionRing K₀[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 exact cleared_from_exterior6411 hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v rho pn away (2*depthE) old wide
  (jetFactor u capG paid) proper bound primary rtests L₀ exForm etests
end ProximityPrize.SubmissionBinaryLower.B6419ExteriorBreaker
end
end UnitBlockZ50Capture
end Batch68BlockZ50Capture

section Batch68ZTilt64
set_option linter.all false

section UnitExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407GradedShear B6401ContactKerD B6402LocalMoments B6402ExceptionalSystem
open B6402HardFactor B6407NativeLabelAssembly B6407NativePlace
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 4500000
structure Profile where
 wf:ℤ
 tau:ℤ
 n0:ℤ
 n1:ℤ
 n3:ℤ
 e2:ℤ
 e1:ℤ
def Profile.counts (a:Profile):Fin 6→ℤ:=
 ![a.n0,a.n1-a.e1,a.e1,2097152-a.n0-a.n1-a.n3-a.e2,a.e2,a.n3]
noncomputable def nativeProfile {u₀ u₁:BinaryIRSProfile.Index→ BinaryIRSProfile.Field} {q:ℕ} {f:Model u₀ u₁ q}
  {z:BinaryIRSProfile.Field} {P:BinaryIRSProfile.Field[X]} {Az:Finset BinaryIRSProfile.Index}
  (d:NativeAt f z P Az) (tau:ℕ):Profile:=
 ⟨d.D.W_F,tau,d.D.n0,d.D.n1,d.D.n3,B6407H16Total.nativeExceptional d.D,(nativeFiniteOneSites d.D).card⟩
def momentFormula (M:Fin 8→ℕ) (W T q h tau a:ℤ):ℤ:=
 (W+a)*((T+1)*M 0-q*M 1-h*M 2)-(T+1)*M 3+q*M 4+h*M 5-
  tau*((T+1)*M 2-q*M 6-h*M 7)
def exteriorSlope6412 (M:Fin 8→ℕ) (T q h:ℤ):ℤ:=
 (T+1)*M 0-q*M 1-h*M 2
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
end UnitExteriorPlanDefs6412

section UnitZ45ExteriorCommon49
namespace ProximityPrize.SubmissionBinaryLower.B6445Fast49
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
theorem moments_line6430 (M:Fin 8→ℕ) (q H h W T tau a k:ℤ):
  37*q*momentFormula M W (T-k*H) q h tau a =
   (42*q-H)*momentFormula M W (T-k*(5*q)) q 0 tau a +
   (H-5*q-h)*momentFormula M W (T-k*(42*q)) q 0 tau a +
   h*momentFormula M W (T-k*(42*q)) q (37*q) tau a:=by
 unfold momentFormula
 ring
private theorem ext_tail_at6430 {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (mid:(f.F.coeff 1).coeff 2=0) (i:I) (hi:i∈exceptionalSites f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 (tailDegree f i) H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^(tailPower f i)*L:=by
 obtain ⟨ord,ex⟩:=(Finset.mem_filter.mp hi).2
 rcases ord with one | two
 ·obtain ⟨L,n,cap,eq⟩:=exceptional_fibre f height i ex
  have h1:5-(2*f.k i-1)=tailDegree f i:=by simp[tailDegree,one]
  have h2:2*f.k i-1=tailPower f i:=by simp[tailPower,one]
  rw[h1] at cap
  rw[h2] at eq
  exact ⟨L,n,cap,eq⟩
 ·obtain ⟨L,n,cap,eq⟩:=exceptional_two_of_zero_middle f height mid i two ex
  have h1:1=tailDegree f i:=by unfold tailDegree;rw[ite_eq_right (fun h=> by omega)]
  have h2:4=tailPower f i:=by unfold tailPower;rw[ite_eq_right (fun h=> by omega)]
  rw[h1] at cap
  rw[h2] at eq
  exact ⟨L,n,cap,eq⟩
private theorem ext_regular_sum_gen {u₀ u₁:I→K} {q:ℕ} (p:Plan) (hr:p.r=0)
  (f:Model u₀ u₁ q) (T H:ℕ):
  (∑ r: ↥(regular f),Fintype.card (B6402RegularSystem.Tests (primary p f r.val) p.s p.b p.J (T+p.s*H))) =
   (∑ i: ↥(regularSites f),Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) p.s (missed p f i.val) p.J (T+p.s*H))):=by
 classical
 rw[Finset.sum_coe_sort (regular f) (fun i:I=> Fintype.card (B6402RegularSystem.Tests (primary p f i) p.s p.b p.J (T+p.s*H)))]
 rw[Finset.sum_coe_sort (regularSites f) (fun i:I=> Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T+p.s*H)))]
 have sub:regular f ⊆ regularSites f:=fun i hi=> by
  obtain ⟨_,hk,hreg⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr hk,hreg⟩
 calc
  _ = ∑ i∈regular f,Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T+p.s*H)):=by
   apply Finset.sum_congr rfl
   intro i hi
   obtain ⟨_,hk,hreg⟩:=Finset.mem_filter.mp hi
   simp[primaryTest,missed,hk,hreg]
  _=_:=by
   apply Finset.sum_subset sub
   intro i hi hnot
   obtain ⟨_,h12,hreg⟩:=Finset.mem_filter.mp hi
   rcases h12 with h1 | h2
   ·have hm:missed p f i=0:=by simp[missed,h1,hreg,hr]
    rw[hm];simp[B6402RegularSystem.Tests,B6402RegularSystem.Slice]
   ·exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,hreg⟩)).elim
theorem model_exterior_capture_gen {u₀ u₁:I→K} {q:ℕ}
  (p:Plan) (hr:p.r=0) (hs:1≤ p.s) (room:4≤ p.J+p.s) (old depthE:ℕ)
  (f:Model u₀ u₁ q)
  (mid:(f.F.coeff 1).coeff 2=0) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (hH:mixed q f.F≤ q*p.seed) (wf:wY-1≤ f.WF)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (jetFactor: ∀ u:Global K wY (old+2*depthE*rho.natDegree) p.s q (q*p.seed),
   (changedOrdinate (shearRatio d) (source q (q*p.seed) u)).natDegree≤ p.J →
   exteriorTests2 f.F rho depthE p.J (q*p.seed+p.s*mixed q f.F) u=0 →
   spatialEmbed6411 (rho^(2*depthE))∣resultant f.F (source q (q*p.seed) u) 1 p.s)
  (test:
   (∑ i,Fintype.card (Seeds (primary p f i) p.s q (q*p.seed))) +
    (∑ i: ↥(regularSites f),Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) p.s (missed p f i.val) p.J (q*p.seed+p.s*mixed q f.F))) +
    Fintype.card (ExceptionalRows49 (↥(exceptionalSites f)) p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val)) +
    Fintype.card (ExteriorTests2 depthE p.J p.s (q*p.seed+p.s*mixed q f.F) rho.natDegree) +
    Fintype.card (GradedSlots wY (old+2*depthE*rho.natDegree-f.WF) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (old+2*depthE*rho.natDegree) p.s q (q*p.seed) p.J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F))) +
    Fintype.card (ExceptionalColumns49 (↥(exceptionalSites f)) p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val) (fun e=> tailDegree f e.val))):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤ p.J+4*p.s ∧
   E.card≤2097152*mixed q f.F ∧
   (∀ j a,((Q.coeff j).coeff a).natDegree≤ q*p.seed+p.s*mixed q f.F) ∧
   weightedSupportDegree Q wY+2*p.b*(regular f).card ≤
    old+p.s*(f.WF-(wY-1)) ∧
   (∀ i,resultantOrder (primary p f i) (f.k i) p.s ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*p.b else 0)) ∧
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ wY→evalContact (evalZContact f.F z) P=0 →
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
    IsCoprime rho (((evalZContact f.F z).coeff 1).eval P) →
    old<(∑ i,if i∈fits then 2*primary p f i else 2*missed p f i) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 classical
 let R:= ↥(regular f)
 let E:= ↥(exceptionalSites f)
 let reg:R→I:=Subtype.val
 let ex:E→I:=Subtype.val
 choose L Ln Lb Lf using fun e:E=> ext_tail_at6430 f le_rfl mid e.val e.property
 have cover (i:I) (hi:i∈regular f): ∃ r:R,reg r=i∧p.b=p.b:=⟨⟨i,hi⟩,rfl,rfl⟩
 have mark (i:I) (n:missed p f i≠0):
   (∃ r:R,reg r=i∧p.b=missed p f i) ∨
    (∃ e:E,ex e=i∧missed p f (ex e)=missed p f i):=by
  rcases missed_site p f i n with r | e
  ·obtain ⟨_,h12,hreg⟩:=Finset.mem_filter.mp r
   rcases h12 with h1 | h2
   ·exact (n (by simp[missed,h1,hreg,hr])).elim
   ·have hm:missed p f i=p.b:=by simp[missed,h2,hreg]
    exact Or.inl ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,hreg⟩⟩,rfl,hm.symm⟩
  ·exact Or.inr ⟨⟨i,e⟩,rfl,rfl⟩
 have budget:(∑ i,Fintype.card (Seeds (primary p f i) p.s q (q*p.seed))) +
   (∑ r:R,Fintype.card (B6402RegularSystem.Tests (primary p f r.val) p.s p.b p.J (q*p.seed+p.s*mixed q f.F))) +
   Fintype.card (ExceptionalRows49 E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val)) +
   Fintype.card (ExteriorTests2 depthE p.J p.s (q*p.seed+p.s*mixed q f.F) rho.natDegree) +
   Fintype.card (GradedSlots wY (old+2*depthE*rho.natDegree-wdeg wY f.F) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (old+2*depthE*rho.natDegree) p.s q (q*p.seed) p.J d.natDegree (seedDegree d)) +
   (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F))) +
   Fintype.card (ExceptionalColumns49 E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val) (fun e=> tailDegree f e.val)):=by
  rw[ext_regular_sum_gen p hr f (q*p.seed) (mixed q f.F),f.fw]
  exact test
 have cap:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,drop,qn,qd,loss,seed,wt,ord,capture⟩:=interpolate_cleared_exterior6419Z50
  (w:=wY) (W:=old+2*depthE*rho.natDegree) (WF:=f.WF) (s:=p.s) (T:=q*p.seed)
  (H:=mixed q f.F) (J:=p.J) (JB:=p.J+p.s) (by decide) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) reg ex
  (regular f) p.b f.k (primary p f) (missed p f) (fun _=> p.b) (fun e=> missed p f e.val)
  (fun e=> tailPower f e.val) cover mark f.fc f.F f.eq le_rfl f.irreducible
  f.slope f.invariant f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd
  (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) d red.1 red.2.1 cap
  (fun r=> (Finset.mem_filter.mp r.property).2.1) (fun r=> (Finset.mem_filter.mp r.property).2.2)
  L (fun e=> tailDegree f e.val)
  (fun e=> (show tailDegree f e.val≤4 by unfold tailDegree;split_ifs<;>decide).trans room)
  Ln (fun e=> by unfold tailPower;split_ifs<;>decide) Lb Lf rho pn away depthE old
  rfl jetFactor (fun e=> (Finset.mem_filter.mp e.property).2.2) budget
 have card:Fintype.card R≤2097152:=by
  rw[Fintype.card_coe]
  exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
 exact ⟨Q,drop,qn,qd,loss.trans (Nat.mul_le_mul_right _ card),seed,wt,ord,capture⟩
theorem load_gen49 {J:Type} [Fintype J] [DecidableEq J] (k m:J→ℕ) (Az:Finset J)
  (b extra A:ℕ) (hsub:(Finset.univ.filter fun i=> k i=3) ⊆ Az) (hbase:0<b*A) (agreement:A≤ Az.card):
  2*(b*A+(∑ i,m i)+extra*(Finset.univ.filter fun i=> k i=3).card)-1 <
  ∑ i,if i∈Az then 2*(b+m i+(if k i=3 then extra else 0)) else 2*m i:=by
 have hsplit (i:J):
   (if i∈Az then 2*(b+m i+(if k i=3 then extra else 0)) else 2*m i) =
   (if i∈Az then 2*b else 0)+2*m i +
    (if i∈(Finset.univ.filter fun i=> k i=3) then 2*extra else 0):=by
  by_cases hf:i∈Az
  ·have h3:(k i=3)↔i∈(Finset.univ.filter fun i=> k i=3):=by simp
   simp only[hf,ite_true,h3]
   split_ifs<;>ring
  ·have n3:i ∉ (Finset.univ.filter fun i=> k i=3):=fun h=> hf (hsub h)
   simp[hf,n3]
 simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
 have hmul:=Nat.mul_le_mul_left b agreement
 rw[← Finset.mul_sum,Nat.mul_left_comm Az.card 2 b,Nat.mul_comm Az.card b,
  Nat.mul_left_comm (Finset.univ.filter fun i=> k i=3).card 2 extra,
  Nat.mul_comm (Finset.univ.filter fun i=> k i=3).card extra]
 omega
theorem width_gen49 (p:Plan) (hb:1≤ p.base*A6430) {J:Type} [Fintype J] (m:J→ℕ) (point:J→Fin 6)
  (cnt:Fin 6→ℕ) (e:Finset J)
  (hclass: ∀ i,classMiss p (point i)=m i)
  (hsum:(∑ i,classMiss p (point i)) = ∑ c,(Nat.cast (cnt c):ℕ)*classMiss p c)
  (h3:e.card=cnt 5):
  ((2*(p.base*A6430+(∑ i,m i) +
   (p.b+p.boost)*e.card)-1:ℕ):ℤ)=2*((p.base:ℤ)*A6430 +
   (∑ c,(cnt c:ℤ)*classMiss p c)+((p.b:ℤ)+p.boost)*cnt 5)-1:=by
 simp only[Nat.cast_id] at hsum
 have hmiss:(∑ i,m i) = ∑ c,cnt c*classMiss p c:=
  (Finset.sum_congr rfl (fun i _=> (hclass i).symm)).trans hsum
 have hpos:1≤2*(p.base*A6430+(∑ i,m i) +
   (p.b+p.boost)*e.card):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left hb _) _))
 rw[Nat.cast_sub hpos,hmiss,h3]
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_sum,Nat.cast_ofNat,Nat.cast_one]
private theorem count_le49 {α:Type} [Fintype α] (k:α→ℕ) (p:α→Prop) [DecidablePred p]:
  (Finset.univ.filter (fun i=> k i=2∧¬ p i)).card≤(Finset.univ.filter fun i=> k i=2).card:=by
 exact Finset.card_le_card (fun i hi=> Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩)
private theorem counts_gen49 (cnt:Fin 6→ℕ) (n0 n1 n2 n3 e1 e2 reg:ℕ)
  (all:n0+n1+n2+n3=2097152) (fin:e1≤ n1) (regular:reg≤ n2)
  (ex:n2-reg=e2) (c0:cnt 0=n0) (c1:cnt 1=n1-e1)
  (c2:cnt 2=e1) (c3:cnt 3=reg) (c4:cnt 4=e2) (c5:cnt 5=n3):
  (fun c=> (cnt c:ℤ)) = ![(n0:ℤ),(n1:ℤ)-e1,(e1:ℤ),2097152-(n0:ℤ)-n1-n3-e2,(e2:ℤ),(n3:ℤ)]:=by
 funext c
 fin_cases c
 ·change (cnt 0:ℤ)=(n0:ℤ);omega
 ·change (cnt 1:ℤ)=(n1:ℤ)-e1;omega
 ·change (cnt 2:ℤ)=(e1:ℤ);omega
 ·change (cnt 3:ℤ)=2097152-(n0:ℤ)-n1-n3-e2;omega
 ·change (cnt 4:ℤ)=(e2:ℤ);omega
 ·change (cnt 5:ℤ)=(n3:ℤ);omega
theorem counts_native6430 {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (cap: ∀ i,f.k i≤3) (tau:ℕ):
  (fun c=> (classCount f c:ℤ))=(nativeProfile d tau).counts:=by
 obtain ⟨a₀,a₁,a₂,a₃⟩:=same_counts d cap
 obtain ⟨c₀,c₁,c₂,c₃,c₄,c₅⟩:=class_counts f cap
 have cOne:=c₁.trans (B6407LowTangent.regular_one_count f)
 have fin:(B6407BetaMarked.finiteOnes f).card=(nativeFiniteOneSites d.D).card:=by
  have b:B6407BetaMarked.finiteOnes f =
    (Finset.univ.filter fun i=> f.k i=1∧B6407LabelFibre.exceptional f i):=by
   simp only[B6407BetaMarked.finiteOnes,ite_true]
  exact congrArg Finset.card (b.trans (native_representative_marker_sites d).1.symm)
 have exc:=B6407H16Total.exceptional_eq_native d
 have regLe:(regular f).card≤ count f.k 2:=by
  exact count_le49 f.k (B6407LabelFibre.exceptional f)
 exact counts_gen49 (classCount f) d.D.n0 d.D.n1 d.D.n2 d.D.n3 (nativeFiniteOneSites d.D).card
  (B6407H16Total.nativeExceptional d.D) (regular f).card d.D.n_sum_eq_N (finiteOnes_le d.D)
  (regLe.trans (le_of_eq a₂.symm)) ((congrArg (fun n:ℕ=> n-(regular f).card) a₂).trans exc)
  (c₀.trans a₀.symm) (cOne.trans (congrArg₂ Nat.sub a₁.symm fin)) (c₂.trans fin) c₃
  (c₄.trans exc) (c₅.trans a₃.symm)
end ProximityPrize.SubmissionBinaryLower.B6445Fast49
end UnitZ45ExteriorCommon49

section UnitZTilt64
namespace ProximityPrize.SubmissionBinaryLower.B6445Fast49
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
/-- Increasing the primary requirement at the sites of orders zero and one
allows us to use the lower bound on the gap when checking the spatial load. -/
theorem load_tilt64 {u₀ u₁:I→K} {q:ℕ} (p:Plan) (boost:p.boost=0)
  {f:Model u₀ u₁ q} {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap:∀ i,f.k i≤3) (agreement:A6430≤Az.card) (g W:ℕ)
  (low:(p.tilt:ℤ)*g≤(p.tilt:ℤ)*G_val f.WF f.k Az)
  (width:(W:ℤ)=2*(((p.base:ℤ)+3*p.tilt)*A6430+(∑ i,(missed p f i:ℤ))+
    ((p.b:ℤ)+2*p.tilt)*(three f).card+(p.tilt:ℤ)*((g:ℤ)+1048574-f.WF))-1):
  W < ∑ i,if i∈Az then 2*primary p f i else 2*missed p f i:=by
 have charge:=B6407BetaMarked.charge_identity d cap
 rw[charge] at low
 let k:ℤ:=p.tilt
 let a:ℤ:=(p.base:ℤ)+3*k
 let b:ℤ:=(p.b:ℤ)+2*k
 have split (i:I):
    ((if i∈Az then 2*primary p f i else 2*missed p f i:ℕ):ℤ)=
    2*(missed p f i:ℤ)+(if i∈Az then 2*a-2*k*(2*(f.k i:ℤ)-1) else 0)+
    (if i∈three f then 2*b else 0):=by
  by_cases h:i∈Az
  · have ht:i∈three f↔f.k i=3:=by simp[three]
    have hi:=cap i
    simp only [ht]
    unfold B6407ZeroMiddleHybrid.primary a b k
    interval_cases v:f.k i<;>norm_num[h,boost]<;>ring
  have neg:i∉three f:=fun e=>h (B6407BetaMarked.all_three_fits d e)
  simp[h,neg]
 have eq:((∑ i,if i∈Az then 2*primary p f i else 2*missed p f i:ℕ):ℤ)=
    2*(∑ i,(missed p f i:ℤ))+
     ((Az.card:ℤ)*(2*a)-2*k*(∑ i∈Az,(2*(f.k i:ℤ)-1)))+ (three f).card*(2*b):=by
  rw[Nat.cast_sum]
  simp only [split,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
 have agree:((A6430:ℤ)*a)≤(Az.card:ℤ)*a:=
  mul_le_mul_of_nonneg_right (by exact_mod_cast agreement) (by unfold a k;positivity)
 suffices h:(W:ℤ)<((∑ i,if i∈Az then 2*primary p f i else 2*missed p f i:ℕ):ℤ) by exact_mod_cast h
 rw[eq,width]
 dsimp only [a,b,k] at agree ⊢
 linarith only [low,agree]
end ProximityPrize.SubmissionBinaryLower.B6445Fast49
end UnitZTilt64
end Batch68ZTilt64

section Batch68GateShort41
set_option linter.all false

section UnitGroupOfZ45BigExteriorMoments6430
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6445Interior65
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
/-! ### Interior moment bounds, `64.65` P64 Allowance Receipt, and Moment Receipts -/
def sourceMoments6430R53:Fin 8→ℕ:= ![15908083,72393710145,2186535279,75910215863639106,416421889731369596310,18165998795427905703,17324466692457,2578472770881]
private theorem srcPrefix1759:
  affineMoments 1048575 2358 6744 2359 = ![2783620,4375850640,0,4588405396912680,8115742045789302750,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem srcPrefix6445:
  affineMoments 1048575 2358 6744 6745 = ![13128001,51458301858,0,53957874489387378,250209300707988036975,0,0,0]:=by
 apply extendPairReceipt 1048575 2358 6744 2359 2193 0 2358 0 2359 0 0 (by decide) _ _ srcPrefix1759
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source6430_receiptR53:
  affineMoments 1048575 2358 6744 9103=sourceMoments6430R53:=by
 apply extendPairReceipt 1048575 2358 6744 6745 1179 1 2357 2 2357 2 (-2) (by decide) _ _ srcPrefix6445
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
def cofactorMoments6430R53:Fin 8→ℕ:= ![15891908,72280371993,2183755197,75791372337917942,415537961323635517230,18132597300708937797,17292612508185,2574102480405]
private theorem cofPrefix1758:
  affineMoments 1048575 2357 6740 2358 = ![2781261,4370288118,0,4582572678187791,8101988495036014488,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofPrefix6440:
  affineMoments 1048575 2357 6740 6740 = ![13111826,51358864116,0,53853606583301882,249544822836814335033,0,0,0]:=by
 apply extendPairReceipt 1048575 2357 6740 2358 2191 0 2357 0 2358 0 0 (by decide) _ _ cofPrefix1758
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofPrefix6441:
  affineMoments 1048575 2357 6740 6741 = ![13114183,51374750296,0,53870264431718836,249657096735144604993,0,0,0]:=by
 rw[show (6741:ℕ)=6740+1 by decide,momentsNext,cofPrefix6440]
 decide +kernel
private theorem cofPrefix8197:
  affineMoments 1048575 2357 6740 9097 = ![15891907,72280362896,2183752840,75791362799033524,415537874548403966684,18132574817558364571,17292591066556,2574096924956]:=by
 apply extendPairReceipt 1048575 2357 6740 6741 1178 1 2357 2 2355 2 (-2) (by decide) _ _ cofPrefix6441
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor6430_receiptR53:
  affineMoments 1048575 2357 6740 9098=cofactorMoments6430R53:=by
 rw[show (9098:ℕ)=9097+1 by decide,momentsNext,cofPrefix8197]
 decide +kernel
theorem exterior_corners6430R53 (t n₀ n₁ v E z r B:ℤ)
  (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
  (upper:t≤408626) (hzt:z≤t) (supply:z≤r+n₀+v+E+n₁+B)
  (band:103*n₀+190*n₁+103*(8*t+12*n₀+7*n₁-2097176)≤20971520+780*v ∧ 12*t+20*n₀+21*(n₁+(8*t+12*n₀+7*n₁-2097176))≤8388608+160*v ∧ 3*t≤3*n₀+4*(n₁+(8*t+12*n₀+7*n₁-2097176))+4 ∧ 70*n₁+32*(2*E+16*v+2*B)≤35*((8*t+12*n₀+7*n₁-2097176)+1024))
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -2974716104195042849755+11087076858800511*t+21164331926772272*n₀+10569946561694966*n₁-11652263761600326*v+506661053825350*E-1939531192255239*z+1937410230617496*r ∧
  0 < -2975241711548534132605+11087076270799915*t+21164512019350606*n₀+10570127216142868*n₁-11651675093610018*v+506616553606188*E-1939611991197528*z+1935711462181068*r ∧
  0 < -2975476923635681946220+11086995471857626*t+21164693058290446*n₀+10570308255082708*n₁-11651675093610018*v+506759944675584*E-1939450290449916*z+1935468911146896*r ∧
  0 < -5949432204126603987142+22174153701709114*t+42328663823208406*n₀+21139893108239458*n₁-23304527506498488*v+1013322106924556*E-3879062381730396*z+3874820458457268*r ∧
  0 < -5950483418833586552842+22174152525707922*t+42329024008365074*n₀+21140254417135262*n₁-23303350170517872*v+1013233106486232*E-3879223979614974*z+3871422921584412*r ∧
  0 < -5950953843007882180072+22173990927823344*t+42329386086244754*n₀+21140616495014942*n₁-23303350170517872*v+1013519888625024*E-3878900578119750*z+3870937819516068*r :=by
 rcases band with ⟨room,space,location,hits⟩<;>refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
abbrev plan6430:Plan:=⟨3077,2358,880,6744,0,697660042,0,0,183,0⟩
def jetcap1Witness (q:ℕ):CapWitness:=
 ⟨true,826,12227980675,90,144,428741,8492143809,(if q=1 then 20718027332 else 37191064133),0,0⟩
def cornerH6430 (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def cornerS6430 (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem loc_2196_2357:
  rankKerD 2196 2357=7453221438∧localMoment 2196 2357=17933401630443:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2197_2357:
  rankKerD 2197 2357=7460814270∧localMoment 2197 2357=17956180739406:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2197_2358:
  rankKerD 2197 2358=7463228773∧localMoment 2197 2358=17965408969872:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2378_2357:
  rankKerD 2378 2357=8911128987∧localMoment 2378 2357=22426167388399:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2380_2358:
  rankKerD 2380 2358=8930843509∧localMoment 2380 2358=22490718851111:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3074_2357:
  rankKerD 3074 2357=15924403959∧localMoment 3074 2357=46946689899167:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3075_2357:
  rankKerD 3075 2357=15936123681∧localMoment 3075 2357=46991261451320:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3077_2358:
  rankKerD 3077 2358=15964571613∧localMoment 3077 2358=47102103053832:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
def primaryCoeff6430 (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(2414503,7460814270,-9228230466),
  (10007335,7453221438,-32007339429),
  (10007335,7453221438,-32007339429),
  (28447932,15936123681,-110841602512),
  (19714522,8911128987,-64551462712),
  (40167654,15924403959,-155413154665)] c
def regularUnits6430:Fin 6→ℤ:= ![0,0,0,3368640,0,0]
def tailColumns6430:Fin 6→ℤ:= ![0,0,0,0,465003,0]
def tailSpectral6430:Fin 6→ℤ:= ![0,0,0,0,4492942251,0]
def exteriorUnits6430:ℕ:=17681463
theorem exteriorUnits_eq6430:
  (∑ i:Fin 1179,(plan6430.J+3*plan6430.s+2*i.val+1))=exteriorUnits6430:=by
 have total (a:ℕ):(∑ i:Fin 1179,(a+2*i.val+1))=1179*(a+1)+2*(1179*1178/2):=by
  have eq (i:Fin 1179):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 1179,if h:i<1179 then (⟨i,h⟩:Fin 1179).val else 0) =
    ∑ i∈Finset.range 1179,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem sum_range_quad6430 (n:ℕ) (a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem tailBill_linear6430 (s J T H depth d:ℕ):
  tailBillZ50 s J T H depth d =
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold tailBillZ50
 rw[Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem tail_col_395:
  (∑ i∈Finset.range 183,(((((2358:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=465003:=by
 have h:=sum_range_quad6430 183 2359 2 0
 have eq:(∑ i∈Finset.range 183,(((((2358:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 183,((2359:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 183,((2359:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_395:
  (∑ i∈Finset.range 183,
   (((((2358:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6744+2358:ℕ):ℤ)+5*i+1)))) =
   4492942251:=by
 have h:=sum_range_quad6430 183 21473977 32360 12
 have eq:(∑ i∈Finset.range 183,
   (((((2358:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6744+2358:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 183,((21473977:ℤ)+(32360:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 183,((21473977:ℤ)+(32360:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def debtFormula6430 (q H:ℕ) (n:Fin 6→ℤ):ℤ:=
 let T:ℤ:=q*plan6430.seed
 ∑ c,n c*((primaryCoeff6430 c).1*(T+1)+(primaryCoeff6430 c).2.1*H+(primaryCoeff6430 c).2.2*q +
  regularUnits6430 c*(T+(plan6430.s:ℤ)*H+1) +
  tailColumns6430 c*(T+1)+tailSpectral6430 c*H)
theorem debt_formula_eq6430 (q H:ℕ) (n:Fin 6→ℕ):
  classDebtZ50 plan6430 q H n=debtFormula6430 q H (fun c=> n c):=by
 unfold classDebtZ50 debtFormula6430
 apply Finset.sum_congr rfl
 intro c _
 have hp:primaryDebt plan6430 q H c =
   (primaryCoeff6430 c).1*(q*plan6430.seed+1) +
   (primaryCoeff6430 c).2.1*H+(primaryCoeff6430 c).2.2*q:=by
  fin_cases c <;>
   norm_num[primaryDebt,primaryCoeff6430,plan6430,Plan.base,classOrder,classPrimary,classMiss,
    loc_2196_2357.1,loc_2196_2357.2,
    loc_2197_2357.1,loc_2197_2357.2,
    loc_2197_2358.1,loc_2197_2358.2,
    loc_2378_2357.1,loc_2378_2357.2,
    loc_2380_2358.1,loc_2380_2358.2,
    loc_3074_2357.1,loc_3074_2357.2,
    loc_3075_2357.1,loc_3075_2357.2,
    loc_3077_2358.1,loc_3077_2358.2] <;>
   ring
 have hr:regularDebt plan6430 q H c =
   regularUnits6430 c*(q*plan6430.seed+(plan6430.s:ℤ)*H+1):=by
  fin_cases c
  ·simp[regularDebt,regularUnits6430]
  ·simp[regularDebt,regularUnits6430,Plan.base,classPrimary,classMiss]
  ·simp[regularDebt,regularUnits6430]
  ·change (Fintype.card (B6402RegularSystem.Tests 3077 2358 880 6744
    (q*697660042+2358*H)):ℤ)=3368640*((q:ℤ)*697660042+2358*H+1)
   rw[B6402RegularSystem.card_tests 3077 2358 880 6744 _ (by decide) (by decide)]
   push_cast;ring
  ·simp[regularDebt,regularUnits6430]
  ·simp[regularDebt,regularUnits6430]
 have ht:tailDebtZ50 plan6430 q H c =
   tailColumns6430 c*(q*plan6430.seed+1)+tailSpectral6430 c*H:=by
  fin_cases c
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430,tailBillZ50]
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·change tailBillZ50 2358 (6744+2358) (q*697660042) H 183 1 =
    465003*((q:ℤ)*697660042+1)+4492942251*H
   rw[tailBill_linear6430,tail_col_395,tail_spec_395]
   push_cast;ring
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
 rw[hp,hr,ht]
 ring
def planWidth6430 (wf:ℤ) (n:Fin 6→ℤ):ℤ:=
 2*(2197*(A6430:ℤ)+(∑ c,n c*classMiss plan6430 c)+880*n 5+
  0*(0+1048574-wf))-1
def rawMargin6430 (q H h:ℕ) (a:Profile):ℤ:=
 let W:=planWidth6430 a.wf a.counts
 let T:ℤ:=q*plan6430.seed
 momentFormula sourceMoments6430R53 W T q h a.tau 1 -
  momentFormula cofactorMoments6430R53 (W-a.wf) (T-H) q h a.tau 2 -
  2*debtFormula6430 q H a.counts
def exteriorDelta6430 (q H h:ℕ):ℤ:=
 let T:ℤ:=q*plan6430.seed
 2358*(exteriorSlope6412 sourceMoments6430R53 T q h -
     exteriorSlope6412 cofactorMoments6430R53 (T-H) q h) -
 2*(exteriorUnits6430:ℤ)*(T+(plan6430.s:ℤ)*H+1)
def exteriorRaw6430 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 rawMargin6430 q H h a+exteriorDelta6430 q H h*r
def ExteriorLowerPass6430 (a:Profile) (r:ℤ):Prop:=
 let W:=planWidth6430 a.wf a.counts+2358*r
 1048575*((plan6430.J:ℤ)+plan6430.s)+a.tau*plan6430.s≤ W ∧
 1048575*((plan6430.J:ℤ)+plan6430.s-5)+a.tau*(plan6430.s-1)≤ W-a.wf ∧
 ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
  0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r
theorem exterior_pass_of_direct_row (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5651500)
  (ht:0≤ a.wf-5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
  (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau≤ a.wf-5242874)
  (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf-5242874)+2*(a.n0+a.n1)≤510260)
  (hderiv:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<325960001+1053*a.n3)
  (band:103*a.n0+190*a.n1+103*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)≤20971520+780*a.n3 ∧ 12*(a.wf-5242874)+20*a.n0+21*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))≤8388608+160*a.n3 ∧ 3*(a.wf-5242874)≤3*a.n0+4*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))+4 ∧ 70*a.n1+32*(2*a.e2+16*a.n3+2*B)≤35*((8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)+1024))
  (hEv:a.e2+3*a.n3≤255600):
  ExteriorLowerPass6430 a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];ring
 have hWexp:planWidth6430 a.wf a.counts =
   10182946759-1760*(a.n0+a.n1)-1394*a.e2+0*(5481914-a.wf+2*a.n3):=by
  unfold planWidth6430 Profile.counts classMiss plan6430 A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_, ?_, ?_⟩
 ·
  dsimp only
  rw[hWexp]
  change 1048575*((6744:ℤ)+2358)+a.tau*2358≤_
  rcases band with ⟨room,space,location,hits⟩<;>linarith
 ·
  dsimp only
  rw[hWexp,hwf]
  change 1048575*((6744:ℤ)+2358-5)+a.tau*(2358-1)≤_
  rcases band with ⟨room,space,location,hits⟩<;>linarith
 ·have all:=exterior_corners6430R53 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
   (by linarith only[hwf,upper]) hzt (by linarith only[hzsup,hfle]) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
     -2974716104195042849755+11087076858800511*t+21164331926772272*a.n0+10569946561694966*a.n1-11652263761600326*a.n3+506661053825350*a.e2-1939531192255239*a.tau+1937410230617496*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r
   rw[hval];exact c0
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r =
     -2975241711548534132605+11087076270799915*t+21164512019350606*a.n0+10570127216142868*a.n1-11651675093610018*a.n3+506616553606188*a.e2-1939611991197528*a.tau+1935711462181068*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r
   rw[hval];exact c1
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r =
     -2975476923635681946220+11086995471857626*t+21164693058290446*a.n0+10570308255082708*a.n1-11651675093610018*a.n3+506759944675584*a.e2-1939450290449916*a.tau+1935468911146896*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r
   rw[hval];exact c2
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r =
     -5949432204126603987142+22174153701709114*t+42328663823208406*a.n0+21139893108239458*a.n1-23304527506498488*a.n3+1013322106924556*a.e2-3879062381730396*a.tau+3874820458457268*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r
   rw[hval];exact c3
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r =
     -5950483418833586552842+22174152525707922*t+42329024008365074*a.n0+21140254417135262*a.n1-23303350170517872*a.n3+1013233106486232*a.e2-3879223979614974*a.tau+3871422921584412*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r
   rw[hval];exact c4
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r =
     -5950953843007882180072+22173990927823344*t+42329386086244754*a.n0+21140616495014942*a.n1-23303350170517872*a.n3+1013519888625024*a.e2-3878900578119750*a.tau+3870937819516068*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r
   rw[hval];exact c5
end ProximityPrize.SubmissionBinaryLower.B6445Interior65
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6445Interior65
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open B6445Fast49
open scoped Classical BigOperators
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def spatialCap6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 (2*(2197*(A6430:ℤ)+(∑ i,(missed plan6430 f i:ℤ))+
  880*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1).toNat

private theorem spatial_formula64 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (hw:f.WF≤5651500):
 (spatialCap6430 f:ℤ)=
  2*(2197*(A6430:ℤ)+(∑ i,(missed plan6430 f i:ℤ))+
  880*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1:=by
 unfold spatialCap6430
 apply Int.toNat_of_nonneg
 have h:0≤∑ i,(missed plan6430 f i:ℤ):=Finset.sum_nonneg (fun i _=> Int.natCast_nonneg _)
 unfold A6430
 omega
def NativeExteriorSurplus6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=plan6430.s
 let J:=plan6430.J
 let T:=q*plan6430.seed
 let H:=mixed q f.F
 let W:=spatialCap6430 f+2358*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary plan6430 f i) S q T)) +
  (∑ i:R,Fintype.card (B6402RegularSystem.Tests (primaryTest plan6430 f i.val) S (missed plan6430 f i.val) J (T+S*H))) +
  Fintype.card (ExceptionalRows49 E S (J+S) T H (fun e=> missed plan6430 f e.val)) +
  Fintype.card (ExteriorTests2 1179 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary plan6430 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 E S (J+S) T H (fun e=> missed plan6430 f e.val) (fun e=> tailDegree f e.val))
def NativeExteriorFactor6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (spatialCap6430 f+2*1179*rho.natDegree) plan6430.s q (q*plan6430.seed),
  (changedOrdinate (shearRatio d) (source q (q*plan6430.seed) u)).natDegree≤ plan6430.J →
  exteriorTests2 f.F rho 1179 plan6430.J (q*plan6430.seed+plan6430.s*mixed q f.F) u=0 →
  spatialEmbed6411 (rho^(2*1179))∣resultant f.F (source q (q*plan6430.seed) u) 1 plan6430.s
private theorem exterior_positive6430 (q H h:ℕ) (hq:q=1∨q=2) (hi:H≤42*q)
  (room:h+5*q≤ H) (a:Profile) (r:ℤ)
  (positive: ∀ c:Fin 3,0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r):
  0<exteriorRaw6430 q H h a r:=by
 have p₀:0<exteriorRaw6430 q (5*q) 0 a r:=positive 0
 have p₁:0<exteriorRaw6430 q (42*q) 0 a r:=positive 1
 have p₂:0<exteriorRaw6430 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*debtFormula6430 q H a.counts =
   (42*(q:ℤ)-H)*debtFormula6430 q (5*q) a.counts +
   ((H:ℤ)-5*q-h)*debtFormula6430 q (42*q) a.counts +
   h*debtFormula6430 q (42*q) a.counts:=by
  unfold debtFormula6430
  push_cast
  simp only[Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*rawMargin6430 q H h a =
   (42*(q:ℤ)-H)*rawMargin6430 q (5*q) 0 a +
   ((H:ℤ)-5*q-h)*rawMargin6430 q (42*q) 0 a +
   h*rawMargin6430 q (42*q) (37*q) a:=by
  unfold rawMargin6430
  push_cast
  have lhs:=moments_line6430 sourceMoments6430R53 q H h (planWidth6430 a.wf a.counts)
   (q*plan6430.seed) a.tau 1 0
  have rhs:=moments_line6430 cofactorMoments6430R53 q H h (planWidth6430 a.wf a.counts-a.wf)
   (q*plan6430.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*debtLine
 have delta:37*(q:ℤ)*exteriorDelta6430 q H h =
   (42*(q:ℤ)-H)*exteriorDelta6430 q (5*q) 0 +
   ((H:ℤ)-5*q-h)*exteriorDelta6430 q (42*q) 0 +
   h*exteriorDelta6430 q (42*q) (37*q):=by
  unfold exteriorDelta6430 exteriorSlope6412
  push_cast;ring
 have eq':37*(q:ℤ)*exteriorRaw6430 q H h a r =
   (42*(q:ℤ)-H)*exteriorRaw6430 q (5*q) 0 a r +
   ((H:ℤ)-5*q-h)*exteriorRaw6430 q (42*q) 0 a r +
   h*exteriorRaw6430 q (42*q) (37*q) a r:=by
  unfold exteriorRaw6430
  linear_combination eq+r*delta
 have qp:0<q:=by omega
 have z₀:0≤42*(q:ℤ)-H:=by omega
 have z₁:0≤(H:ℤ)-5*q-h:=by omega
 have z₂:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem width_native6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (cap: ∀ i,f.k i≤3) (hi:f.WF≤5651500):
  (spatialCap6430 f:ℤ)=planWidth6430 (f.WF:ℤ) (fun c=> classCount f c):=by
 have hm:(∑ i,(missed plan6430 f i:ℤ))=∑ c,(classCount f c:ℤ)*classMiss plan6430 c:=by
  rw[←sum_class f (fun c=>(classMiss plan6430 c:ℤ))]
  exact Finset.sum_congr rfl fun i _=>congrArg (fun x:ℕ=>(x:ℤ)) (classify_site plan6430 f i (cap i)).2.1.symm
 rw[spatial_formula64 f hi,hm,planWidth6430,(class_counts f cap).2.2.2.2.2]
 rfl
theorem surplus_of_exterior_pass6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F≤42*q)
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (cap: ∀ i,f.k i≤3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (rho:K[X]) (hi:f.WF≤5651500) (pass:ExteriorLowerPass6430 (nativeProfile native d.natDegree) rho.natDegree):
  NativeExteriorSurplus6430 f d rho:=by
 let p:=plan6430
 let H:=mixed q f.F
 let h:=seedDegree d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=spatialCap6430 f+2358*r
 let T:=q*p.seed
 let a:=nativeProfile native tau
 have wEq:(W:ℤ)=planWidth6430 a.wf a.counts+2358*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[← counts_native6430 native cap tau,width_native6430 f cap hi]
  simp only[a,nativeProfile,native.weight]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,nativeProfile,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF≤ W∧1048575*(p.J+p.s)+tau*p.s≤ W ∧
   1048575*(p.J-4+(p.s-1))+tau*(p.s-1)≤ W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[← wEq,aT] at sr
  rw[← wEq,aW,aT] at cr
  dsimp only[p,plan6430] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=hrooms
 have hshape:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H≤ T∧q*(p.J+p.s)+h*p.s≤ T+1 ∧
   q*(p.J-4+(p.s-1))+h*(p.s-1)≤ T-H+1:=by
  dsimp only[T,p,plan6430,H,h] at *
  rcases hq with rfl | rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=hseedRooms
 have pos:=exterior_positive6430 q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(rectangle_bounds 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(rectangle_bounds 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1 =
   momentFormula sourceMoments6430R53 W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 2358 q (q*697660042) 6744 tau h 1 =
   momentFormula sourceMoments6430R53 W ((q:ℤ)*697660042) q h tau 1
  have ht:((q*697660042:ℕ):ℤ)=(q:ℤ)*697660042:=by push_cast;rfl
  rw[← ht]
  exact (rectangle_moment_formula 1048575 W 2358 q (q*697660042) 6744 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m W (q*697660042:ℕ) q h tau 1) source6430_receiptR53)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   momentFormula cofactorMoments6430R53 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 2357 q (q*697660042-H) 6740 tau h 2 =
   momentFormula cofactorMoments6430R53 ((W:ℤ)-f.WF) ((q:ℤ)*697660042-H) q h tau 2
  have ht:((q*697660042-H:ℕ):ℤ)=(q:ℤ)*697660042-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[← Nat.cast_sub wle,← ht]
  exact (rectangle_moment_formula 1048575 (W-f.WF) 2357 q (q*697660042-H) 6740 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m (W-f.WF:ℕ) (q*697660042-H:ℕ) q h tau 2) cofactor6430_receiptR53)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i≤11000:=by
  intro i;have hi0:=cap i;unfold B6407ZeroMiddleHybrid.primary missed;dsimp only[p,plan6430,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=native_debt_leZ50 p f cap H hT (by decide)
  (fun i=> by have:=hprim i;dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=> by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
 have de:classDebtZ50 p q H (classCount f)≤ debtFormula6430 q H a.counts:=
  le_of_eq ((debt_formula_eq6430 q H (classCount f)).trans
   (congrArg (debtFormula6430 q H) (counts_native6430 native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (ExteriorTests2 1179 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(exteriorUnits6430:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[exteriorTests2_card,exteriorUnits_eq6430]
  push_cast;rfl
 have hwfEq:momentFormula sourceMoments6430R53 W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula cofactorMoments6430R53 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*debtFormula6430 q H a.counts-2*(extRows:ℤ)=exteriorRaw6430 q H h a r:=by
  unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412 momentFormula
  rw[wEq,← aW,← aT,eRows]
  ring
 have hpos':0 < momentFormula sourceMoments6430R53 W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula cofactorMoments6430R53 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*debtFormula6430 q H a.counts-2*(extRows:ℤ):=hwfEq.symm ▸ pos
 dsimp only[NativeExteriorSurplus6430]
 rw[gradedCount_card wY (spatialCap6430 f+2358*rho.natDegree-f.WF) (plan6430.s-1) q
   (q*plan6430.seed-mixed q f.F) (plan6430.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  gradedCount_card wY (spatialCap6430 f+2358*rho.natDegree) plan6430.s q
   (q*plan6430.seed) plan6430.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,plan6430] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def JetCap1Certificate6430 (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤16176 ∧
  E.card≤2097152*(42*q)+1000000000*q ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤697759078*q) ∧
  weightedSupportDegree Q wY≤17195669947 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2197:ℤ)*((Az z).card-(A6430:ℤ))≤216532199)
private theorem band_tight_bounds (wf n0 n1 v E B:ℤ) (hn0:0≤n0) (hn1:0≤n1) (hv:0≤v) (hE:0≤E) (hB:0≤B)
  (hZ:2097176+16*v+E+4*B≤8*(wf-5242874)+12*n0+7*n1)
  (hband:103*n0+190*n1+103*(8*(wf-5242874)+12*n0+7*n1-2097176)≤20971520+780*v ∧ 12*(wf-5242874)+20*n0+21*(n1+(8*(wf-5242874)+12*n0+7*n1-2097176))≤8388608+160*v ∧ 3*(wf-5242874)≤3*n0+4*(n1+(8*(wf-5242874)+12*n0+7*n1-2097176))+4 ∧ 70*n1+32*(2*E+16*v+2*B)≤35*((8*(wf-5242874)+12*n0+7*n1-2097176)+1024)):
  wf≤5553500∧v≤24200∧E≤105200:=by
 rcases hband with ⟨room,space,location,hits⟩<;>refine ⟨?_,?_,?_⟩<;>linarith
private theorem final_price64 (w reg ex3 ex2 wf c lineSum ordSum gap:ℤ)
  (hwt:w+1760*reg ≤
    2*(2197*(A6430:ℤ)+880*reg+183*ex2+880*ex3)-1+2358*(wf-1048574)+0)
  (hord:(2*2197)*c+2*880*ex3+2358*ordSum≤ lineSum)
  (charge:gap=wf-1048574-ordSum)
  (hg:gap≤75500) (he:ex2≤105200):
  w-lineSum+2*2197*(c-(A6430:ℤ))≤216532199:=by
 linarith only[hwt,hord,charge,hg,he]
private theorem missed_trim49 (a r u e:ℕ)
  (z:a=plan6430.b*r+plan6430.u*u+plan6430.v*e):a=880*r+183*e:=by
 dsimp only[plan6430] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
theorem exterior_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5651500)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤510260)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤255600)
  (vCap:(three f).card≤85200)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (floor:∀ t∈S,(0:ℤ)*0≤(0:ℤ)*G_val f.WF f.k (Az t))
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<75501)
  {z:K} (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0∧((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
   103*(d.D.n0:ℤ)+190*(d.D.n1:ℤ)+103*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)≤20971520+780*(d.D.n3:ℤ) ∧ 12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))≤8388608+160*(d.D.n3:ℤ) ∧ 3*((d.D.W_F:ℤ)-5242874)≤3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4 ∧ 70*(d.D.n1:ℤ)+32*(2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ))≤35*((8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+1024))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (supply:ExteriorLoss6430 d.D rho.natDegree)
  (bad:Finset K) (badCard:bad.card≤1000000000*q)
  (units: ∀ t∈S,t ∉ bad→IsCoprime rho (((evalZContact f.F t).coeff 1).eval (P t)))
  (jetFactor:NativeExteriorFactor6430 f den rho):
  JetCap1Certificate6430 u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i≤3:=fun i=> d.orders.symm ▸ kcap i
 obtain ⟨c0,c1,_,c3⟩:=same_counts d kcap
 have hExEq:B6407H16Total.exceptionalCount f=exceptional d.D:=B6407H16Total.exceptional_eq_native d
 have h3eq:(three f).card=count f.k 3:=rfl
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)≤510260:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3≤255600:=by
  rw[← hExEq,c3,← h3eq];exact evCap
 obtain ⟨B,_,countB,common⟩:=supply
 have hZ:=B6430ZeroMiddleDirect.zero_middle_exterior_row s mid dcap R T normal B common
 have hwD:5242874≤ d.D.W_F:=by rw[d.weight];exact wfLo
 have taxB:tax d.D≤ rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have hDegG2:(d.D.gj 2).natDegree≤ d.D.W_F-5242874:=by
  have h:=d.D.natDegree_gj_le 2
  have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[hw5] at h
  have hsub:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact hsub ▸ h
 have hzt:tax d.D≤ d.D.W_F-5242874:=by
  have hden:(denominator (d.D.gj 2)).natDegree≤(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=B6407ExteriorHasse.denominator_factor (d.D.gj 2) d.D.g2_ne_zero
   have hdn:denominator (d.D.gj 2)≠0:=fun h=> d.D.g2_ne_zero (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:ExteriorLowerPass6430 (nativeProfile d den.natDegree) rho.natDegree:=by
  apply exterior_pass_of_direct_row (nativeProfile d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile,d.weight];omega
  ·simp only[nativeProfile];rw[d.weight];omega
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact_mod_cast finiteOnes_le d.D
  ·simp only[nativeProfile];omega
  ·simp only[nativeProfile,← stable];rw[d.weight] at hzt ⊢;omega
  ·simp only[nativeProfile,← stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[nativeProfile]
   have hw:5242874≤ d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)≤510260:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold B6407SmallGateOrdinary.DerivativeGate at deriv
   simp only[nativeProfile,d.weight,c0,c1]
   omega
  ·exact band B common
  ·simp only[nativeProfile];unfold exceptional at hEvD;exact_mod_cast hEvD
 have hsurp:=surplus_of_exterior_pass6430 hq f height d kcap den red rho wfHi hpass
 have hH:mixed q f.F≤ q*plan6430.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42≤ plan6430.seed))
 have hwf:wY-1≤ f.WF:=(by decide:wY-1≤5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  model_exterior_capture_gen plan6430 rfl (by decide) (by decide) (spatialCap6430 f) 1179
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*1179=2358 by decide];exact hsurp)
 have qd':Q.natDegree≤16176:=qd.trans (by decide:plan6430.J+4*plan6430.s≤16176)
 let E:=Eold ∪ bad
 have hLoss:E.card≤2097152*(42*q)+1000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤697759078*q:=by
  intro j a
  have h2:q*plan6430.seed+plan6430.s*mixed q f.F≤697759078*q:=by
   change q*697660042+2358*mixed q f.F≤697759078*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=B6407H16Total.exceptionalCount f:=by
  have same:nativeExceptionalTwoSites d.D=ex2 f:=(native_representative_marker_sites d).2
  rw[← same,nativeExceptionalTwoSites_fibre]
  exact (B6407H16Total.exceptional_eq_native d).symm
 have hms:(∑ i,missed plan6430 f i)=880*(regular f).card+183*(ex2 f).card:=by
  exact missed_trim49 _ _ _ _ (missed_sum_r0 plan6430 rfl f kcap)
 have hbase3000:plan6430.base=2197:=by decide
 have hw1:wY-1=1048574:=by decide
 have htight:(f.WF:ℤ)≤5553500∧((three f).card:ℤ)≤24200∧((ex2 f).card:ℤ)≤105200:=by
  have hb:=band_tight_bounds d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D) B.card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by unfold exceptional finiteOnes at taxB;omega) (band B common)
  rw[d.weight] at hb
  have hEx2D:(ex2 f).card=B6407H16Total.nativeExceptional d.D:=by rw[hEx2Eq];exact hExEq
  rw[hEx2D,h3eq,←c3];exact hb
 have hwtZ:(weightedSupportDegree Q wY:ℤ)+1760*((regular f).card:ℤ) ≤
    2*(2197*(A6430:ℤ)+880*((regular f).card:ℤ)+183*((ex2 f).card:ℤ)+
       880*((three f).card:ℤ))-1+2358*((f.WF:ℤ)-1048574)+0:=by
  have hfl:1048574≤f.WF:=by omega
  rw[hw1] at wt
  have hs:=Int.ofNat_le.mpr wt
  push_cast [Nat.cast_sub hfl] at hs
  rw[spatial_formula64 f wfHi,←Nat.cast_sum,hms] at hs
  push_cast at hs
  linarith only[hs]
 have hWmax:weightedSupportDegree Q wY≤17195669947:=by
  unfold A6430 at hwtZ
  omega
 have hRoot: ∀ t∈S,t ∉ E→BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree≤ wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (evalZContact f.F t) (P t)=0:=by
   rw[← b.message,← b.contact]
   unfold B6407Table4Common.KerD45Data.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[eval_linePow,← b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=> he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=> he (Finset.mem_union_right _ h))) (load_tilt64 plan6430 rfl b kcap
     (agreement t ht) 0 (spatialCap6430 f) (floor t ht) (spatial_formula64 f wfHi))
 have hDef: ∀ t∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2197:ℤ)*((Az t).card-(A6430:ℤ))≤216532199:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)≤75500:=by have:=gap t ht;omega
  have hcharge:=B6407BetaMarked.charge_identity b kcap
  have hord:=order_sum_zm plan6430 rfl rfl b kcap
   (fun i=> lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  have hE2le:((ex2 f).card:ℤ)≤105200:=htight.2.2
  change (2*(2197:ℤ))*((Az t).card:ℤ)+2*(880:ℤ)*((three f).card:ℤ) +
   (2358:ℤ)*_≤_ at hord
  exact final_price64 _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem native_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5651500)
  (height:mixed q f.F≤42*q)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤510260)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤255600)
  (vCap:(three f).card≤85200)
  (geom:B6407SmallGateOrdinary.Geometry f)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (U:Finset K) (sub:U⊆S)
  (floor:∀ t∈U,(0:ℤ)*0≤(0:ℤ)*G_val f.WF f.k (Az t))
  (gap: ∀ t∈U,G_val f.WF f.k (Az t)<75501)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0∧((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
   103*(d.D.n0:ℤ)+190*(d.D.n1:ℤ)+103*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)≤20971520+780*(d.D.n3:ℤ) ∧ 12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))≤8388608+160*(d.D.n3:ℤ) ∧ 3*((d.D.W_F:ℤ)-5242874)≤3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4 ∧ 70*(d.D.n1:ℤ)+32*(2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ))≤35*((8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+1024))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (large:1000000<S.card):
  JetCap1Certificate6430 u₀ u₁ q U P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  native_exterior_family6430 hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.generic_middle_zero clean mid
 obtain ⟨bad,price,units⟩:=native_exterior_units6411 S P Az use z d mzero rho mon
  (fun x hx=> ⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.natDegree_gj_le 2
 change (d.D.gj 2).natDegree≤ d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree≤408626:=by omega
 have cm:rho.natDegree*mixed q f.F≤408626*(42*q):=Nat.mul_le_mul dr height
 have reserve:408626*(42*q)≤1000000000*q:=by
  rw[← Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact (points _ mapped).1 i rfl
 have jfac:NativeExteriorFactor6430 f den rho:=by
  intro u capU tests
  exact native_exterior_factor_jetcap1 f den red mzero
   (spatialCap6430 f+2*1179*rho.natDegree) plan6430.s (q*plan6430.seed) plan6430.J 1179
   rho mon simple (fun x hx=> (points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i≤3:=fun i=> d.orders ▸ low.orderCap i
 exact exterior_jetcap1_certificate_6430 hq f wfLo wfHi height kcap plane deriv evCap vCap U P Az
  (fun t ht=>native t (sub ht)) (fun t ht=>agreement t (sub ht)) floor gap d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) (fun t ht=>units t (sub ht)) jfac
end
end ProximityPrize.SubmissionBinaryLower.B6445Interior65
end
end UnitGroupOfZ45BigExteriorMoments6430

section UnitGateShort41
namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate regular_capture_cleared)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private theorem fixed_tests_sum48 {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m≤ J+s) (hi:b≤ m) (n:ℕ) (g:R→ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (B6402RegularSystem.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  B6402RegularSystem.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace Short41
private theorem g2_src_early:
  affineMoments 1048575 3870 26339 3871 =
   ![7494256,19335180480,0,20274377204225760,58851448429566324840,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_full:
  affineMoments 1048575 3870 26339 26339 =
   ![94456650,1332858666270,0,1397602098065980410,24698697841904662930350,0,0,0]:=by
 apply extendPairReceipt 1048575 3870 26339 3871 11234 0 3870 0 3871 0 0 (by decide) _ _ g2_src_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_moments:
  moments 1048575 3870 26339 =
   (94456650,1332858666270,1397602098065980410,24698697841904662930350):=by
 rw[moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_early:
  affineMoments 1048575 3869 26334 3870 =
   ![7490385,19320199710,0,20258668750813395,58790656714860472290,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_full:
  affineMoments 1048575 3869 26334 26334 =
   ![94414833,1332009756798,0,1396711952940746643,24678260788845884335458,0,0,0]:=by
 apply extendPairReceipt 1048575 3869 26334 3870 11232 0 3869 0 3870 0 0 (by decide) _ _ g2_cof_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_moments:
  moments 1048575 3869 26334 =
   (94414833,1332009756798,1396711952940746643,24678260788845884335458):=by
 rw[moments_eq_affineMoments,g2_cof_full];rfl
private theorem g2_loc_4192_1550:
  rankKerD 8947 3870=252507169858∧localMoment 8947 3870=1857434513016852:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_4192_1549:
  rankKerD 8947 3869=252454250477∧localMoment 8947 3869=1856947361321838:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3595_1549:
  rankKerD 8946 3869=252392496159∧localMoment 8946 3869=1856327925343305:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3060_1550:
  rankKerD 9318 3870=275957400186∧localMoment 9318 3870=2096994950773373:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3058_1549:
  rankKerD 9316 3869=275769896654∧localMoment 9316 3869=2095102298625525:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_2998_1549:
  rankKerD 8945 3869=252330749580∧localMoment 8945 3869=1855708627830960:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3850_1550:
  rankKerD 11220 3870=412912459365∧localMoment 11220 3870=3654063200184145:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3847_1549:
  rankKerD 11217 3869=412584482652∧localMoment 11217 3869=3650189866904848:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def gate2Weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 17894*A6430+742*(regular f).card+0*238080+4546*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def gate2Depth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 8947
 else if f.k i=1 then 8947
 else if f.k i=2 then (if i∈regular f then 9318 else 8947)
 else 11220
noncomputable def gate2Miss {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 371 else 0
def gate2LocalCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3870:ℤ)*(T+1)-q*localMoment m 3870 -
  ((rankKerD (m-k) 3869:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3869)
def gate2GroupedCost (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*gate2LocalCost q T H 8947 0 +
 (n₁:ℤ)*gate2LocalCost q T H 8947 1 +
 (nₑ:ℤ)*gate2LocalCost q T H 8947 2 +
 (nᵣ:ℤ)*gate2LocalCost q T H 9318 2 +
 (n₃:ℤ)*gate2LocalCost q T H 11220 3
def gate2ExactMargin (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=468473819*q
 ((W+1)*(((T:ℤ)+1)*94456650-q*1332858666270) -
  (((T:ℤ)+1)*1397602098065980410-q*24698697841904662930350)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*94414833-q*1332009756798) -
  (((T:ℤ)-H+1)*1396711952940746643-q*24678260788845884335458)) -
 2*(gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 9318 3870 371 26338:ℤ)*((T:ℤ)+3870*H+1))
def gate2EncodedMargin (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -13848776415335531189098+44229545470415262*t+115711692871955636*n₀+57852369234003182*n₁ -52942800392578750*n₃+296356904312*nₑ
  else
   -13848052560100694781970+44229541504992276*t+115712149424072132*n₀+57852830973482390*n₁ -52937767967070598*n₃+763283096156*nₑ
 else
  if upper=false then
   -27697552801114652792206+88459090846415691*t+231423385496909478*n₀+115704738344513206*n₁ -105885600672144712*n₃+592713808624*nₑ
  else
   -27696105090644979977950+88459082915569719*t+231424298601142470*n₀+115705661823471622*n₁ -105875535821128408*n₃+1526566192312*nₑ
theorem gate2_exact_endpoint (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  gate2ExactMargin q (17894*A6430-1+742*(nᵣ:ℤ)+0*(238080-t)+4546*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  gate2EncodedMargin q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[gate2ExactMargin,gate2EncodedMargin,gate2GroupedCost,gate2LocalCost,feeRows,A6430,
   g2_loc_4192_1550.1,g2_loc_4192_1550.2,g2_loc_4192_1549.1,g2_loc_4192_1549.2,
   g2_loc_3595_1549.1,g2_loc_3595_1549.2,
   g2_loc_3060_1550.1,g2_loc_3060_1550.2,g2_loc_3058_1549.1,g2_loc_3058_1549.2,
   g2_loc_2998_1549.1,g2_loc_2998_1549.2,
   g2_loc_3850_1550.1,g2_loc_3850_1550.2,g2_loc_3847_1549.1,g2_loc_3847_1549.2,part] <;>
  ring
private theorem gate2_endpoint_positive (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ)
  (hp:0<q) (hi:H≤42*q)
  (p0:0<gate2ExactMargin q W WF 0 n₀ n₁ n₃ nᵣ nₑ)
  (p1:0<gate2ExactMargin q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ):
  0<gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ:=by
 have eq:(42*(q:ℤ))*gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ =
   ((42*(q:ℤ))-H)*gate2ExactMargin q W WF 0 n₀ n₁ n₃ nᵣ nₑ +
   (H:ℤ)*gate2ExactMargin q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ:=by
  unfold gate2ExactMargin gate2GroupedCost gate2LocalCost
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ≤0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0≤(H:ℤ):=Int.natCast_nonneg H
 have h2:0≤42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)∨0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def Gate2Pass (q:ℕ) (t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ∧
 0<gate2EncodedMargin q true t n₀ n₁ n₃ nₑ
theorem gate2_failure_bounds (q:ℕ) (hq:q=1∨q=2)
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃≤ t) (hv:n₃≤85200) (hfail: ¬Gate2Pass q t n₀ n₁ n₃ nₑ):
  1000*t+1308*(2*n₀+n₁)≤313142000+1197*n₃:=by
 have result:1000*t+1308*(2*n₀+n₁)≤313142000+1197*n₃:=by
  unfold Gate2Pass at hfail
  push Not at hfail
  by_cases h0:0<gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
  ·have h1:=hfail h0
   rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
  ·have h1:gate2EncodedMargin q false t n₀ n₁ n₃ nₑ≤0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
 exact result
def Gate2Certificate (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤41818 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤468636359*q) ∧
  weightedSupportDegree Q wY≤44638312059 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(8947:ℤ)*((Az z).card-(A6430:ℤ))≤323145000)
private theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*26338≤ W) (r:q*26338≤ T+1):
  (linearDimension 1048575 W 3870 q T 26338 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*94456650-q*1332858666270) -
    (((T:ℤ)+1)*1397602098065980410-q*24698697841904662930350):=by
 have ss:=dimension_eq_moments 1048575 W 3870 q T 26338 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[g2_src_moments] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤ W) (hT:H≤ T)
  (h:1048575*26333≤ W-WF) (r:q*26333≤ T-H+1):
  (linearDimension 1048575 (W-WF) 3869 q (T-H) 26333 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*94414833-q*1332009756798) -
    (((T:ℤ)-H+1)*1396711952940746643-q*24678260788845884335458):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 3869 q (T-H) 26333 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[g2_cof_moments] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem generic_regular_capture_cleared_6430
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1≤ s) (hH:H≤ T)
  (x:I' ↪ K') (y:I'→K'[X]) (hy: ∀ i,(y i).natDegree≤ q)
  (k m b:I'→ℕ) (reg:R'→I') (br:R'→ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i∧br r=extra)
  (marks: ∀ i,b i≠0 → ∃ r,reg r=i∧br r=b i)
  (fc:KerDIdx w WF 1→K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤ Fintype.card R'*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q w+2*extra*R₀.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤ lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) ∧
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈Az then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty→I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) hae
 have deg:=B6407MixedTotal.resultant_ordinate_cap F (source q T u) s J (fdeg 0) quartic.le td
 exact cleared_from_solution hw hs x y reg (Empty.elim:Empty→I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem gate2_local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
  (∑ i:I,gate2LocalCost q T H (gate2Depth f i) (f.k i)) =
   gate2GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   gate2LocalCost q T H (gate2Depth f i) (f.k i) =
   (if i∈s0 then gate2LocalCost q T H 8947 0 else 0) +
   (if i∈s1 then gate2LocalCost q T H 8947 1 else 0) +
   (if i∈s2e then gate2LocalCost q T H 8947 2 else 0) +
   (if i∈s2r then gate2LocalCost q T H 9318 2 else 0) +
   (if i∈s3 then gate2LocalCost q T H 11220 3 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,gate2Depth]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem gate2_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5651500)
  (Az:Finset I) (many:A6430≤ Az.card) (forced:three f ⊆ Az)
  (gapLo:0≤ G_val f.WF f.k Az):
  gate2Weight f < ∑ i:I,if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:ℕ):ℤ) =
    (if i∈regular f then (742:ℤ) else 0) +
    (if i∈three f then (4546:ℤ) else 0) +
    (if i∈Az then (17894:ℤ)+(if f.k i=0 then 0 else 0)+(if f.k i=1 then 0 else 0) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,gate2Depth]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,gate2Miss]
 have hsum:((∑ i:I,if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:ℕ):ℤ) =
   742*((regular f).card:ℤ)+4546*((three f).card:ℤ)+17894*(Az.card:ℤ) +
   0*((Az.filter fun i=> f.k i=0).card:ℤ) +
   0*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have ha3:(Az.filter fun i=> 3≤ f.k i).card=(three f).card:=by
  have heq:(Az.filter fun i=> 3≤ f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=kcap i
   constructor
   ·intro h;omega
   ·intro h;exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[heq]
 have hapart:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
   (Az.filter fun i=> f.k i=2).card+(Az.filter fun i=> 3≤ f.k i).card=Az.card:=by
  have hp: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3≤ f.k i then 1 else 0)=1:=by
   intro i _;have:=kcap i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl hp
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have hG:G_val f.WF f.k Az =
   (f.WF:ℤ)-1048574+((Az.filter fun i=> f.k i=0).card:ℤ) -
    ((Az.filter fun i=> f.k i=1).card:ℤ)-3*((Az.filter fun i=> f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val
  rw[ha3,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(gate2Weight f:ℤ) =
   17894*A6430-1+742*((regular f).card:ℤ) +
    0*(238080-((f.WF-5242874:ℕ):ℤ))+4546*((three f).card:ℤ):=by
  unfold gate2Weight A6430
  omega
 apply Int.ofNat_lt.mp
 rw[hsum,hW]
 rw[hG] at gapLo
 change (A6430:ℕ)≤ Az.card at many
 have hA:(1477460:ℤ)≤(Az.card:ℤ):=by exact_mod_cast many
 have hpartZ:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[← ha3];exact_mod_cast hapart
 have hA6430:(A6430:ℤ)=1477460:=rfl
 rw[hA6430]
 have hwfZ:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[hwfZ]
 linarith only[gapLo,hA,hpartZ]
private theorem gate2_rooms_aux (wf nr n₃:ℕ) (hwfLo:5242874≤ wf) (hwfHi:wf≤5651500)
  (hnr:2097152-239900-255599≤ nr):
  let W:=17894*1477460+742*nr+0*238080+4546*n₃-0*(wf-5242874)-1
  1048575*26338≤ W∧1048575*26333≤ W-wf∧wf≤ W:=by
 dsimp only;omega
private theorem gate2_wmax_aux (wf nr n₃ Wq:ℕ) (hwfLo:5242874≤ wf) (hwfHi:wf≤5651500)
  (hn₃:n₃≤85200)
  (hwt:Wq+742*nr ≤
   (17894*1477460+742*nr+0*238080+4546*n₃-0*(wf-5242874)-1) +
    3870*(wf-1048574)):
  Wq≤44638312059:=by
 omega
theorem gate2_either_cert_or_plane {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5651500)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (h3:count f.k 3≤ f.WF-5242874)
  (pCap:count f.k 0+count f.k 1≤239900+2*count f.k 3)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤255599)
  (vCap:(three f).card≤85200)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (van: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A6430≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0≤ G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)≤83500):
  Gate2Certificate u₀ u₁ q S P Az ∨
   (1000*(f.WF-5242874)+1308*(2*count f.k 0+count f.k 1)≤313142000+1197*count f.k 3):=by
 let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2∧i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs
  exact hs
 by_cases hpass:Gate2Pass q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
 ·left
  let H:=mixed q f.F
  let T:=468473819*q
  let W:=gate2Weight f
  have hWint:(W:ℤ) =
    17894*A6430-1+742*((regular f).card:ℤ) +
    0*(238080-((f.WF-5242874:ℕ):ℤ))+4546*(count f.k 3:ℤ):=by
   dsimp only[W,gate2Weight,A6430]
   rw[h3eq]
   omega
  have hWFint:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<gate2ExactMargin q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=gate2_exact_endpoint q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_right Bool.false_ne_true,← hWint,zero_mul,hWFint] at he
   exact he.symm ▸ hpass.1
  have hp1:0<gate2ExactMargin q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=gate2_exact_endpoint q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_left rfl,← hWint,hWFint] at he
   exact he.symm ▸ hpass.2
  have hpos:0<gate2ExactMargin q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=
   gate2_endpoint_positive q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':exc2.card+3*count f.k 3≤255599:=by rw[← h3eq];exact evCap
  have hRegLo:2097152-239900-255599≤(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=gate2_rooms_aux f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*26338≤ T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*26333≤ T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    gate2LocalCost q T H (gate2Depth f i) (f.k i) =
     (Fintype.card (Seeds (gate2Depth f i) 3870 q T):ℤ) -
      Fintype.card (Seeds (gate2Depth f i-f.k i) 3869 q (T-H)):=by
   have hd:gate2Depth f i≤11220:=by unfold gate2Depth;split_ifs<;>omega
   have hr1:q*(3870+2*gate2Depth f i)≤ T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(3869+2*(gate2Depth f i-f.k i))≤ T-H+1:=by
    have:=Nat.sub_le (gate2Depth f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=seeds_exact (gate2Depth f i) 3870 q T hr1
   have b:=seeds_exact (gate2Depth f i-f.k i) 3869 q (T-H) hr2
   unfold gate2LocalCost
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(linearDimension_bounds wY W 3870 q T 26338 (by decide) hsr).1
  have hhigh:=(linearDimension_bounds wY (W-f.WF) 3869 q (T-H) 26333 (by decide) hcr).2
  have hse:=gate2_src_linear_eq W q T hsr hrt
  have hce:=gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):gate2Depth f r.val=9318:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[gate2Depth,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 3870 371 26338 (T+3870*H))) =
     (regular f).card*(feeRows 9318 3870 371 26338*(T+3870*H+1)):=by
   exact fixed_tests_sum48 9318 3870 371 26338 (T+3870*H) (by decide)
    (by decide) _ (fun r:R=> gate2Depth f r.val) hRcard hRdepth
  have hsurp:
    (∑ i,Fintype.card (Seeds (gate2Depth f i) 3870 q T)) +
     (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 3870 371 26338 (T+3870*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 3869 q (T-H) 26333) <
    Fintype.card (TotalSlots wY W 3870 q T 26338) +
     ∑ i,Fintype.card (Seeds (gate2Depth f i-f.k i) 3869 q (T-H)):=by
   rw[f.fw,hTestsSum]
   have hlin:(linearDimension wY (W-f.WF) 3869 q (T-H) 26333 2:ℤ) +
     2*((∑ i,gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 9318 3870 371 26338:ℤ)*((T:ℤ)+3870*H+1)) <
     (linearDimension wY W 3870 q T 26338 1:ℤ):=by
    rw[gate2_local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 3869 q (T-H) 26333 2:ℤ)+_ <
     (linearDimension 1048575 W 3870 q T 26338 1:ℤ)
    rw[hse,hce]
    unfold gate2ExactMargin at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 9318 3870 371 26338*(T+3870*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 9318 3870 371 26338:ℤ)*((T:ℤ)+3870*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=generic_regular_capture_cleared_6430
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3870) (q:=q) (T:=T) (H:=H) (J:=26338)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
   (Subtype.val:R→I) (fun _=> 371) (regular f) 371
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[gate2Miss,hr]⟩
    ·exact (hi (by simp[gate2Miss,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) hsurp
  have hEcard:E.card≤2097152*(42*q):=by
   have hRle:Fintype.card R≤2097152:=by
    rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤468636359*q:=by
   intro j a
   have:T+3870*H≤468636359*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:weightedSupportDegree Q wY≤44638312059:=by
   have h1:weightedSupportDegree Q wY+742*(regular f).card ≤
     W+3870*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact gate2_wmax_aux f.WF (regular f).card (three f).card (weightedSupportDegree Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[eval_linePow];exact agree z hz i)
    (gate2_load f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(8947:ℤ)*((Az z).card-(A6430:ℤ))≤323145000:=by
   intro z hz
   have hsite (i:I):
     (17894:ℤ)+3870*B6402ResidualGap.charge (f.k i) +
      (if i∈three f then (4546:ℤ) else 0) ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder gate2Depth at o
    unfold B6402ResidualGap.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at hsumL
   simp only[nsmul_eq_mul] at hsumL
   have hcg:=charge_gap_identity f kcap (Az z)
   have hgg:=gapHi z hz
   rw[← hcg] at hgg
   have hfl:wY-1≤ f.WF:=f.lower
   have hintW:(weightedSupportDegree Q wY:ℤ)+742*((regular f).card:ℤ) ≤
     (17894*A6430-1+742*((regular f).card:ℤ) +
      0*(238080-((f.WF-5242874:ℕ):ℤ))+4546*((three f).card:ℤ)) +
     3870*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,← h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at hsumL ⊢
   change _≤(323145000:ℤ)
   dsimp only[A6430] at hintW ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact gate2_failure_bounds q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass
end Short41
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end UnitGateShort41
end Batch68GateShort41
