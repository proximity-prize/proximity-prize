import ProximityPrize.SubmissionBinaryLower.CrossPlan431
set_option Elab.async false

set_option linter.all false
section UnitGroupOfExteriorGraphCapture6411
section
namespace ProximityPrize.SubmissionBinaryLower.B6443XX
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
private theorem tail_col_sum:(∑ i∈Finset.range 350,((2600:ℤ)+3*i+1))=1093575:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 350,((2600:ℤ)+3*i+1)*(2*(i:ℤ)+20517+5*i+1))=23848804350:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows (Fin n) 2600 20517 T H (fun _=> 350)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 2600 20517 T H (fun _=> 350) (fun _=> 2)) ≤
   n*(2187150*((T:ℤ)+1)+23848804350*H):=by
 have single:
   (∑ i:Fin 350,(((testBox 2600 20517 T H i.val).card:ℤ)-(auxBox 2600 20517 T H 2 i.val).card)) ≤
    2187150*((T:ℤ)+1)+23848804350*H:=by
  have hsum:(∑ i∈Finset.range 350,((2600:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(20517+5*(i:ℤ)+1)*H)) =
    2187150*((T:ℤ)+1)+23848804350*H:=by
   have hsplit:(∑ i∈Finset.range 350,((2600:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(20517+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 350,((2600:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 350,((2600:ℤ)+3*i+1)*(2*(i:ℤ)+20517+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤20517+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2600:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 2600 20517 T H (fun _=> 350)):ℤ) =
   (n:ℤ)*(∑ i:Fin 350,((testBox 2600 20517 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 2600 20517 T H (fun _=> 350) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 350,((auxBox 2600 20517 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(6200*A+1100*(regular f).card+1550*(three f).card+350*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 6200+(if i∈regular f then 1100 else 0)+(if i∈three f then 1550 else 0)+(if i∈excTwo f then 350 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1100 else 0)+(if i∈excTwo f then 350 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (22929278399:ℤ)-2200*(n₀+n₁)+900*n₃-1500*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2600:ℤ)*(T+1)-q*(localMoment m 2600) -
  ((rankKerD (m-k) 2599:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2599))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=378512709*q
 (W+1)*((T+1)*46595759-q*477990942522-h*2931022900) -
  (T+1)*501209291992166150+q*6476269751671993893600+h*59062238823033376450 -
  tau*((T+1)*2931022900-q*56326199402200-h*3811062102900)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=378512709*q
 (W-WF+2)*((T-H+1)*46567443-q*477584051308-h*2927642900) -
  (T-H+1)*500782636097533543+q*6469225559547073167208+h*58980315032943481450 -
  tau*((T-H+1)*2927642900-q*56248070704800-h*3805203437100)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=378512709*q
 n₀*localCost q T H 6200 0 +
 n₁*localCost q T H 6200 1 +
 nₑ*localCost q T H 6550 2 +
 nᵣ*localCost q T H 7300 2 +
 n₃*localCost q T H 7750 3 +
 nᵣ*(feeRows 7300 2600 1100 17917)*((T:ℤ)+2600*H+1) +
 nₑ*(2187150*((T:ℤ)+1)+23848804350*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(17917+2600)+2600*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(17917+2600-5)+2599*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤520855) (ec:E+3*n₃≤272093)
  (tight42:1000*t+1317*(n₀+n₁)≤319150000+1145*n₃) (upper:t≤421126) (ht:tau≤t)
  (row:295018*1000000≤1000000*t+2478426*n₀+1239127*n₁-1147673*n₃-72576*tau+22780*E):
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
    local_6200_2600.1,local_6200_2600.2,
    local_6200_2599.1,local_6200_2599.2,
    local_6199_2599.1,local_6199_2599.2,
    local_6550_2600.1,local_6550_2600.2,
    local_6548_2599.1,local_6548_2599.2,
    local_7300_2600.1,local_7300_2600.2,
    local_7298_2599.1,local_7298_2599.2,
    local_7750_2600.1,local_7750_2600.2,
    local_7747_2599.1,local_7747_2599.2] <;>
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
  ((2*(6200*1477060+1100*nr+1550*n₃+350*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(6200*1477060+1100*nr+1550*n₃+350*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*6200 else 0) +
    (if i∈regular f then 2*1100 else 0) +
    (if i∈three f then 2*1550 else 0) +
    (if i∈excTwo f then 2*350 else 0):=by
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
  (by omega:2*(6200*1477060+1100*r+1550*t+350*e)-1 <
   a*(2*6200)+r*(2*1100)+t*(2*1550)+e*(2*350)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (6200+r+t+e) k 2600≤l+2*r):
  (2*6200:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2600*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem cleaned_weight_numeric (w wf nr nt ne:ℕ) (h1:wf≤5664000) (h2:ne+3*nt≤272093)
  (h3:w+2*1100*nr≤2*(6200*1477060+1100*nr+1550*nt+350*ne)-1+2600*(wf-1048574)):
  w≤30596817299:=by
 have h4:=Nat.sub_le_sub_right h1 1048574
 have h5:1≤2*(6200*1477060+1100*nr+1550*nt+350*ne):=by apply Nat.succ_le_of_lt; positivity
 have h6:nt≤90697:=by omega
 have h7:=Nat.sub_add_cancel h5
 linarith only[h2,h3,h4,h6,h7]
private theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5664000) (charge:(excTwo f).card+3*(three f).card≤272093)
  (wt:weightedSupportDegree Q wY+2*1100*(regular f).card≤weight f+2600*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤30596817299:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477060:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ hi charge wt
private theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤272093)
  (wt:weightedSupportDegree Q wY+2*1100*(regular f).card≤weight f+2600*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2600≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2200 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(6200:ℤ)*((Az.card:ℤ)-(A:ℤ))≤399765100:=by
 classical
 have site (i:I):
   (12400:ℤ)+(if i∈three f then (3100:ℤ) else 0)+(if i∈excTwo f then (700:ℤ) else 0)+2600*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1100 else 0) (if i∈three f then 1550 else 0)
   (if i∈excTwo f then 350 else 0)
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
 have wI:(weightedSupportDegree Q wY:ℤ)+2200*((regular f).card:ℤ) ≤
   2*(6200*1477060+1100*((regular f).card:ℤ)+1550*((three f).card:ℤ)+350*((excTwo f).card:ℤ))-1+2600*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(6200*1477060+1100*(regular f).card+1550*(three f).card+350*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(6200*1477060+1100*r+1550*t+350*e))) _ _ _
  have hW:(weight f:ℤ)=2*(6200*1477060+1100*((regular f).card:ℤ)+1550*((three f).card:ℤ)+350*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477060:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤80500:=by omega
 have hEC:((excTwo f).card:ℤ)≤272093:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(6200:ℤ)*((Az.card:ℤ)-(1477060:ℕ))≤(399765100:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 6200 0 +
   (count f.k 1:ℤ)*localCost q T H 6200 1 +
   (exceptionalCount f:ℤ)*localCost q T H 6550 2 +
   ((regular f).card:ℤ)*localCost q T H 7300 2 +
   (count f.k 3:ℤ)*localCost q T H 7750 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 6200 0 else 0) +
   (if i∈s1 then localCost q T H 6200 1 else 0) +
   (if i∈s2e then localCost q T H 6550 2 else 0) +
   (if i∈s2r then localCost q T H 7300 2 else 0) +
   (if i∈s3 then localCost q T H 7750 3 else 0):=by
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=7300∧missDepth f i=1100:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=350:=by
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
  primaryDepth f i≤9200:=by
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
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤378512709*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5664000):
  wf≤2*(6200*1477060+1100*r+1550*t+350*e)-1:=by omega
private theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(17917+2600)+h*2600≤378512709*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(17917+2600-5)+h*2599≤378512709*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤9200):
  q*(2600+2*pd)≤378512709*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤9200):
  q*(2599+2*(pd-k))≤378512709*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤378512709*q+2600*H):d≤378621909*q:=by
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
 let T:=378512709*q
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
 have roomS:1048575*(17917+2600)+2600*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477060:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(17917+2600-5)+2599*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(17917+2600)+h*2600≤T+1:=sr_bound_aux hq height hseed
 have cr:q*(17917+2600-5)+h*2599≤T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2600 q T 17917 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 2600 q T 17917 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 2600 q T 17917 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2599 q (T-H) 17913 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 2599 q (T-H) 17913 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 2599 q (T-H) 17913 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2600 q T 17917 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2599 q (T-H) 17913 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2600 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2599 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2600+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(2599+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 2600 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 2599 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2599 q (T-H) 17913 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 7300 2600 1100 17917)*((T:ℤ)+2600*H+1) +
    (exceptionalCount f:ℤ)*(2187150*((T:ℤ)+1)+23848804350*H)) <
   rectangleDimension 1048575 (weight f) 2600 q T 17917 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.Tests 7300 2600 1100 17917 (T+2600*H)):ℤ) =
   (feeRows 7300 2600 1100 17917:ℤ)*((T:ℤ)+2600*H+1):=by
  rw[B6402RegularSystem.card_tests 7300 2600 1100 17917 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[excTwo_card_eq])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2600 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 7300 2600 1100 17917 (T+2600*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2600 20517 T H (fun _=> 350)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2599 q (T-H) 17913 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2600 q T 17917 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2599 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2600 20517 T H (fun _=> 350) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 obtain ⟨e,emem,eonto⟩:=enum_finset (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2600 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2600 1100 17917 (T+2600*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2600 20517 T H (fun _=> 350)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2599 q (T-mixed q f.F) 17913 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2600 q T 17917 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2599 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2600 20517 T H (fun _=> 350) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2600 1100 17917 (T+2600*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 7300 2600 1100 17917 (T+2600*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2599 q (T-mixed q f.F) 17913 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2599 q (T-H) 17913 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1100:ℕ)=1100:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1100=missDepth f i)∨(∃ j,e j=i∧350=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_cleared
  (J:=17917) (JB:=20517) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1100 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1100) (fun _=> 350) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤378621909*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤272093:=by
  rw[excTwo_eq_exceptions,h3]
  have he:count f.k 3=(B6407LabelAlphabet.forced f).card:=by unfold count B6407LabelAlphabet.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold B6407LabelAlphabet.charge at ch
  omega
 have qw:weightedSupportDegree Q wY≤30596817299:=cleaned_weight hi hcharge wt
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
    2*(6200:ℤ)*((Az z).card-(A:ℤ))≤399765100:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 6200 28317 (378621909*q) 30596817299 399765100
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.B6443XX
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402MixedDegree
open B6402LocatorDivision B6402LocatorOrder P64Caps.Weighted P64LineOrder
open scoped Classical BigOperators
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [DecidableEq I]
local notation "Tri" => BiPoly (Polynomial K)
local notation (priority := high) "X" => Polynomial.X
noncomputable def spatialEmbed6411:K[X] →+* Tri:=C.comp (Polynomial.mapRingHom C)
theorem spatialEmbed_ne6411 {p:K[X]} (hn:p≠0):spatialEmbed6411 p≠0:=
 C_ne_zero.mpr ((Polynomial.map_ne_zero_iff C_injective).mpr hn)
theorem spatialEmbed_weight6411 (p:K[X]) (hn:p≠0) (w:ℕ):
  weightedSupportDegree (spatialEmbed6411 p) w=p.natDegree:=by
 rw[show spatialEmbed6411 p=C (p.map C) from rfl,weight_C]
 ·exact natDegree_map_eq_of_injective C_injective p
 ·exact (Polynomial.map_ne_zero_iff C_injective).mpr hn
theorem spatialEmbed_specialize6411 (p:K[X]) (z:K) (P:K[X]):
  BCHKSSubstitutionVanish.triEval (spatialEmbed6411 p) z P=p:=by
 rw[←P64Cofactor.triEvalHom_apply]
 have h:(evalRingHom z).comp C=RingHom.id K:=by ext c;simp
 simp[spatialEmbed6411,P64Cofactor.triEvalHom,Polynomial.map_map,h]
theorem spatialEmbed_line6411 (p:K[X]) {a:K} (away:p.eval a≠0) (y:K[X]):
  lineOrd (spatialEmbed6411 p) a y=0:=by
 have ev:evalXAt (spatialEmbed6411 p) a=C (C (p.eval a)):=by
  simp[evalXAt,spatialEmbed6411,eval_map,eval₂_at_apply]
 have ne:evalXAt (spatialEmbed6411 p) a≠0:=by rw[ev];simpa using away
 exact Nat.eq_zero_of_le_zero ((lineOrd_le_natDegree a y ne).trans_eq (natDegree_C _))
theorem coprime_external6411 (p:K[X]) (a:K) (away:p.eval a≠0):
  IsCoprime ((X:K[X])-C a) p:=by
 apply (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
 exact fun h=> away (dvd_iff_isRoot.mp h)
theorem exterior_clean6411 (p:K[X]) (pn:p≠0) (x:I↪K) (S:Finset I)
  (b n w cap seed:ℕ) (away: ∀ i,p.eval (x i)≠0) (Q:Tri) (qn:Q≠0)
  (qreg:locator x S b∣Q) (qext:spatialEmbed6411 (p^n)∣Q)
  (qw:weightedSupportDegree Q w≤cap+n*p.natDegree)
  (qz: ∀ j a,((Q.coeff j).coeff a).natDegree≤ seed):
  ∃ U:Tri,U≠0∧Q=locator x S b*spatialEmbed6411 (p^n)*U ∧
   U.natDegree≤Q.natDegree∧weightedSupportDegree U w+2*b*S.card≤ cap ∧
   (∀ j a,((U.coeff j).coeff a).natDegree≤ seed) ∧
   (∀ i (y:K[X]),lineOrd Q (x i) y≤(if i∈S then 2*b else 0)+lineOrd U (x i) y) ∧
   ∀ (z:K) (P:K[X]),BCHKSSubstitutionVanish.triEval Q z P=0→BCHKSSubstitutionVanish.triEval U z P=0:=by
 classical
 have co:IsCoprime (locator x S b) (spatialEmbed6411 (p^n)):=by
  apply IsCoprime.prod_left
  intro i hi
  have h:=((coprime_external6411 p (x i) (away i)).pow (m:=2*b) (n:=n)).map spatialEmbed6411
  simpa [spatialEmbed6411,fibre] using h
 obtain ⟨U,eq⟩:=co.mul_dvd qreg qext
 have un:U≠0:=fun h=> qn (by rw[eq,h,mul_zero])
 have en:=spatialEmbed_ne6411 (pow_ne_zero n pn)
 have ln:=loc_ne x S b
 have both:=mul_ne_zero ln en
 refine ⟨U,un,eq,?_,?_,quotient_seed Q _ U qn eq _ qz,?_,?_⟩
 ·rw[eq,natDegree_mul both un];omega
 ·rw[eq,weightedSupportDegree_mul _ _ _ both un,weightedSupportDegree_mul _ _ _ ln en,
   weighted_locator,spatialEmbed_weight6411 _ (pow_ne_zero n pn),natDegree_pow] at qw
  omega
 ·intro i y
  rw[eq,lineOrd_mul both un,lineOrd_mul ln en,spatialEmbed_line6411 (p^n) (by simpa using pow_ne_zero n (away i)) y,add_zero]
  exact Nat.add_le_add_right (ord_le x S b i y) _
 ·intro z P root
  rw[eq,P64Cofactor.triEval_mul,P64Cofactor.triEval_mul,spatialEmbed_specialize6411] at root
  exact (mul_eq_zero.mp root).resolve_left (mul_ne_zero (curve_ne x S b z P) (pow_ne_zero n pn))
theorem zero_of_orders_exterior6411 [Fintype I] (x:I↪K) (p Q:K[X]) (pn:p≠0)
  (away: ∀ i,p.eval (x i)≠0) (n:ℕ) (m:I→ℕ)
  (old: ∀ i,(X-C (x i))^(m i)∣Q) (extra:p^n∣Q)
  (budget:Q.natDegree<(∑ i,m i)+n*p.natDegree):Q=0:=by
 classical
 obtain ⟨U,eq⟩:=extra
 by_contra qn
 have un:U≠0:=fun h=> qn (by rw[eq,h,mul_zero])
 have each (i:I):(X-C (x i))^(m i)∣U:=by
  have h:=(coprime_external6411 p (x i) (away i)).pow (m:=m i) (n:=n)
  apply h.dvd_of_dvd_mul_left
  exact eq ▸ old i
 rw[eq,natDegree_mul (pow_ne_zero n pn) un,natDegree_pow] at budget
 exact un (B6407MixedRegular.zero_of_root_orders x U m each (by omega))
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
end
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [Fintype R]
theorem graph_external6411 (F G:ContactPoly (Polynomial K)) (rho:K[X]) (z:K)
  (P:K[X]) (s n:ℕ) (hf:F.natDegree≤1) (hg:G.natDegree≤ s)
  (onF:evalContact (evalZContact F z) P=0)
  (un:IsCoprime rho (((evalZContact F z).coeff 1).eval P))
  (div:spatialEmbed6411 (rho^n)∣resultant F G 1 s):
  rho^n∣evalContact (evalZContact G z) P:=by
 obtain ⟨v,hv⟩:=div
 let φ:=Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
 have h:=congrArg (fun Q=> (φ Q).eval P) hv
 have hspec:(φ (resultant F G 1 s)).eval P =
   ((evalZContact F z).coeff 1).eval P^s*evalContact (evalZContact G z) P:=by
  rw[←Polynomial.resultant_map_map F G 1 s φ]
  exact B6402MissedFibres.resultant_on_witness (evalZContact F z) (evalZContact G z) P s
   (natDegree_map_le.trans hf) (natDegree_map_le.trans hg) onF
 change (φ (resultant F G 1 s)).eval P=(φ (spatialEmbed6411 (rho^n)*v)).eval P at h
 rw[hspec,map_mul,eval_mul] at h
 change _=BCHKSSubstitutionVanish.triEval (spatialEmbed6411 (rho^n)) z P*_ at h
 rw[spatialEmbed_specialize6411] at h
 exact un.pow.dvd_of_dvd_mul_left ⟨_,h⟩
theorem capture_from_ordered_exterior6411 {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1≤ s)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (k m b:I→ℕ) (br regularPrimary:R→ℕ) (be er:E→ℕ)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (testOrder: ∀ r,2*regularPrimary r+3*s≤ resultantOrder (m (reg r)) (k (reg r)) s)
  (regForm: ∀ r,ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (B6402RegularWitness.quartic F (x (reg r))))
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w W s q T) (v:Aux K m k s 1 q T H)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i,rho.eval (x i)≠0) (extra:ℕ)
  (qext:spatialEmbed6411 (rho^extra)∣resultant F (source q T u) 1 s)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree≤ J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*regularPrimary r+3*s≤2*l+j→j≤ J+4*s →
   ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E→ Fibre K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (exTests: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
   ((X:Fibre K)^(er r)) (L r) (be r) (B6402ExceptionalInterpolation.localSource (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card≤ Fintype.card R*H ∧
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree≤ T+s*H) ∧
   (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) ∧
   ∀ z∉excluded,∀ P:K[X],P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    IsCoprime rho (((evalZContact F z).coeff 1).eval P) →
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i)+extra*rho.natDegree →
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=source_bounds hw0 u
 have Ftop:F.coeff 1≠0:=by rw[←slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=ordGE_resultant_deg1_ge hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 have regOrd (r:R):OrdGE Q (x (reg r)) (y (reg r)) (2*regularPrimary r+3*s):=by
  intro a j small
  exact ordR (reg r) a j (small.trans_le (testOrder r))
 obtain ⟨excluded,count,safe⟩:=B6402RegularExceptions.excluded F q H height
  (fun r:R=> x (reg r)) Finset.univ
  (fun r _=> B6402RegularExceptions.nonzero_quartic F _ _ (regF r) (regForm r))
 have loc (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply B6402RegularLocator.regular_locator F G (x (reg r)) (y (reg r)) (regularPrimary r) (br r) s J
   slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 have zcap (j a:ℕ):((Q.coeff j).coeff a).natDegree≤ T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=B6402RegularSystem.resultant_weight F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 refine ⟨excluded,by simpa only [Finset.card_univ] using count,zcap,ordR,?_⟩
 intro z hz P pd onF units load
 let n (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have pow (i:I):(X-C (x i))^(n i)∣evalContact (evalZContact G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  ·simp only[n,ite_eq_left h]
   exact B6402WitnessRootLoad.fitted (x i) (y i) z P fc (decode (width q T) u)
    (multiplier (decode (localWidth q (T-H)) (v i))) (m i) (primary i) (heq ▸ onF) h
  simp only[n,ite_eq_right h]
  by_cases d:b i=0
  ·simp[d]
  rcases mark i d with ⟨r,hr,dR⟩|⟨r,hr,dE⟩
  ·have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[←hr,←dep]
   exact B6402RegularWitness.regular_miss F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (regForm r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (loc r)
  ·have dep:be r=b (ex r):=dE.trans (congrArg b hr).symm
   rw[←hr,←dep]
   exact B6402MissWitness.exceptional_miss (x (ex r)) (y (ex r)) z P fc (decode (width q T) u)
    (er r) (be r) (L r) (exForm r) (exTests r) (heq ▸ onF) (hr.symm ▸ h)
 have dG:=natDegree_evalContact_le w W hw.le (evalZContact G z) P pd
  (B6402WitnessRootLoad.specialize_degree w W G Gw z)
 have extPow:=graph_external6411 F G rho z P s extra slope.le Gs onF units qext
 letI:=Classical.decEq I
 have vanish:=zero_of_orders_exterior6411 x rho _ pn away extra n pow extPow (dG.trans_lt load)
 exact triEval_resultant_eq_zero F G 1 s slope.le Gs (by omega) z P onF vanish
theorem capture_from_exterior6411 {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1≤ s)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (k m b:I→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w W s q T) (v:Aux K m k s 1 q T H)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i,rho.eval (x i)≠0) (extra:ℕ)
  (qext:spatialEmbed6411 (rho^extra)∣resultant F (source q T u) 1 s)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree≤ J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s≤2*l+j→j≤ J+4*s →
   ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E→ Fibre K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (exTests: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
   ((X:Fibre K)^(er r)) (L r) (be r) (B6402ExceptionalInterpolation.localSource (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card≤ Fintype.card R*H ∧
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree≤ T+s*H) ∧
   (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) ∧
   ∀ z∉excluded,∀ P:K[X],P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    IsCoprime rho (((evalZContact F z).coeff 1).eval P) →
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i)+extra*rho.natDegree →
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 have hw0:0< w:=by omega
 have testOrder (r:R):2*m (reg r)+3*s≤ resultantOrder (m (reg r)) (k (reg r)) s:=by
  rw[kreg r]
  simp only[resultantOrder,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3,le_refl]
 have regForm (r:R):ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (B6402RegularWitness.quartic F (x (reg r))):=by
  have h:=ord (reg r)
  rw[kreg r] at h
  simpa only [B6402RegularWitness.top F _ _ quartic.le] using
   B6402OrderTwoFibres.form hw0 (x (reg r)) (y (reg r)) fc F heq h slope inv quartic.le
 exact capture_from_ordered_exterior6411 hw hs x y reg ex k m b br (fun r=> m (reg r)) be er mark
  fc F heq height irr slope inv quartic ord testOrder regForm regF
  u v rho pn away extra qext proper qcap primary regTests L exForm exTests
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorHasse B6407Prefix
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem native_zero_middle_slope (D:KerD45Data) (mid:D.gj 1=0):
  D.f1=C (D.gj 2)*X^4+C (D.gj 0):=by
 rw[D.f1_eq_sum,Fin.sum_univ_three]
 norm_num[mid,add_comm]
private theorem shifted_slope (D:KerD45Data) (mid:D.gj 1=0) (x y:K):
  shiftBi x y D.f1=C ((D.gj 2).comp (C x+X))*X^4+
   C ((D.gj 2*(C y)^4+D.gj 0).comp (C x+X)):=by
 have t:(C (C y)+X:BiPoly K)^4=(C (C y))^4+X^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
 rw[native_zero_middle_slope D mid,shiftBi_add,shiftBi_mul,shiftBi_C,shiftBi_pow,shiftBi_X,t,
  shiftBi_C,mul_add]
 simp only[←map_pow,←map_mul,add_comp,mul_comp,C_comp]
 rw[map_add]
 ring
theorem native_receiver_power (D:KerD45Data) (mid:D.gj 1=0) (i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.gj 2*(C (D.y i))^4+D.gj 0:=by
 apply pow_dvd_of_shift_coeff_zero
 intro n hn
 have h:=(D.local_biMult_f0_f1 i).2 n 0 (by omega)
 change ((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff 0).coeff n=0 at h
 rw[shifted_slope D mid] at h
 simpa only [coeff_add,coeff_C_mul_X_pow,if_neg (by decide:(0:ℕ)≠4),
  zero_add,coeff_C,ite_true] using h
theorem native_operator_zero (D:KerD45Data) (mid:D.gj 1=0)
  (load:2*(D.W_F+1-5*wY)+2097152+(D.W_F+1-wY)<
   4*((Finset.univ:Finset I).filter fun i=>2≤ D.k i).card):
  ∃ κ:K[X],hasseDeriv 2 Ndom=κ*Ndom.derivative∧op (D.gj 2) κ (Ndom*D.gj 0)=0:=by
 obtain ⟨κ,kd,rel⟩:=B6407ExteriorNative.locator_operator_coefficient
 refine ⟨κ,rel,?_⟩
 apply operator_zero_on BinaryIRSProfile.domain D.y
  ((Finset.univ:Finset I).filter fun i=>2≤ D.k i) (D.gj 2) (D.gj 0) Ndom κ rel kd
 ·intro i hi
  have k:=(Finset.mem_filter.mp hi).2
  exact (pow_dvd_pow _ (by omega:3≤2*D.k i-1)).trans (native_receiver_power D mid i)
 ·intro i _
  exact B6407ExteriorNative.locator_root i
 ·have a:=D.natDegree_gj_le 2
  have c:=D.natDegree_gj_le 0
  have M:=B6407ExteriorNative.locator_degree
  have da:(D.gj 2).natDegree≤ D.W_F+1-5*wY:=a
  have dc:(D.gj 0).natDegree≤ D.W_F+1-wY:=c
  omega
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle
namespace ProximityPrize.SubmissionBinaryLower.B6430ZeroMiddleDirect
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private theorem char2_pow4_add {R:Type*} [CommRing R] [CharP R 2] (u v:R):
  (u+v)^4=u^4+v^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  ← pow_mul,← pow_mul]
theorem char2_derivative_sq {R:Type*} [CommRing R] [CharP R 2] (p:R[X]):
  (p^2).derivative=0:=by
 have h2:((2:ℕ):R)=0:=CharP.cast_eq_zero R 2
 rw[derivative_pow,h2,map_zero,zero_mul,zero_mul]
theorem char2_derivative_pow4 {R:Type*} [CommRing R] [CharP R 2] (p:R[X]):
  (p^4).derivative=0:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul]
 exact char2_derivative_sq _
private theorem delta_ne_zero {D:KerD45Data} (S:KerD45Syzygy D):
  S.p.comp (X^2)≠0:=
 fun z=> S.hp ((comp_X_sq_eq_zero_iff _).mp z)
private theorem zero_middle_M21_M10_zero {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0):
  S.M21=0∧S.M10=0:=by
 have dn:S.p.comp (X^2)≠0:=delta_ne_zero S
 obtain ⟨ab,_,bc⟩:=native_Wronskians S
 rw[mid,mul_zero,derivative_zero] at ab
 rw[mid,zero_mul,derivative_zero] at bc
 exact ⟨(comp_X_sq_eq_zero_iff _).mp ((mul_eq_zero.mp ab.symm).resolve_left dn),
  (comp_X_sq_eq_zero_iff _).mp ((mul_eq_zero.mp bc.symm).resolve_left dn)⟩
private theorem zero_middle_Pj1_Bj1_zero {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0):
  D.Pj 1=0∧D.Bj 1=0:=by
 have hb:D.Bj 1=0:=by
  have h:=gj_derivative D 1
  rw[mid,derivative_zero] at h
  exact (comp_X_sq_eq_zero_iff _).mp h.symm
 have hp:D.Pj 1=0:=by
  have h:=syzygy_derivative S 1
  rw[mid,zero_mul,derivative_zero] at h
  exact (comp_X_sq_eq_zero_iff _).mp ((mul_eq_zero.mp h.symm).resolve_left (delta_ne_zero S))
 exact ⟨hp,hb⟩
theorem zero_middle_resultant_identity {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (y:K):
  let a:=D.gj 2
  let C₀:=D.gj 0+a*C (y^4)
  let B:=(D.A0sh y 2).comp (X^2)
  let L₀:=(D.A0sh y 0).comp (X^2)
  let W:=(a*D.gj 0).derivative
  let δ:=S.p.comp (X^2)
  let U:=S.M20.comp (X^2)
  W=δ*U ∧
  (a*C₀).derivative=W ∧
  W≠0 ∧
  C₀≠0 ∧
  a*L₀+C₀*B=(S.R+C y*δ)*U ∧
  D.ResY=a*(a*L₀+C₀*B)^4+C₀*W^4:=by
 dsimp only
 set a:=D.gj 2
 set c:=D.gj 0
 set C₀:=c+a*C (y^4)
 set B:=(D.A0sh y 2).comp (X^2)
 set L₀:=(D.A0sh y 0).comp (X^2)
 set W:=(a*c).derivative
 set δ:=S.p.comp (X^2)
 set U:=S.M20.comp (X^2)
 have dn:δ≠0:=delta_ne_zero S
 have hW:W=δ*U:=(native_Wronskians S).2.1
 have hAC:(a*C₀).derivative=W:=by
  have h1:a*C₀=a*c+a^2*C (y^4):=by dsimp[C₀];ring
  have h2:(a^2*C (y^4)).derivative=0:=by
   rw[derivative_mul,char2_derivative_sq,derivative_C,zero_mul,mul_zero,add_zero]
  rw[h1,derivative_add,h2,add_zero]
 obtain ⟨hM21,hM10⟩:=zero_middle_M21_M10_zero S mid
 have hQ2:S.Q2=S.M20^2:=by
  unfold KerD45Syzygy.Q2
  rw[hM21,hM10,mul_zero,add_zero]
 have hResU:D.ResY=S.H1*U^4:=by
  rw[S.ResY_eq_H1_mul_Q2_sq,hQ2,pow_comp]
  dsimp[U]
  ring
 have hUn:U≠0:=by
  intro z
  apply D.ResY_ne_zero
  rw[hResU,z,zero_pow (by decide),mul_zero]
 have hWn:W≠0:=by
  rw[hW]
  exact mul_ne_zero dn hUn
 have hCn:C₀≠0:=by
  intro z
  apply hWn
  rw[← hAC,z,mul_zero,derivative_zero]
 obtain ⟨hP1,hB1⟩:=zero_middle_Pj1_Bj1_zero S mid
 have hB:B=(D.Pj 2).comp (X^2)+C y*a.derivative:=by
  dsimp[B,a]
  unfold KerD45Data.A0sh KerD45Data.Bsh
  simp only[Fin.val_two,add_comp,mul_comp,C_comp,← gj_derivative D 2]
 have hCderiv:C₀.derivative=c.derivative+C (y^4)*a.derivative:=by
  dsimp[C₀]
  rw[derivative_add,derivative_mul,derivative_C,mul_zero,add_zero]
  ring
 have hL:L₀=(D.Pj 0).comp (X^2)+C (y^4)*(D.Pj 2).comp (X^2) +
   C y*C₀.derivative:=by
  dsimp[L₀]
  rw[hCderiv]
  unfold KerD45Data.A0sh KerD45Data.Bsh
  simp only[Fin.val_zero,hP1,hB1,mul_zero,add_zero,add_comp,mul_comp,C_comp,
   ← gj_derivative D 0,← gj_derivative D 2]
  dsimp[a,c]
 have hMid:a*L₀+C₀*B=(S.R+C y*δ)*U:=by
  apply mul_left_cancel₀ dn
  have hP0:δ*(D.Pj 0).comp (X^2)=c.derivative*S.R+c*S.R.derivative:=by
   have h:=syzygy_derivative S 0
   rw[derivative_mul] at h
   exact h.symm
  have hP2:δ*(D.Pj 2).comp (X^2)=a.derivative*S.R+a*S.R.derivative:=by
   have h:=syzygy_derivative S 2
   rw[derivative_mul] at h
   exact h.symm
  have hWexp:δ*U=a.derivative*C₀+a*C₀.derivative:=by
   rw[← hW,← hAC,derivative_mul]
  have hδL:δ*L₀=C₀.derivative*S.R+C₀*S.R.derivative+C y*δ*C₀.derivative:=by
   rw[hL]
   have hmul:δ*((D.Pj 0).comp (X^2)+C (y^4)*(D.Pj 2).comp (X^2) +
     C y*C₀.derivative) =
     (δ*(D.Pj 0).comp (X^2))+C (y^4)*(δ*(D.Pj 2).comp (X^2)) +
     C y*δ*C₀.derivative:=by ring
   rw[hmul,hP0,hP2,hCderiv]
   dsimp[C₀]
   ring
  have hδB:δ*B=a.derivative*S.R+a*S.R.derivative+C y*δ*a.derivative:=by
   rw[hB]
   have hmul:δ*((D.Pj 2).comp (X^2)+C y*a.derivative) =
     (δ*(D.Pj 2).comp (X^2))+C y*δ*a.derivative:=by ring
   rw[hmul,hP2]
  have hLHS:δ*(a*L₀+C₀*B)=a*(δ*L₀)+C₀*(δ*B):=by ring
  have hRHS:δ*((S.R+C y*δ)*U)=(S.R+C y*δ)*(δ*U):=by ring
  rw[hLHS,hRHS,hδL,hδB,hWexp]
  have h2:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination h2*(a*C₀*S.R.derivative)
 have hH1:S.H1=a*(S.R+C y*δ)^4+C₀*δ^4:=by
  unfold KerD45Syzygy.H1
  rw[mid,mul_zero,add_zero,char2_pow4_add,mul_pow,← map_pow]
  dsimp[C₀,δ,a,c]
  have h2:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination -h2*(a*C (y^4)*δ^4)
 have hRes:D.ResY=a*(a*L₀+C₀*B)^4+C₀*W^4:=by
  rw[hResU,hH1,hMid,hW]
  ring
 exact ⟨hW,hAC,hWn,hCn,hMid,hRes⟩
theorem zero_middle_normal_form_clear43 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (μ:K) (d r:K[X]),μ≠0∧d≠0∧r≠0 ∧
   (D.gj 2*D.gj 0).derivative*d^4=C μ*(D.gj 2)^2*Ndom^2*r^4 ∧
   ∀ y:K,∃ d₀ v:K[X],d₀≠0 ∧
    C μ*(D.gj 2*(D.gj 0+D.gj 2*C (y^4))*d₀^4) =
     (D.gj 2*D.gj 0).derivative*Ndom*d₀^4+C μ*((D.gj 2)^2*v^4):=by
 set a:=D.gj 2
 set c:=D.gj 0
 set δ:=S.p.comp (X^2)
 set M:=Ndom
 set W:=(a*c).derivative
 have hWn:W≠0:=(zero_middle_resultant_identity S mid 0).2.2.1
 have dn:δ≠0:=delta_ne_zero S
 have an:a≠0:=D.g2_ne_zero
 obtain ⟨rN,rD,hrD,hR⟩:=IsFractionRing.div_surjective (A:=K[X]) R
 obtain ⟨tN,tD,htD,hT⟩:=IsFractionRing.div_surjective (A:=K[X]) T
 have hrDn:rD≠0:=nonZeroDivisors.ne_zero hrD
 have htDn:tD≠0:=nonZeroDivisors.ne_zero htD
 set d:=rD*tD
 set r':=rN*tD
 set t':=tN*rD
 have hdn:d≠0:=mul_ne_zero hrDn htDn
 have inj:Function.Injective planeMap:=IsFractionRing.injective K[X] E
 have nz (p:K[X]) (hp:p≠0):planeMap p≠0:=
  fun h=> hp (inj (h.trans (map_zero planeMap).symm))
 have hR':R=planeMap r'/planeMap d:=by
  rw[← hR]
  dsimp[r',d]
  rw[map_mul,map_mul]
  have h1:=nz rD hrDn
  have h2:=nz tD htDn
  field_simp
 have hT':T=planeMap t'/planeMap d:=by
  rw[← hT]
  dsimp[t',d]
  rw[map_mul,map_mul]
  have h1:=nz rD hrDn
  have h2:=nz tD htDn
  field_simp
 have hEval:(D.f1.map planeMap).eval (planeValue S) =
   planeMap a*(planeMap S.R/planeMap δ)^4+planeMap c:=by
  rw[(mapped_native_contact_forms S).1]
  simp only[quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X,mid,map_zero,zero_mul,
   add_zero]
  rfl
 rw[hEval,hR',hT'] at normal
 have hClearE:planeMap (a*c*(δ*d)^4+a^2*(S.R*d)^4) =
   planeMap (a^2*M^3*(r'*δ)^4+a^2*M^4*(t'*δ)^4):=by
  have han:=nz a an
  have hdnE:=nz d hdn
  have hδn:=nz δ dn
  simp only[map_add,map_mul,map_pow]
  field_simp at normal
  linear_combination planeMap a*normal
 have hClear:a*c*(δ*d)^4+a^2*(S.R*d)^4 =
   a^2*M^3*(r'*δ)^4+a^2*M^4*(t'*δ)^4:=
  inj hClearE
 have hDeriv:=congrArg Polynomial.derivative hClear
 have hM3:(M^3).derivative=M^2*M.derivative:=by
  rw[show M^3=M^2*M by ring,derivative_mul,char2_derivative_sq M,zero_mul,zero_add]
 simp only[derivative_add,derivative_mul,char2_derivative_pow4,char2_derivative_sq,
  hM3,mul_zero,zero_mul,add_zero,zero_add] at hDeriv
 obtain ⟨hMd,hμn,_⟩:=B6407ExteriorNative.locator_structure
 rw[hMd] at hDeriv
 have hWdef:W=a.derivative*c+a*c.derivative:=derivative_mul
 have hFactor:δ^4*(W*d^4)=δ^4*(C (Ndom.coeff 1)*a^2*M^2*r'^4):=by
  rw[hWdef]
  linear_combination hDeriv
 have hEq:W*d^4=C (Ndom.coeff 1)*a^2*M^2*r'^4:=
  mul_left_cancel₀ (pow_ne_zero 4 dn) hFactor
 have hr'n:r'≠0:=by
  intro z
  have h0:W*d^4=0:=by rw[hEq,z,zero_pow (by decide),mul_zero]
  exact mul_ne_zero hWn (pow_ne_zero 4 hdn) h0
 refine ⟨Ndom.coeff 1,d,r',hμn,hdn,hr'n,hEq, ?_⟩
 intro y
 refine ⟨δ*d,S.R*d+M*(t'*δ)+C y*(δ*d),mul_ne_zero dn hdn, ?_⟩
 have hh:=eq_sub_of_add_eq hClear
 rw[CharTwo.sub_eq_add] at hh
 change C (Ndom.coeff 1)*(a*(c+a*C (y^4))*(δ*d)^4) =
   W*M*(δ*d)^4+_
 rw[mul_add a c,add_mul,hh,char2_pow4_add,char2_pow4_add,map_pow]
 linear_combination -(M*δ^4)*hEq
theorem zero_middle_normal_form_derivative {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (μ:K) (d r:K[X]),μ≠0∧d≠0∧r≠0 ∧
   (D.gj 2*D.gj 0).derivative*d^4=C μ*(D.gj 2)^2*Ndom^2*r^4:=by
 obtain ⟨μ,d,r,hμ,hd,hr,h,_⟩:=zero_middle_normal_form_clear43 S mid R T normal
 exact ⟨μ,d,r,hμ,hd,hr,h⟩
section PolyHelpers
variable {F:Type*} [Field F]
theorem rootMultiplicity_pow_eq (p:F[X]) (hp:p≠0) (x:F) (n:ℕ):
  (p^n).rootMultiplicity x=n*p.rootMultiplicity x:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp),ih,
   Nat.succ_mul]
theorem rootMultiplicity_derivative_ge (p:F[X]) (x:F) (hp':p.derivative≠0):
  p.rootMultiplicity x-1≤p.derivative.rootMultiplicity x:=by
 set k:=p.rootMultiplicity x with hk
 by_cases h0:k=0
 ·omega
 ·have hdvd:(X-C x)^k∣p:=hk ▸ pow_rootMultiplicity_dvd p x
  rcases hdvd with ⟨q,hq⟩
  have hpow:(X-C x)^k=(X-C x)^(k-1)*(X-C x):=by
   conv_lhs=> rw[← Nat.sub_add_cancel (Nat.pos_of_ne_zero h0),pow_succ]
  have hderiv:(X-C x)^(k-1)∣p.derivative:=by
   rw[hq,derivative_mul,derivative_pow]
   refine dvd_add ?_ ?_
   ·refine ⟨C (k:F)*(X-C x).derivative*q, ?_⟩
    ring
   ·rw[hpow]
    exact ⟨(X-C x)*q.derivative,by ring⟩
  exact (Polynomial.le_rootMultiplicity_iff hp').mpr hderiv
theorem rootMultiplicity_derivative_eq_zero_of_one (p:F[X]) (x:F)
  (hp:p≠0) (h1:p.rootMultiplicity x=1):
  p.derivative.rootMultiplicity x=0:=by
 have hdvd:(X-C x)^1∣p:=h1 ▸ pow_rootMultiplicity_dvd p x
 rw[pow_one] at hdvd
 rcases hdvd with ⟨q,hq⟩
 have hqn:q.eval x≠0:=by
  intro hqz
  have hqdvd:X-C x∣q:=dvd_iff_isRoot.mpr hqz
  have h2:(X-C x)^2∣p:=by
   rw[hq,sq]
   exact mul_dvd_mul_left _ hqdvd
  have hle:=(Polynomial.le_rootMultiplicity_iff hp).mpr h2
  omega
 have hev:p.derivative.eval x≠0:=by
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
  exact hqn
 exact Polynomial.rootMultiplicity_eq_zero hev
theorem rootMultiplicity_C_ne_zero (u:F) (hu:u≠0) (x:F):
  (C u).rootMultiplicity x=0:=
 Polynomial.rootMultiplicity_eq_zero (by simpa using hu)
private theorem rootMultiplicity_eq_one_of_deriv_ne_zero [CharP F 2] (p:F[X]) (x:F)
  (hp:p≠0) (hroot:p.IsRoot x) (hderiv:p.derivative.eval x≠0):
  p.rootMultiplicity x=1:=by
 have hge:1≤p.rootMultiplicity x:=(rootMultiplicity_pos hp).mpr hroot
 have hle:p.rootMultiplicity x≤1:=by
  by_contra hgt
  have h2:(X-C x)^2∣p:=
   (pow_dvd_pow _ (by omega:2≤p.rootMultiplicity x)).trans (pow_rootMultiplicity_dvd p x)
  rcases h2 with ⟨q,hq⟩
  apply hderiv
  rw[hq,derivative_mul,char2_derivative_sq,zero_mul,zero_add,
   eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow (by decide),zero_mul]
 omega
end PolyHelpers
theorem Ndom_ne_zero:Ndom≠0:=by
 obtain ⟨hMd,hμn,_⟩:=B6407ExteriorNative.locator_structure
 intro z
 have hz:Ndom.derivative=0:=by rw[z,derivative_zero]
 exact hμn (C_eq_zero.mp (hMd.symm.trans hz))
theorem rootMultiplicity_Ndom_node (i:I):
  (Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))=1:=by
 have hMn:Ndom.map ι≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr Ndom_ne_zero
 have hroot:(Ndom.map ι).IsRoot (ι (BinaryIRSProfile.domain i)):=by
  rw[IsRoot,eval_map_apply,B6407ExteriorNative.locator_root i,map_zero]
 have hderiv:(Ndom.map ι).derivative.eval (ι (BinaryIRSProfile.domain i))≠0:=by
  obtain ⟨hMd,hμn,_⟩:=B6407ExteriorNative.locator_structure
  rw[derivative_map,hMd,Polynomial.map_C,eval_C]
  exact fun z=> hμn (ι.injective (z.trans (map_zero ι).symm))
 exact rootMultiplicity_eq_one_of_deriv_ne_zero (Ndom.map ι) _ hMn hroot hderiv
theorem rootMultiplicity_Ndom_outside (x:L)
  (away: ∀ i:I,ι (BinaryIRSProfile.domain i)≠x):
  (Ndom.map ι).rootMultiplicity x=0:=
 Polynomial.rootMultiplicity_eq_zero (B6407ExteriorNative.map_locator_at x away)
theorem pow_dvd_map_comp_X_sq {p:K[X]} {x₀:K} {n:ℕ}
  (hdvd:(X-C (x₀^2))^n∣p):
  (X-C (ι x₀))^(2*n)∣(p.comp (X^2)).map ι:=by
 rcases hdvd with ⟨q,hq⟩
 have hcomp:p.comp (X^2)=(X-C x₀)^(2*n)*q.comp (X^2):=by
  rw[hq,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  have hsq:X^2-C (x₀^2)=(X-C x₀)^2:=by
   rw[CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_pow_char _ _ 2,map_pow]
  rw[hsq,← pow_mul]
 rw[hcomp,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
  Polynomial.map_C]
 exact dvd_mul_right _ _
theorem zero_middle_leading_eval_zero_of_k3 (D:KerD45Data) (mid:D.gj 1=0)
  (i:I) (hk:D.k i=3):
  (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
 set x:=BinaryIRSProfile.domain i
 set y:=D.y i
 have hbi:=(D.local_biMult_f0_f1 i).2 0 4 (by omega)
 change ((shiftBi x y D.f1).coeff 4).coeff 0=0 at hbi
 have hshift:shiftBi x y D.f1 =
   C ((D.gj 2).comp (C x+X))*X^4 +
   C ((D.gj 2*(C y)^4+D.gj 0).comp (C x+X)):=by
  have t:(C (C y)+X:BiPoly K)^4=(C (C y))^4+X^4:=char2_pow4_add _ _
  rw[native_zero_middle_slope D mid,shiftBi_add,shiftBi_mul,shiftBi_C,shiftBi_pow,
   shiftBi_X,t,shiftBi_C,mul_add]
  simp only[← map_pow,← map_mul,add_comp,mul_comp,C_comp]
  rw[map_add]
  ring
 rw[hshift,coeff_add,coeff_C_mul_X_pow,ite_eq_left rfl,coeff_C,
  ite_eq_right (by decide:(4:ℕ)≠0),add_zero] at hbi
 simpa [Polynomial.coeff_zero_eq_eval_zero,eval_comp] using hbi
theorem zero_middle_leading_eval_zero_of_exc (D:KerD45Data) (mid:D.gj 1=0)
  (i:I) (hexc:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0):
  (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
 have hc:=congrArg (fun p:K[X]=> p.coeff 4) hexc
 rw[native_zero_middle_slope D mid] at hc
 simpa [coeff_add,coeff_C_mul_X_pow,coeff_C] using hc
private theorem ord_sum_bound_poly {F:Type*} [Field F]
  (Res a C₀ L₀ B W:F[X]) (x:F) (ℓ b:ℕ)
  (hResNe:Res≠0) (hRes:Res=a*(a*L₀+C₀*B)^4+C₀*W^4)
  (hL:(X-C x)^ℓ∣L₀) (hB:(X-C x)^b∣B):
  min (5*a.rootMultiplicity x+4*ℓ)
   (min (a.rootMultiplicity x+4*C₀.rootMultiplicity x+4*b)
      (C₀.rootMultiplicity x+4*W.rootMultiplicity x)) ≤
   Res.rootMultiplicity x:=by
 set A₀:=a.rootMultiplicity x
 set C₀m:=C₀.rootMultiplicity x
 set m:=W.rootMultiplicity x
 have haD:(X-C x)^A₀∣a:=pow_rootMultiplicity_dvd a x
 have hCD:(X-C x)^C₀m∣C₀:=pow_rootMultiplicity_dvd C₀ x
 have hWD:(X-C x)^m∣W:=pow_rootMultiplicity_dvd W x
 have hAL:(X-C x)^(A₀+ℓ)∣a*L₀:=by rw[pow_add];exact mul_dvd_mul haD hL
 have hCB:(X-C x)^(C₀m+b)∣C₀*B:=by rw[pow_add];exact mul_dvd_mul hCD hB
 set t:=min (A₀+ℓ) (C₀m+b)
 have hSum:(X-C x)^t∣a*L₀+C₀*B:=
  dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans hAL)
   ((pow_dvd_pow _ (min_le_right _ _)).trans hCB)
 have hTerm1:(X-C x)^(A₀+4*t)∣a*(a*L₀+C₀*B)^4:=by
  rw[pow_add,mul_comm 4 t,pow_mul]
  exact mul_dvd_mul haD (pow_dvd_pow_of_dvd hSum 4)
 have hTerm2:(X-C x)^(C₀m+4*m)∣C₀*W^4:=by
  rw[pow_add,mul_comm 4 m,pow_mul]
  exact mul_dvd_mul hCD (pow_dvd_pow_of_dvd hWD 4)
 set bound:=min (5*A₀+4*ℓ) (min (A₀+4*C₀m+4*b) (C₀m+4*m))
 have hb1:bound≤A₀+4*t:=by dsimp[bound,t];omega
 have hb2:bound≤C₀m+4*m:=by dsimp[bound];omega
 have hResDvd:(X-C x)^bound∣Res:=by
  rw[hRes]
  exact dvd_add ((pow_dvd_pow _ hb1).trans hTerm1) ((pow_dvd_pow _ hb2).trans hTerm2)
 exact (Polynomial.le_rootMultiplicity_iff hResNe).mpr hResDvd
theorem ord_ResY_lower_bound {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (y:K) (x:L) (ℓ b:ℕ)
  (hL:(X-C x)^ℓ∣((D.A0sh y 0).comp (X^2)).map ι)
  (hB:(X-C x)^b∣((D.A0sh y 2).comp (X^2)).map ι):
  min (5*((D.gj 2).map ι).rootMultiplicity x+4*ℓ)
   (min (((D.gj 2).map ι).rootMultiplicity x +
      4*((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x+4*b)
      (((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x +
      4*((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x)) ≤
   (D.ResY.map ι).rootMultiplicity x:=by
 have hRes:=(zero_middle_resultant_identity S mid y).2.2.2.2.2
 have hResM:D.ResY.map ι =
   ((D.gj 2).map ι) *
    (((D.gj 2).map ι)*(((D.A0sh y 0).comp (X^2)).map ι) +
     ((D.gj 0+D.gj 2*C (y^4)).map ι)*(((D.A0sh y 2).comp (X^2)).map ι))^4 +
   ((D.gj 0+D.gj 2*C (y^4)).map ι)*((D.gj 2*D.gj 0).derivative.map ι)^4:=by
  have e:=congrArg (Polynomial.map ι) hRes
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow] using e
 exact ord_sum_bound_poly (D.ResY.map ι) ((D.gj 2).map ι)
  ((D.gj 0+D.gj 2*C (y^4)).map ι) (((D.A0sh y 0).comp (X^2)).map ι)
  (((D.A0sh y 2).comp (X^2)).map ι) ((D.gj 2*D.gj 0).derivative.map ι) x ℓ b
  ((Polynomial.map_ne_zero_iff ι.injective).mpr D.ResY_ne_zero) hResM hL hB
theorem arith_outside (A₀ C₀ m:ℕ) (hm_ge:A₀+C₀-1≤m)
  (hmod:m % 4=(2*A₀) % 4) (h1:A₀+C₀=1→m=0):
  A₀≤min (5*A₀) (min (A₀+4*C₀) (C₀+4*m)):=by
 by_cases hA:A₀=0
 ·subst hA;omega
 ·by_cases hA1:A₀=1
  ·subst hA1
   by_cases hC0:C₀=0
   ·subst hC0
    have:=h1 rfl
    omega
   ·omega
  ·omega
theorem arith_k0 (A₀ C₀ m:ℕ) (hm_ge:A₀+C₀-1≤m):
  A₀≤min (5*A₀) (min (A₀+4*C₀) (C₀+4*m))+1:=by
 omega
theorem arith_k1 (A₀ C₀ m:ℕ) (hC:1≤C₀) (hm_ge:A₀+C₀-1≤m)
  (hmod:m % 4=(2*A₀+2) % 4) (h1:A₀+C₀=1→m=0):
  A₀+4≤min (5*A₀+8) (min (A₀+4*C₀) (C₀+4*m)):=by
 by_cases hA:A₀=0
 ·subst hA
  by_cases hC1:C₀=1
  ·subst hC1
   have:=h1 rfl
   omega
  ·omega
 ·omega
theorem arith_k2 (A₀ C₀ m:ℕ) (hC:3≤C₀) (hm_ge:A₀+C₀-1≤m)
  (hmod:m % 4=(2*A₀+2) % 4):
  A₀+11≤min (5*A₀+16) (min (A₀+4*C₀) (C₀+4*m)):=by
 omega
theorem arith_k2_exc (A₀ C₀ m:ℕ) (hA:1≤A₀) (hC:3≤C₀)
  (hm_ge:A₀+C₀-1≤m) (hmod:m % 4=(2*A₀+2) % 4):
  A₀+12≤min (5*A₀+16) (min (A₀+4*C₀) (C₀+4*m)):=by
 omega
theorem arith_k3 (A₀ C₀ m:ℕ) (hA:1≤A₀) (hC:5≤C₀)
  (hm_ge:A₀+C₀-1≤m) (hmod:m % 4=(2*A₀+2) % 4):
  A₀+27≤min (5*A₀+24) (min (A₀+4*C₀+8) (C₀+4*m)):=by
 omega
theorem zero_middle_exterior_row {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (B:Finset L) (common: ∀ x∈B,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) ∧
   ((D.gj 2).map ι).eval x=0∧((D.gj 0).map ι).eval x=0):
  2097176+16*D.n3+nativeExceptional D+4*B.card ≤
   8*(D.W_F-5242874)+12*D.n0+7*D.n1:=by
 obtain ⟨μ,d,r,hμn,hdn,hrn,hWform⟩:=zero_middle_normal_form_derivative S mid R T normal
 have hWn:(D.gj 2*D.gj 0).derivative≠0:=(zero_middle_resultant_identity S mid 0).2.2.1
 have hmap_ne: ∀ p:K[X],p≠0→p.map ι≠0:=
  fun p hp=> (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hW_mod: ∀ x:L,
   ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x % 4 =
    (2*((D.gj 2).map ι).rootMultiplicity x+2*(Ndom.map ι).rootMultiplicity x) % 4:=by
  intro x
  have hM:=congrArg (Polynomial.map ι) hWform
  simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] at hM
  have hrm:=congrArg (fun p:L[X]=> p.rootMultiplicity x) hM
  have hLne:(D.gj 2*D.gj 0).derivative.map ι≠0:=hmap_ne _ hWn
  have hdne:(d.map ι)^4≠0:=pow_ne_zero 4 (hmap_ne d hdn)
  have hμL:ι μ≠0:=fun z=> hμn (ι.injective (z.trans (map_zero ι).symm))
  have hcne:C (ι μ)≠0:=C_ne_zero.mpr hμL
  have hane:((D.gj 2).map ι)^2≠0:=pow_ne_zero 2 (hmap_ne _ D.g2_ne_zero)
  have hMne:(Ndom.map ι)^2≠0:=pow_ne_zero 2 (hmap_ne Ndom Ndom_ne_zero)
  have hrne:(r.map ι)^4≠0:=pow_ne_zero 4 (hmap_ne r hrn)
  rw[rootMultiplicity_mul (mul_ne_zero hLne hdne),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hcne hane) hMne) hrne),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hcne hane) hMne),
   rootMultiplicity_mul (mul_ne_zero hcne hane),
   rootMultiplicity_pow_eq _ (hmap_ne d hdn),
   rootMultiplicity_pow_eq _ (hmap_ne _ D.g2_ne_zero),
   rootMultiplicity_pow_eq _ (hmap_ne Ndom Ndom_ne_zero),
   rootMultiplicity_pow_eq _ (hmap_ne r hrn),
   rootMultiplicity_C_ne_zero _ hμL,zero_add] at hrm
  omega
 have hW_deriv_prop: ∀ (y:K) (x:L),
   ((D.gj 2).map ι).rootMultiplicity x +
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x-1 ≤
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x ∧
   (((D.gj 2).map ι).rootMultiplicity x +
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x=1 →
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x=0):=by
  intro y x
  have hAC:=(zero_middle_resultant_identity S mid y).2.1
  have hCn:=(zero_middle_resultant_identity S mid y).2.2.2.1
  have hPne:(D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι≠0:=
   hmap_ne _ (mul_ne_zero D.g2_ne_zero hCn)
  have hPmul:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).rootMultiplicity x =
    ((D.gj 2).map ι).rootMultiplicity x+((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x:=by
   rw[Polynomial.map_mul,
    rootMultiplicity_mul (mul_ne_zero (hmap_ne _ D.g2_ne_zero) (hmap_ne _ hCn))]
  have hPd:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).derivative =
    (D.gj 2*D.gj 0).derivative.map ι:=by
   rw[derivative_map,hAC]
  refine ⟨?_, ?_⟩
  ·rw[← hPmul,← hPd]
   exact rootMultiplicity_derivative_ge _ x (hPd.symm ▸ hmap_ne _ hWn)
  ·intro h1
   rw[← hPd]
   exact rootMultiplicity_derivative_eq_zero_of_one _ x hPne (hPmul.trans h1)
 let node:I ↪ L:=⟨fun i=> ι (BinaryIRSProfile.domain i),
  fun _ _ e=> BinaryIRSProfile.domain.injective (ι.injective e)⟩
 let orig:Finset L:=(Finset.univ:Finset I).map node
 let ext:Finset L:=((D.gj 2).map ι).roots.toFinset \ orig
 let U:Finset L:=orig ∪ ext
 have hDisj:Disjoint orig ext:=Finset.disjoint_sdiff
 have hCover:((D.gj 2).map ι).roots.toFinset ⊆ U:=by
  intro x hx
  by_cases h:x∈orig
  ·exact Finset.mem_union_left _ h
  ·exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
 have sub:B ⊆ ext:=by
  intro x hx
  obtain ⟨away,ax,_⟩:=common x hx
  refine Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr
   ((mem_roots (hmap_ne _ D.g2_ne_zero)).mpr ax),?_⟩
  intro hin
  obtain ⟨i,_,eq⟩:=Finset.mem_map.mp hin
  exact away i eq
 have hExt: ∀ x∈ext,((D.gj 2).map ι).rootMultiplicity x+(if x∈B then 4 else 0) ≤
   (D.ResY.map ι).rootMultiplicity x:=by
  intro x hx
  have hAway: ∀ i:I,ι (BinaryIRSProfile.domain i)≠x:=by
   intro i hi
   exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have hmod:=hW_mod x
  rw[rootMultiplicity_Ndom_outside x hAway,mul_zero,add_zero] at hmod
  obtain ⟨hm_ge,h1⟩:=hW_deriv_prop 0 x
  have hord:=ord_ResY_lower_bound S mid 0 x 0 0 (by simp) (by simp)
  by_cases hb:x∈B
  ·rw[if_pos hb]
   obtain ⟨_,ax,cx⟩:=common x hb
   have apos:=(rootMultiplicity_pos (hmap_ne _ D.g2_ne_zero)).mpr ax
   have cp:0<((D.gj 0+D.gj 2*C ((0:K)^4)).map ι).rootMultiplicity x:=by
    apply (rootMultiplicity_pos (hmap_ne _ (zero_middle_resultant_identity S mid 0).2.2.2.1)).mpr
    simpa [Polynomial.IsRoot] using cx
   omega
  ·rw[if_neg hb,add_zero]
   exact (arith_outside _ _ _ hm_ge hmod h1).trans (by simpa using hord)
 let exc (i:I):Prop:=
  D.k i=2∧D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 let floor (i:I):ℕ:=
  if D.k i=0 then 0
  else if D.k i=1 then 4
  else if D.k i=2 then (if exc i then 12 else 11)
  else 27
 let bump (i:I):ℕ:=if D.k i=0 then 1 else 0
 have hNode: ∀ i:I,
   ((D.gj 2).map ι).rootMultiplicity (node i)+floor i ≤
    (D.ResY.map ι).rootMultiplicity (node i)+bump i:=by
  intro i
  have hmod:=hW_mod (node i)
  change ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity (node i) % 4 =
    (2*((D.gj 2).map ι).rootMultiplicity (node i) +
     2*(Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))) % 4 at hmod
  rw[rootMultiplicity_Ndom_node i,mul_one] at hmod
  obtain ⟨hm_ge,h1⟩:=hW_deriv_prop (D.y i) (node i)
  have hnode:node i=ι (BinaryIRSProfile.domain i):=rfl
  have hL:(X-C (node i))^(2*D.k i)∣((D.A0sh (D.y i) 0).comp (X^2)).map ι:=by
   rw[hnode]
   simpa only [Fin.val_zero,Nat.sub_zero] using
    pow_dvd_map_comp_X_sq (D.local_shifted_ords i 0).1
  have hB:(X-C (node i))^(2*(D.k i-2))∣((D.A0sh (D.y i) 2).comp (X^2)).map ι:=
   pow_dvd_map_comp_X_sq (D.local_shifted_ords i 2).1
  have hord:=ord_ResY_lower_bound S mid (D.y i) (node i) (2*D.k i) (2*(D.k i-2)) hL hB
  have hC_dvd:(X-C (node i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
   have hrec:=native_receiver_power D mid i
   have heq:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
    rw[← map_pow];ring
   rw[heq] at hrec
   have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
   rw[hnode]
   simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
  have hCne:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
   hmap_ne _ (zero_middle_resultant_identity S mid (D.y i)).2.2.2.1
  have hCge:2*D.k i-1≤((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (node i):=
   (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
  have hcap:=cap i
  have hcases:D.k i=0∨D.k i=1∨D.k i=2∨D.k i=3:=by omega
  rcases hcases with hk | hk | hk | hk
  ·simp only[floor,bump,hk, ↓reduceIte,add_zero]
   have ha:=arith_k0 _ _ _ hm_ge
   rw[hk] at hord
   omega
  ·simp only[floor,bump,hk,show (1:ℕ)≠0 by decide, ↓reduceIte,add_zero]
   rw[hk] at hord hCge
   have ha:=arith_k1 _ _ _ (by omega) hm_ge hmod h1
   omega
  ·simp only[floor,bump,hk,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,
    ↓reduceIte,add_zero]
   rw[hk] at hord hCge
   by_cases he:exc i
   ·simp only[he, ↓reduceIte]
    have hAz:((D.gj 2).map ι).IsRoot (node i):=by
     rw[IsRoot,hnode,eval_map_apply,zero_middle_leading_eval_zero_of_exc D mid i he.2,map_zero]
    have hAge:1≤((D.gj 2).map ι).rootMultiplicity (node i):=
     (rootMultiplicity_pos (hmap_ne _ D.g2_ne_zero)).mpr hAz
    have ha:=arith_k2_exc _ _ _ hAge (by omega) hm_ge hmod
    omega
   ·simp only[he, ↓reduceIte]
    have ha:=arith_k2 _ _ _ (by omega) hm_ge hmod
    omega
  ·simp only[floor,bump,hk,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,
    show (3:ℕ)≠2 by decide, ↓reduceIte,add_zero]
   rw[hk] at hord hCge
   have hAz:((D.gj 2).map ι).IsRoot (node i):=by
    rw[IsRoot,hnode,eval_map_apply,zero_middle_leading_eval_zero_of_k3 D mid i hk,map_zero]
   have hAge:1≤((D.gj 2).map ι).rootMultiplicity (node i):=
    (rootMultiplicity_pos (hmap_ne _ D.g2_ne_zero)).mpr hAz
   have ha:=arith_k3 _ _ _ hAge (by omega) hm_ge hmod
   omega
 have hOrigSum:
   (∑ x∈orig,((D.gj 2).map ι).rootMultiplicity x)+(∑ i:I,floor i) ≤
    (∑ x∈orig,(D.ResY.map ι).rootMultiplicity x)+(∑ i:I,bump i):=by
  simp only[orig,Finset.sum_map,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=> hNode i)
 have hExtSum:=Finset.sum_le_sum hExt
 rw[Finset.sum_add_distrib,← Finset.sum_filter,
   show ext.filter (fun x=> x∈B)=B from
    Finset.ext (fun x=> by simp only[Finset.mem_filter];exact ⟨And.right,fun h=> ⟨sub h,h⟩⟩),
   Finset.sum_const,smul_eq_mul] at hExtSum
 have hUSum:
   (∑ x∈U,((D.gj 2).map ι).rootMultiplicity x)+(∑ i:I,floor i)+4*B.card ≤
    (∑ x∈U,(D.ResY.map ι).rootMultiplicity x)+(∑ i:I,bump i):=by
  rw[Finset.sum_union hDisj,Finset.sum_union hDisj]
  omega
 have hAdeg:(∑ x∈U,((D.gj 2).map ι).rootMultiplicity x)=(D.gj 2).natDegree:=by
  rw[sum_multiplicities_eq_degree _ _ hCover,natDegree_map_eq_of_injective ι.injective]
 have hRdeg:(∑ x∈U,(D.ResY.map ι).rootMultiplicity x)≤D.ResY.natDegree:=by
  have h:=sum_multiplicities_le_degree (D.ResY.map ι) U
  rwa [natDegree_map_eq_of_injective ι.injective] at h
 have hResCol:=D.natDegree_ResY_le_col1
 have hBump:(∑ i:I,bump i)=D.n0:=by
  unfold bump KerD45Data.n0
  rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 have hFloor:(∑ i:I,floor i) =
   4*D.n1+11*D.n2+nativeExceptional D+27*D.n3:=by
  have hpt: ∀ i∈(Finset.univ:Finset I),floor i =
    (if D.k i=1 then 4 else 0)+(if D.k i=2 then 11 else 0) +
    (if exc i then 1 else 0)+(if 3≤D.k i then 27 else 0):=by
   intro i _
   have hcap:=cap i
   dsimp only[floor,exc]
   by_cases h0:D.k i=0
   ·simp[h0]
   ·by_cases h1:D.k i=1
    ·simp[h1]
    ·by_cases h2:D.k i=2
     ·by_cases hf:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
      ·simp[h2,hf]
      ·simp[h2,hf]
     ·have h3:D.k i=3:=by omega
      simp[h3]
  rw[Finset.sum_congr rfl hpt]
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one]
  unfold KerD45Data.n1 KerD45Data.n2 KerD45Data.n3 nativeExceptional
  dsimp only[exc]
  ring
 have hNsum:=D.n_sum_eq_N
 have hWlo:=D.hWF_lo
 change D.n0+D.n1+D.n2+D.n3=2097152 at hNsum
 change 5*1048575≤D.W_F+1 at hWlo
 change D.ResY.natDegree≤8*D.W_F-20*1048575+4+(D.gj 2).natDegree at hResCol
 rw[hAdeg,hBump,hFloor] at hUSum
 omega
theorem zero_middle_direct_row {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  2097176+16*D.n3+nativeExceptional D ≤
   8*(D.W_F-5242874)+12*D.n0+7*D.n1:=by
 simpa using zero_middle_exterior_row S mid cap R T normal ∅ (by simp)
end ProximityPrize.SubmissionBinaryLower.B6430ZeroMiddleDirect
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402ExceptionalSystem
open P64LineOrder BCHKSSubstitutionVanish
open B6407TotalDegree B6407MixedGradedShear
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R:Type*} [Fintype I] [DecidableEq I] [Fintype R]
private theorem counted_load {J:Type*} [Fintype J] [DecidableEq J]
  (base extra boost A W:ℕ) (pos:0< base) (ap:0< A)
  (R T Az:Finset J) (m b:J→ℕ)
  (hm: ∀ i,m i=base+(if i∈R then extra else 0)+(if i∈T then boost else 0))
  (hb: ∀ i,b i=if i∈R then extra else 0)
  (Wcap:W≤2*(base*A+extra*R.card+boost*T.card)-1)
  (many:A≤ Az.card) (forced:T⊆Az):
  W<∑ i,if i∈Az then 2*m i else 2*b i:=by
 have h (i:J):(if i∈Az then 2*m i else 2*b i) =
   ((if i∈Az then 2*base else 0)+(if i∈R then 2*extra else 0)+
    (if i∈T then 2*boost else 0)):=by
  by_cases fit:i∈Az
  ·simp only[ite_eq_left fit,hm]
   split_ifs<;>ring
  ·have absent:i∉T:=fun h=> fit (forced h)
   simp only[ite_eq_right fit,ite_eq_right absent,hb,add_zero,zero_add]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
 calc
  W≤2*(base*A+extra*R.card+boost*T.card)-1:=Wcap
  _<2*(base*A+extra*R.card+boost*T.card):=by
   apply Nat.sub_lt _ (by decide)
   positivity
  _≤2*(base*Az.card+extra*R.card+boost*T.card):=
   Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left base many) _) _)
  _=_:=by ring
theorem regular_capture_cleared {w W WF s q T H J:ℕ} (hw:1< w) (hs:1≤ s) (hH:H≤ T)
  (x:I↪K) (y:I→ K[X]) (hy: ∀ i,(y i).natDegree≤ q)
  (k m b:I→ℕ) (reg:R→ I) (br:R→ℕ)
  (marks: ∀ i,b i≠0 → ∃ r,reg r=i∧br r=b i)
  (R₀ T₀:Finset I) (base extra boost A:ℕ) (pos:0< base) (ap:0< A)
  (cover: ∀ i∈R₀,∃ r,reg r=i∧br r=extra)
  (hm: ∀ i,m i=base+(if i∈R₀ then extra else 0)+(if i∈T₀ then boost else 0))
  (hb: ∀ i,b i=if i∈R₀ then extra else 0)
  (Wcap:W≤2*(base*A+extra*R₀.card+boost*T₀.card)-1)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤ Fintype.card R*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   P64Caps.Weighted.weightedSupportDegree Q w+2*extra*R₀.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤ lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) ∧
   ∀ z∉E,∀ (P:K[X]) (Az:Finset I),P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) →
    A≤ Az.card→T₀⊆Az →
    triEval Q z P=0:=by
 let JB:=W/(w-1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty→ I) br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) hae
 have deg:=resultant_ordinate_cap F (source q T u) s J (fdeg 0) quartic.le td
 obtain ⟨Q',E,qn,qd,ec,zd,wt,ordQ,cap⟩:=cleared_from_solution hw hs x y reg (Empty.elim:Empty→ I)
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
 refine ⟨Q',E,qn,qd,ec,zd,wt,ordQ,?_⟩
 intro z hz P Az pd root fit many forced
 have load:=counted_load base extra boost A W pos ap R₀ T₀ Az m b hm hb Wcap many forced
 exact cap z hz P Az pd root fit load
end ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
section
/-!
# 64.44 quartic gates
The first certificate gives a coarse bound on t and p. The second uses
a regular-site miss budget for the middle range. The derivative includes a separate credit for triple sites.
The last certificate restricts t+2p to 496600.
The short-window certificate keeps the double cost of zero-order sites.
Adapted from the public 64.36 proof.
-/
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
/-! ### P64 allowance check at 64.44 (`A = 1478101`) -/
def A6430:ℕ:=1477060
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end
namespace ProximityPrize.SubmissionBinaryLower.B6445Small
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option maxHeartbeats 1500000
end ProximityPrize.SubmissionBinaryLower.B6445Small
end
end UnitGroupOfExteriorGraphCapture6411

section UnitGroupOfGateMiddle41
set_option autoImplicit false
section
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem g1_src_early:
  affineMoments 1048575 1154 13019 1155 =
   ![667590,513599240,0,538547066283380,466247122634836235,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g1_src_full:
  affineMoments 1048575 1154 13019 13019 =
   ![14364578,97577307668,0,102317117231434168,890183522046911600183,0,0,0]:=by
 apply extendPairReceipt 1048575 1154 13019 1155 5932 0 1154 0 1155 0 0 (by decide) _ _ g1_src_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g1_src_moments:
  moments 1048575 1154 13019 =
   (14364578,97577307668,102317117231434168,890183522046911600183):=by
 rw[moments_eq_affineMoments,g1_src_full];rfl
private theorem g1_cof_early:
  affineMoments 1048575 1153 13014 1154 =
   ![666435,512266370,0,537149452789565,464634276662973725,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g1_cof_full:
  affineMoments 1048575 1153 13014 13014 =
   ![14346945,97418161920,0,102150240995735445,888388297144227308685,0,0,0]:=by
 apply extendPairReceipt 1048575 1153 13014 1154 5930 0 1153 0 1154 0 0 (by decide) _ _ g1_cof_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g1_cof_moments:
  moments 1048575 1153 13014 =
   (14346945,97418161920,102150240995735445,888388297144227308685):=by
 rw[moments_eq_affineMoments,g1_cof_full];rfl
private theorem g1_loc_4621_910:
  rankKerD 4621 1154=21834650529∧localMoment 4621 1154=76023835468735:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g1_loc_4621_909:
  rankKerD 4621 1153=21817959620∧localMoment 4621 1153=75957791221237:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g1_loc_4620_909:
  rankKerD 4620 1153=21807964254∧localMoment 4620 1153=75908538366816:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g1_loc_4619_909:
  rankKerD 4619 1153=21797971195∧localMoment 4619 1153=75859306829075:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g1_loc_4000_910:
  rankKerD 5917 1154=36739739817∧localMoment 5917 1154=159521413219663:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g1_loc_3997_909:
  rankKerD 5914 1153=36671937155∧localMoment 5914 1153=159140855118280:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment
def gate1Weight (n₃:ℕ):ℕ:=2*(4621*A6430+1296*n₃)-1
noncomputable def gate1Depth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4621+if i∈three f then 1296 else 0
def gate1LocalCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 1154:ℤ)*(T+1)-q*localMoment m 1154 -
  ((rankKerD (m-k) 1153:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 1153)
def gate1GroupedCost (q T H:ℕ) (n₀ n₁ n₃:ℤ):ℤ:=
 let c:=gate1LocalCost q T H 4621 2
 2097152*c+n₀*(gate1LocalCost q T H 4621 0-c) +
  n₁*(gate1LocalCost q T H 4621 1-c)+n₃*(gate1LocalCost q T H 5917 3-c)
def gate1ExactMargin (q:ℕ) (W WF:ℤ) (H:ℕ) (n₀ n₁ n₃:ℤ):ℤ:=
 let T:=1476303353*q
 ((W+1)*(((T:ℤ)+1)*14364578-q*97577307668) -
  (((T:ℤ)+1)*102317117231434168-q*890183522046911600183)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*14346945-q*97418161920) -
  (((T:ℤ)-H+1)*102150240995735445-q*888388297144227308685)) -
 2*gate1GroupedCost q T H n₀ n₁ n₃
def gate1EncodedMargin (q:ℕ) (upper:Bool) (t n₀ n₁ n₃:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -7076742717876707167338+21180345604991610*t+59017760768570576*n₀+29505474573764290*n₁ -24420872424455050*n₃
  else
   -7076650435329258200358+21180345002419920*t+59017759089542876*n₀+29505473734347334*n₁ -24420559971775210*n₃
 else
  if upper=false then
   -14153485430959992468562+42360691195636275*t+118035521497164302*n₀+59010949127542462*n₁ -48841744832368180*n₃
  else
   -14153300865865094534602+42360689990492895*t+118035518139108902*n₀+59010947448708550*n₁ -48841119927008500*n₃
theorem gate1_exact_endpoint (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t n₀ n₁ n₃:ℤ):
  gate1ExactMargin q (9242*A6430-1+2592*n₃) (t+5242874)
   ((if upper then 42 else 0)*q) n₀ n₁ n₃ =
  gate1EncodedMargin q upper t n₀ n₁ n₃:=by
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[gate1ExactMargin,gate1EncodedMargin,gate1GroupedCost,gate1LocalCost,A6430,
   g1_loc_4621_910.1,g1_loc_4621_910.2,g1_loc_4621_909.1,g1_loc_4621_909.2,
   g1_loc_4620_909.1,g1_loc_4620_909.2,g1_loc_4619_909.1,g1_loc_4619_909.2,
   g1_loc_4000_910.1,g1_loc_4000_910.2,g1_loc_3997_909.1,g1_loc_3997_909.2] <;>
  ring
private theorem gate1_endpoint_positive (q:ℕ) (W WF:ℤ) (H:ℕ) (n₀ n₁ n₃:ℤ)
  (hp:0<q) (hi:H≤42*q)
  (p0:0<gate1ExactMargin q W WF 0 n₀ n₁ n₃)
  (p1:0<gate1ExactMargin q W WF (42*q) n₀ n₁ n₃):
  0<gate1ExactMargin q W WF H n₀ n₁ n₃:=by
 have eq:(42*(q:ℤ))*gate1ExactMargin q W WF H n₀ n₁ n₃ =
   ((42*(q:ℤ))-H)*gate1ExactMargin q W WF 0 n₀ n₁ n₃ +
   (H:ℤ)*gate1ExactMargin q W WF (42*q) n₀ n₁ n₃:=by
  unfold gate1ExactMargin gate1GroupedCost gate1LocalCost
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*gate1ExactMargin q W WF H n₀ n₁ n₃≤0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0≤(H:ℤ):=Int.natCast_nonneg H
 have h2:0≤42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)∨0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def Gate1Pass (q:ℕ) (t n₀ n₁ n₃:ℤ):Prop:=
 0<gate1EncodedMargin q false t n₀ n₁ n₃ ∧
 0<gate1EncodedMargin q true t n₀ n₁ n₃
theorem gate1_failure_bounds (q:ℕ) (hq:q=1∨q=2)
  (t n₀ n₁ n₃:ℕ) (hv:n₃≤90698) (vn:n₃≤t)
  (hfail: ¬Gate1Pass q t n₀ n₁ n₃):
  t+5242874≤5684000∧n₀+n₁≤265000:=by
 have hbase:1000*t+1392*(n₀+n₁)≤334120000+1153*n₃:=by
  unfold Gate1Pass at hfail
  push Not at hfail
  by_cases h0:0<gate1EncodedMargin q false t n₀ n₁ n₃
  ·have h1:=hfail h0
   rcases hq with rfl | rfl<;>unfold gate1EncodedMargin at h1<;>omega
  ·have h1:gate1EncodedMargin q false t n₀ n₁ n₃≤0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold gate1EncodedMargin at h1<;>omega
 omega
def Gate1Certificate (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ Q:BiPoly (Polynomial K),Q≠0∧Q.natDegree≤17634 ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤1476351821*q) ∧
  weightedSupportDegree Q wY≤19452334419 ∧
  (∀ z∈S,BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4621:ℤ)*((Az z).card-(A6430:ℤ))≤102129000)
private theorem gate1_cost_grouped {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,gate1LocalCost q T H (gate1Depth f i) (f.k i)) =
   gate1GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3):=by
 let c:=gate1LocalCost q T H 4621 2
 have term (i:I):
   gate1LocalCost q T H (gate1Depth f i) (f.k i) =
   c+(if f.k i=0 then gate1LocalCost q T H 4621 0-c else 0) +
    (if f.k i=1 then gate1LocalCost q T H 4621 1-c else 0) +
    (if f.k i=3 then gate1LocalCost q T H 5917 3-c else 0):=by
  have hk:=kcap i
  interval_cases h:f.k i<;>simp[gate1Depth,three,h,c]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,gate1GroupedCost,c]
 rfl
private theorem gate1_src_linear_eq (W q T:ℕ) (h:1048575*13018≤W) (r:q*13018≤T+1):
  (linearDimension 1048575 W 1154 q T 13018 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*14364578-q*97577307668) -
    (((T:ℤ)+1)*102317117231434168-q*890183522046911600183):=by
 have ss:=dimension_eq_moments 1048575 W 1154 q T 13018 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[g1_src_moments] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem gate1_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤W) (hT:H≤T)
  (h:1048575*13013≤W-WF) (r:q*13013≤T-H+1):
  (linearDimension 1048575 (W-WF) 1153 q (T-H) 13013 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*14346945-q*97418161920) -
    (((T:ℤ)-H+1)*102150240995735445-q*888388297144227308685):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 1153 q (T-H) 13013 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[g1_cof_moments] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem gate1_rooms_aux (wf n₃:ℕ) (hwf:wf≤5872020):
  1048575*13018≤2*(4621*1477060+1296*n₃)-1 ∧
  1048575*13013≤2*(4621*1477060+1296*n₃)-1-wf ∧
  wf≤2*(4621*1477060+1296*n₃)-1:=by
 omega
theorem gate1_either_cert_or_bounds {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5872020)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (vCap:(three f).card≤90698) (vn:count f.k 3≤f.WF-5242874)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY)
  (van: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A6430≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)≤88500):
  Gate1Certificate u₀ u₁ q S P Az ∨
   (f.WF≤5684000∧count f.k 0+count f.k 1≤265000):=by
 have h3eq:(three f).card=count f.k 3:=rfl
 by_cases hpass:Gate1Pass q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
 ·left
  let H:=mixed q f.F
  let T:=1476303353*q
  let W:=gate1Weight (three f).card
  have hWint:(W:ℤ)=9242*A6430-1+2592*((count f.k 3:ℕ):ℤ):=by
   dsimp only[W,gate1Weight,A6430]
   rw[h3eq]
   omega
  have hWFint:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<gate1ExactMargin q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3):=by
   have he:=gate1_exact_endpoint q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
   rw[ite_eq_right Bool.false_ne_true,zero_mul,← hWint,hWFint] at he
   exact he.symm ▸ hpass.1
  have hp1:0<gate1ExactMargin q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3):=by
   have he:=gate1_exact_endpoint q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
   rw[ite_eq_left rfl,← hWint,hWFint] at he
   exact he.symm ▸ hpass.2
  have hpos:0<gate1ExactMargin q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3):=
   gate1_endpoint_positive q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3)
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
  obtain ⟨hsr,hcr,hWle⟩:=gate1_rooms_aux f.WF (three f).card wfHi
  have hrt:q*13018≤T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*13013≤T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    gate1LocalCost q T H (gate1Depth f i) (f.k i) =
     (Fintype.card (Seeds (gate1Depth f i) 1154 q T):ℤ) -
      Fintype.card (Seeds (gate1Depth f i-f.k i) 1153 q (T-H)):=by
   have hd:gate1Depth f i≤5917:=by unfold gate1Depth;split_ifs<;>omega
   have hr1:q*(1154+2*gate1Depth f i)≤T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(1153+2*(gate1Depth f i-f.k i))≤T-H+1:=by
    have:=Nat.sub_le (gate1Depth f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=seeds_exact (gate1Depth f i) 1154 q T hr1
   have b:=seeds_exact (gate1Depth f i-f.k i) 1153 q (T-H) hr2
   unfold gate1LocalCost
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(linearDimension_bounds wY W 1154 q T 13018 (by decide) hsr).1
  have hhigh:=(linearDimension_bounds wY (W-f.WF) 1153 q (T-H) 13013 (by decide) hcr).2
  have hse:=gate1_src_linear_eq W q T hsr hrt
  have hce:=gate1_cof_linear_eq W f.WF q T H hWle hT hcr hrc
  have hsurp:
    (∑ i,Fintype.card (Seeds (gate1Depth f i) 1154 q T)) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 1153 q (T-H) 13013) <
    Fintype.card (TotalSlots wY W 1154 q T 13018) +
     ∑ i,Fintype.card (Seeds (gate1Depth f i-f.k i) 1153 q (T-H)):=by
   rw[f.fw]
   have hlin:(linearDimension wY (W-f.WF) 1153 q (T-H) 13013 2:ℤ) +
     2*(∑ i,gate1LocalCost q T H (gate1Depth f i) (f.k i)) <
     (linearDimension wY W 1154 q T 13018 1:ℤ):=by
    rw[gate1_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 1153 q (T-H) 13013 2:ℤ)+_ <
     (linearDimension 1048575 W 1154 q T 13018 1:ℤ)
    rw[hse,hce]
    unfold gate1ExactMargin at hpos
    dsimp only[T,H,W] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=regular_capture_cleared
   (R:=Fin 0) (w:=wY) (W:=W) (WF:=f.WF) (s:=1154) (q:=q) (T:=T) (H:=H) (J:=13018)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate1Depth f) (fun _=> 0)
   Fin.elim0 (fun _=> 0) (fun _ h=> (h rfl).elim) ∅ (three f) 4621 0 1296 A6430
   (by decide) (by decide) (fun _ h=> (Finset.notMem_empty _ h).elim)
   (fun i=> by simp[gate1Depth]) (fun i=> by simp) (by simp[W,gate1Weight])
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> r.elim0) (fun r=> r.elim0)
   (by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using hsurp)
  simp only[Fintype.card_fin,zero_mul] at exc
  have hemp:E = ∅ :=Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have hwt:weightedSupportDegree Q wY≤W+1154*(f.WF-(wY-1)):=by simpa using wt
  have hWmax:weightedSupportDegree Q wY≤19452334419:=by
   have:W+1154*(f.WF-(wY-1))≤19452334419:=by
    dsimp only[W,gate1Weight,A6430]
    change 2*(4621*1477060+1296*(three f).card)-1+1154*(f.WF-1048574)≤_
    omega
   exact hwt.trans this
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤1476351821*q:=by
   intro j a
   have:=zcap j a
   have:T+1154*H≤1476351821*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hRoot: ∀ z∈S,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=fun z hz=>
   roots z (by simp[hemp]) (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[eval_linePow];exact agree z hz i) (many z hz) (forced z hz)
  have hDef: ∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4621:ℤ)*((Az z).card-(A6430:ℤ))≤102129000:=by
   intro z hz
   have hsite (i:I):
     (9242:ℤ)+(if i∈three f then (2592:ℤ) else 0) +
      (1154:ℤ)*B6402ResidualGap.charge (f.k i) ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:resultantOrder (gate1Depth f i) (f.k i) 1154 ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
     simpa using ord i
    have hk:=kcap i
    unfold resultantOrder gate1Depth at o
    unfold B6402ResidualGap.charge
    rw[min_eq_left hk]
    by_cases hi:i∈three f<;>simp only[hi,ite_true,ite_false,add_zero] at o ⊢ <;>
     interval_cases h:f.k i<;>simp at o ⊢<;>omega
   have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at hsumL
   simp only[nsmul_eq_mul] at hsumL
   have hcg:=charge_gap_identity f kcap (Az z)
   have hgg:=gap z hz
   rw[← hcg] at hgg
   have hfl:wY-1≤f.WF:=f.lower
   have hintW:(weightedSupportDegree Q wY:ℤ) ≤
     (9242*A6430-1+2592*((three f).card:ℤ))+1154*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr hwt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,← h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    exact this
   push_cast at hsumL ⊢
   linarith only[hsumL,hintW,hgg]
  exact ⟨Q,qn,qd.trans (by decide),hSeed,hWmax,hRoot,hDef⟩
 ·right
  have result:=gate1_failure_bounds q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) vCap vn hpass
  omega
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end
section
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
namespace Regular41
private theorem g2_src_early:
  affineMoments 1048575 2482 29405 2483 =
   ![3083886,5102803368,0,5350669490198916,9961608923377831863,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_full:
  affineMoments 1048575 2482 29405 29405 =
   ![69917751,1070668536726,0,1122676175421942402,22056857697367980065778,0,0,0]:=by
 apply extendPairReceipt 1048575 2482 29405 2483 13461 0 2482 0 2483 0 0 (by decide) _ _ g2_src_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_moments:
  moments 1048575 2482 29405 =
   (69917751,1070668536726,1122676175421942402,22056857697367980065778):=by
 rw[moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_early:
  affineMoments 1048575 2481 29400 2482 =
   ![3081403,5096640562,0,5344207328978869,9945569839229675209,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_full:
  affineMoments 1048575 2481 29400 29400 =
   ![69878420,1069874496780,0,1121843565067764520,22036729742135930348260,0,0,0]:=by
 apply extendPairReceipt 1048575 2481 29400 2482 13459 0 2481 0 2482 0 0 (by decide) _ _ g2_cof_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_moments:
  moments 1048575 2481 29400 =
   (69878420,1069874496780,1121843565067764520,22036729742135930348260):=by
 rw[moments_eq_affineMoments,g2_cof_full];rfl
private theorem g2_loc_4192_1550:
  rankKerD 10198 2482=229327512952∧localMoment 10198 2482=1756877691203084:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_4192_1549:
  rankKerD 10198 2481=229245736065∧localMoment 10198 2481=1756168064735492:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3596_1550:
  rankKerD 10196 2482=229232414583∧localMoment 10196 2482=1755845175466908:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3595_1549:
  rankKerD 10195 2481=229103149695∧localMoment 10195 2481=1754620066824735:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3060_1550:
  rankKerD 10425 2482=240250225631∧localMoment 10425 2482=1876719643306495:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3058_1549:
  rankKerD 10423 2481=240067014765∧localMoment 10423 2481=1874883178759067:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3000_1550:
  rankKerD 10194 2482=229137336074∧localMoment 10194 2482=1754813064715852:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_2998_1549:
  rankKerD 10192 2481=228960607992∧localMoment 10192 2481=1753072979674108:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3850_1550:
  rankKerD 13452 2482=410354706395∧localMoment 13452 2482=4030262440674556:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3847_1549:
  rankKerD 13449 2481=410013010406∧localMoment 13449 2481=4025943379093789:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def gate2Weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 20388*A6430+462*(regular f).card+2*236880+6520*(three f).card -
  2*(f.WF-5242874)-1
noncomputable def gate2Depth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 10198
 else if f.k i=1 then 10196
 else if f.k i=2 then (if i∈regular f then 10425 else 10194)
 else 13452
noncomputable def gate2Miss {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 231 else 0
def gate2LocalCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2482:ℤ)*(T+1)-q*localMoment m 2482 -
  ((rankKerD (m-k) 2481:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2481)
def gate2GroupedCost (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*gate2LocalCost q T H 10198 0 +
 (n₁:ℤ)*gate2LocalCost q T H 10196 1 +
 (nₑ:ℤ)*gate2LocalCost q T H 10194 2 +
 (nᵣ:ℤ)*gate2LocalCost q T H 10425 2 +
 (n₃:ℤ)*gate2LocalCost q T H 13452 3
def gate2ExactMargin (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=688727919*q
 ((W+1)*(((T:ℤ)+1)*69917751-q*1070668536726) -
  (((T:ℤ)+1)*1122676175421942402-q*22056857697367980065778)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*69878420-q*1069874496780) -
  (((T:ℤ)-H+1)*1121843565067764520-q*22036729742135930348260)) -
 2*(gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 10425 2482 231 29404:ℤ)*((T:ℤ)+2482*H+1))
def gate2EncodedMargin (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -15880280398051743956254+48071973857426472*t+130789191238024180*n₀+65377597894997502*n₁ -50619759013342670*n₃+174087443684*nₑ
  else
   -15879614347875144105526+48071965052745552*t+130789286931495676*n₀+65377705565724078*n₁ -50615712264383018*n₃+293731673312*nₑ
 else
  if upper=false then
   -31760560773049652426598+96143947645053186*t+261578382286145970*n₀+130755195695068616*n₁ -101239517953187646*n₃+348174887368*nₑ
  else
   -31759228672696452725142+96143930035691346*t+261578573673088962*n₀+130755411036521768*n₁ -101231424455268342*n₃+587463346624*nₑ
theorem gate2_exact_endpoint (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  gate2ExactMargin q (20388*A6430-1+462*(nᵣ:ℤ)+2*(236880-t)+6520*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  gate2EncodedMargin q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[gate2ExactMargin,gate2EncodedMargin,gate2GroupedCost,gate2LocalCost,feeRows,A6430,
   g2_loc_4192_1550.1,g2_loc_4192_1550.2,g2_loc_4192_1549.1,g2_loc_4192_1549.2,
   g2_loc_3596_1550.1,g2_loc_3596_1550.2,g2_loc_3595_1549.1,g2_loc_3595_1549.2,
   g2_loc_3060_1550.1,g2_loc_3060_1550.2,g2_loc_3058_1549.1,g2_loc_3058_1549.2,
   g2_loc_3000_1550.1,g2_loc_3000_1550.2,g2_loc_2998_1549.1,g2_loc_2998_1549.2,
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
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃≤t) (hv:n₃≤90698) (hfail: ¬Gate2Pass q t n₀ n₁ n₃ nₑ):
  1000*t+1360*(n₀+n₁)≤330350000+1053*n₃:=by
 have result:1000*t+1360*(n₀+n₁)≤330350000+1053*n₃:=by
  unfold Gate2Pass at hfail
  push Not at hfail
  by_cases h0:0<gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
  ·have h1:=hfail h0
   rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
  ·have h1:gate2EncodedMargin q false t n₀ n₁ n₃ nₑ≤0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
 exact result
def Gate2Certificate (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤39332 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤688832163*q) ∧
  weightedSupportDegree Q wY≤42210369079 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(10197:ℤ)*((Az z).card-(A6430:ℤ))≤219480000)
private theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*29404≤W) (r:q*29404≤T+1):
  (linearDimension 1048575 W 2482 q T 29404 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*69917751-q*1070668536726) -
    (((T:ℤ)+1)*1122676175421942402-q*22056857697367980065778):=by
 have ss:=dimension_eq_moments 1048575 W 2482 q T 29404 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[g2_src_moments] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤W) (hT:H≤T)
  (h:1048575*29399≤W-WF) (r:q*29399≤T-H+1):
  (linearDimension 1048575 (W-WF) 2481 q (T-H) 29399 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*69878420-q*1069874496780) -
    (((T:ℤ)-H+1)*1121843565067764520-q*22036729742135930348260):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 2481 q (T-H) 29399 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[g2_cof_moments] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem generic_regular_capture_cleared_6430
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1≤s) (hH:H≤T)
  (x:I' ↪ K') (y:I'→K'[X]) (hy: ∀ i,(y i).natDegree≤q)
  (k m b:I'→ℕ) (reg:R'→I') (br:R'→ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i∧br r=extra)
  (marks: ∀ i,b i≠0 → ∃ r,reg r=i∧br r=b i)
  (fc:KerDIdx w WF 1→K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤WF) (hwf:w-1≤WF)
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
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0∧Q.natDegree≤J+4*s ∧
   E.card≤Fintype.card R'*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧
   weightedSupportDegree Q w+2*extra*R₀.card≤W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) ∧
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree≤w→evalContact (evalZContact F z) P=0 →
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
   (if i∈s0 then gate2LocalCost q T H 10198 0 else 0) +
   (if i∈s1 then gate2LocalCost q T H 10196 1 else 0) +
   (if i∈s2e then gate2LocalCost q T H 10194 2 else 0) +
   (if i∈s2r then gate2LocalCost q T H 10425 2 else 0) +
   (if i∈s3 then gate2LocalCost q T H 13452 3 else 0):=by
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
  (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5684000)
  (Az:Finset I) (many:A6430≤Az.card) (forced:three f ⊆ Az)
  (gapLo:0≤G_val f.WF f.k Az):
  gate2Weight f < ∑ i:I,if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:ℕ):ℤ) =
    (if i∈regular f then (462:ℤ) else 0) +
    (if i∈three f then (6516:ℤ) else 0) +
    (if i∈Az then (20388:ℤ)+(if f.k i=0 then 8 else 0)+(if f.k i=1 then 4 else 0) else 0):=by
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
   462*((regular f).card:ℤ)+6516*((three f).card:ℤ)+20388*(Az.card:ℤ) +
   8*((Az.filter fun i=> f.k i=0).card:ℤ) +
   4*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have ha3:(Az.filter fun i=> 3≤f.k i).card=(three f).card:=by
  have heq:(Az.filter fun i=> 3≤f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=kcap i
   constructor
   ·intro h;omega
   ·intro h;exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[heq]
 have hapart:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
   (Az.filter fun i=> f.k i=2).card+(Az.filter fun i=> 3≤f.k i).card=Az.card:=by
  have hp: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3≤f.k i then 1 else 0)=1:=by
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
   20388*A6430-1+462*((regular f).card:ℤ) +
    2*(236880-((f.WF-5242874:ℕ):ℤ))+6520*((three f).card:ℤ):=by
  unfold gate2Weight A6430
  omega
 apply Int.ofNat_lt.mp
 rw[hsum,hW]
 rw[hG] at gapLo
 change (A6430:ℕ)≤Az.card at many
 have hA:(1477060:ℤ)≤(Az.card:ℤ):=by exact_mod_cast many
 have hpartZ:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[← ha3];exact_mod_cast hapart
 have hA6430:(A6430:ℤ)=1477060:=rfl
 rw[hA6430]
 have hwfZ:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[hwfZ]
 linarith only[gapLo,hA,hpartZ]
private theorem gate2_rooms_aux (wf nr n₃:ℕ) (hwfLo:5242874≤wf) (hwfHi:wf≤5684000)
  (hnr:2097152-265000-272093≤nr):
  let W:=20388*1477060+462*nr+2*236880+6520*n₃-2*(wf-5242874)-1
  1048575*29404≤W∧1048575*29399≤W-wf∧wf≤W:=by
 dsimp only;omega
private theorem gate2_wmax_aux (wf nr n₃ Wq:ℕ) (hwfLo:5242874≤wf) (hwfHi:wf≤5684000)
  (hn₃:n₃≤90698)
  (hwt:Wq+462*nr ≤
   (20388*1477060+462*nr+2*236880+6520*n₃-2*(wf-5242874)-1) +
    2482*(wf-1048574)):
  Wq≤42210369079:=by
 omega
theorem gate2_either_cert_or_plane {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5684000)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (h3:count f.k 3≤f.WF-5242874)
  (pCap:count f.k 0+count f.k 1≤265000)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤272093)
  (vCap:(three f).card≤90698)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY)
  (van: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A6430≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0≤G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)≤88500):
  Gate2Certificate u₀ u₁ q S P Az ∨
   (1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)≤330350000+1053*count f.k 3):=by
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
  let T:=688727919*q
  let W:=gate2Weight f
  have hWint:(W:ℤ) =
    20388*A6430-1+462*((regular f).card:ℤ) +
    2*(236880-((f.WF-5242874:ℕ):ℤ))+6520*(count f.k 3:ℤ):=by
   dsimp only[W,gate2Weight,A6430]
   rw[h3eq]
   omega
  have hWFint:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<gate2ExactMargin q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=gate2_exact_endpoint q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_right Bool.false_ne_true,zero_mul,← hWint,hWFint] at he
   exact he.symm ▸ hpass.1
  have hp1:0<gate2ExactMargin q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=gate2_exact_endpoint q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_left rfl,← hWint,hWFint] at he
   exact he.symm ▸ hpass.2
  have hpos:0<gate2ExactMargin q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=
   gate2_endpoint_positive q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':exc2.card+3*count f.k 3≤272093:=by rw[← h3eq];exact evCap
  have hRegLo:2097152-265000-272093≤(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=gate2_rooms_aux f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*29404≤T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*29399≤T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    gate2LocalCost q T H (gate2Depth f i) (f.k i) =
     (Fintype.card (Seeds (gate2Depth f i) 2482 q T):ℤ) -
      Fintype.card (Seeds (gate2Depth f i-f.k i) 2481 q (T-H)):=by
   have hd:gate2Depth f i≤13452:=by unfold gate2Depth;split_ifs<;>omega
   have hr1:q*(2482+2*gate2Depth f i)≤T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(2481+2*(gate2Depth f i-f.k i))≤T-H+1:=by
    have:=Nat.sub_le (gate2Depth f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=seeds_exact (gate2Depth f i) 2482 q T hr1
   have b:=seeds_exact (gate2Depth f i-f.k i) 2481 q (T-H) hr2
   unfold gate2LocalCost
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(linearDimension_bounds wY W 2482 q T 29404 (by decide) hsr).1
  have hhigh:=(linearDimension_bounds wY (W-f.WF) 2481 q (T-H) 29399 (by decide) hcr).2
  have hse:=gate2_src_linear_eq W q T hsr hrt
  have hce:=gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):gate2Depth f r.val=10425:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[gate2Depth,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 2482 231 29404 (T+2482*H))) =
     (regular f).card*(feeRows 10425 2482 231 29404*(T+2482*H+1)):=by
   exact fixed_tests_sum48 10425 2482 231 29404 (T+2482*H) (by decide)
    (by decide) _ (fun r:R=> gate2Depth f r.val) hRcard hRdepth
  have hsurp:
    (∑ i,Fintype.card (Seeds (gate2Depth f i) 2482 q T)) +
     (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 2482 231 29404 (T+2482*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 2481 q (T-H) 29399) <
    Fintype.card (TotalSlots wY W 2482 q T 29404) +
     ∑ i,Fintype.card (Seeds (gate2Depth f i-f.k i) 2481 q (T-H)):=by
   rw[f.fw,hTestsSum]
   have hlin:(linearDimension wY (W-f.WF) 2481 q (T-H) 29399 2:ℤ) +
     2*((∑ i,gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 10425 2482 231 29404:ℤ)*((T:ℤ)+2482*H+1)) <
     (linearDimension wY W 2482 q T 29404 1:ℤ):=by
    rw[gate2_local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 2481 q (T-H) 29399 2:ℤ)+_ <
     (linearDimension 1048575 W 2482 q T 29404 1:ℤ)
    rw[hse,hce]
    unfold gate2ExactMargin at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 10425 2482 231 29404*(T+2482*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 10425 2482 231 29404:ℤ)*((T:ℤ)+2482*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=generic_regular_capture_cleared_6430
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2482) (q:=q) (T:=T) (H:=H) (J:=29404)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
   (Subtype.val:R→I) (fun _=> 231) (regular f) 231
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
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤688832163*q:=by
   intro j a
   have:T+2482*H≤688832163*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:weightedSupportDegree Q wY≤42210369079:=by
   have h1:weightedSupportDegree Q wY+462*(regular f).card ≤
     W+2482*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact gate2_wmax_aux f.WF (regular f).card (three f).card (weightedSupportDegree Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[eval_linePow];exact agree z hz i)
    (gate2_load f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(10197:ℤ)*((Az z).card-(A6430:ℤ))≤219480000:=by
   intro z hz
   have hsite (i:I):
     (20394:ℤ)+2480*B6402ResidualGap.charge (f.k i) +
      (if i∈three f then (6520:ℤ) else 0) ≤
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
   have hfl:wY-1≤f.WF:=f.lower
   have hintW:(weightedSupportDegree Q wY:ℤ)+462*((regular f).card:ℤ) ≤
     (20388*A6430-1+462*((regular f).card:ℤ) +
      2*(236880-((f.WF-5242874:ℕ):ℤ))+6520*((three f).card:ℤ)) +
     2482*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,← h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at hsumL ⊢
   change _≤(219480000:ℤ)
   dsimp only[A6430] at hintW ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact gate2_failure_bounds q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass
end Regular41
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end
end UnitGroupOfGateMiddle41

section UnitBetaKernelZeroMiddleProfile
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback
open scoped Classical
noncomputable def tax (D:KerD45Data):ℕ:=(denominator (D.gj 2)).natDegree
noncomputable def exceptional (D:KerD45Data):ℕ:=B6407H16Total.nativeExceptional D
noncomputable def finiteOnes (D:KerD45Data):ℕ:=(nativeFiniteOneSites D).card
theorem finiteOnes_le (D:KerD45Data):finiteOnes D≤D.n1:=by
 change (nativeFiniteOneSites D).card≤_
 unfold nativeFiniteOneSites KerD45Data.n1
 apply Finset.card_le_card
 intro i hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
end UnitBetaKernelZeroMiddleProfile
