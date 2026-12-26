import ProximityPrize.SubmissionBinaryLower.TopBand70Price
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64TopBand70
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
  (Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 952 25371 T H (fun _=> 3648)):ℤ) -
   Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 952 25371 T H (fun _=> 3648) (fun _=>1)) ≤
   ((thinTwos46 f).card:ℤ)*(16780800*((T:ℤ)+1)+657908420544*H):=by
 exact tail_debt_general 952 25371 (by decide) (thinTwos46 f) T H ht 3648 _ _ (by norm_num) (by norm_num)

noncomputable def ones {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i => f.k i=1 ∧ ¬exceptional f i ∧
   (evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)).natDegree<4 ∧
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0
noncomputable def extra {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=thinTwos46 f ∪ ones f
theorem one_order {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {i:I} (h:i∈ones f):f.k i=1:=
 (Finset.mem_filter.mp h).2.1
theorem extra_card {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (extra f).card=(thinTwos46 f).card+(ones f).card:=by
 apply Finset.card_union_of_disjoint
 apply Finset.disjoint_left.mpr
 intro i hi ho
 have h:=(Finset.mem_filter.mp (thin_le65 f hi)).2.1
 have t:=one_order ho
 omega
theorem ones_count {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):(ones f).card≤count f.k 1:=by
 apply Finset.card_le_card
 exact fun i h => Finset.mem_filter.mpr ⟨Finset.mem_univ i,one_order h⟩
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(8514*A+374*(regular f).card+1996*(three f).card+3648*(extra f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 8514+(if i∈regular f then 374 else 0)+(if i∈three f then 1996 else 0)+(if i∈extra f then 3648 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 374 else 0)+(if i∈extra f then 3648 else 0)
theorem weight_affine (nr n₀ n₁ n₃ E N:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(8514*1477220+374*nr+1996*n₃+3648*N)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E N:=by
 have po:1≤2*(8514*1477220+374*nr+1996*n₃+3648*N):=by omega
 zify [po];unfold affineWeight;omega
theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*8514 else 0) +
    (if i∈regular f then 2*374 else 0) +
    (if i∈three f then 2*1996 else 0) +
    (if i∈extra f then 2*3648 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈extra f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈extra f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1477220:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1477220≤a)=>
  (by omega:2*(8514*1477220+374*r+1996*t+3648*e)-1 <
   a*(2*8514)+r*(2*374)+t*(2*1996)+e*(2*3648)))
  Az.card (regular f).card (three f).card (extra f).card many
theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (8514+r+t+e) k 4352≤l+2*r):
  (2*8514:ℤ)+2*(t:ℤ)+2*(e:ℤ)+4352*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
theorem cleaned_weight_numeric (w wf nr nt ne:ℕ) (h1:wf≤5659000) (h2:ne≤32000 ∧ nt≤88400)
  (h3:w+2*374*nr≤2*(8514*1477220+374*nr+1996*nt+3648*ne)-1+4352*(wf-1048574)):
  w≤45805040912:=by
 have up : wf-1048574≤4610426 := Nat.sub_le_sub_right h1 1048574
 have top : w+2*374*nr≤2*(8514*1477220+374*nr+1996*nt+3648*ne)+4352*4610426 :=
  h3.trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left 4352 up))
 linarith only [top,h2.1,h2.2]
theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5659000) (charge:(extra f).card≤32000 ∧ (three f).card≤88400)
  (wt:weightedSupportDegree Q wY+2*374*(regular f).card≤weight f+4352*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤45805040912:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477220:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ hi charge wt
theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(extra f).card≤32000)
  (wt:weightedSupportDegree Q wY+2*374*(regular f).card≤weight f+4352*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 4352≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 748 else 0))
  (gapHi:G_val f.WF f.k Az<78501):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(8514:ℤ)*((Az.card:ℤ)-(A:ℤ))≤575104000:=by
 classical
 have site (i:I):
   (17028:ℤ)+(if i∈three f then (3992:ℤ) else 0)+(if i∈extra f then (7296:ℤ) else 0)+4352*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 374 else 0) (if i∈three f then 1996 else 0)
   (if i∈extra f then 3648 else 0)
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
 have wI:(weightedSupportDegree Q wY:ℤ)+748*((regular f).card:ℤ) ≤
   2*(8514*1477220+374*((regular f).card:ℤ)+1996*((three f).card:ℤ)+3648*((extra f).card:ℤ))-1+4352*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(8514*1477220+374*(regular f).card+1996*(three f).card+3648*(extra f).card):=
   (fun r t e=> (by omega:1≤2*(8514*1477220+374*r+1996*t+3648*e))) _ _ _
  have hW:(weight f:ℤ)=2*(8514*1477220+374*((regular f).card:ℤ)+1996*((three f).card:ℤ)+3648*((extra f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477220:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤78500:=by omega
 have hEC:((extra f).card:ℤ)≤32000:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ extra f).card:ℤ):=by positivity
 change _-_+2*(8514:ℤ)*((Az.card:ℤ)-(1477220:ℕ))≤(575104000:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 8514 0 +
   ((count f.k 1:ℤ)-(ones f).card)*localCost q T H 8514 1 +
   ((ones f).card:ℤ)*localCost q T H 12162 1 +
   ((exceptionalCount f:ℤ)-(thinTwos46 f).card)*localCost q T H 8514 2 +
   ((thinTwos46 f).card:ℤ)*localCost q T H 12162 2 +
   ((regular f).card:ℤ)*localCost q T H 8888 2 +
   (count f.k 3:ℤ)*localCost q T H 10510 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 8514 0 else 0) +
   (if i∈s1 then localCost q T H 8514 1 else 0) +
   (if i∈ones f then localCost q T H 12162 1 - localCost q T H 8514 1 else 0) +
   (if i∈s2e then localCost q T H 8514 2 else 0) +
   (if i∈thinTwos46 f then localCost q T H 12162 2 - localCost q T H 8514 2 else 0) +
   (if i∈s2r then localCost q T H 8888 2 else 0) +
   (if i∈s3 then localCost q T H 10510 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉excTwo f):i∉thinTwos46 f:=fun hi=>ne (thin_le65 f hi)
  have no (hn:f.k i≠1):i∉ones f:=fun h=>hn (one_order h)
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth,extra,no (by decide)]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   by_cases hm:i∈ones f <;>simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth,extra,hm] <;> ring
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈thinTwos46 f <;> simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth,hx,extra,no (by decide)] <;> ring
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,primaryDepth,extra,no (by decide)]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,primaryDepth,extra,no (by decide)]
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=8888∧missDepth f i=374:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ thinTwos46 f:=fun he=> fibre.2 (Finset.mem_filter.mp (thin_le65 f he)).2.2
 have no:i∉ones f:=fun ho=> (by decide:(2:ℕ)≠1) (fibre.1.symm.trans (one_order ho))
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne,extra,no]
 ·simp[missDepth,h,ne,extra,no]
theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈thinTwos46 f):f.k i=2∧exceptional f i∧missDepth f i=3648:=by
 have fibre:=(Finset.mem_filter.mp (thin_le65 f h)).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h,extra]⟩
theorem marked_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈ones f):f.k i=1 ∧ ¬exceptional f i ∧
   ((f.F.coeff 0).coeff 5).eval (Polynomial.C (BinaryIRSProfile.domain i))=0 ∧
   B6402RegularWitness.quartic f.F (BinaryIRSProfile.domain i)=0 ∧
   primaryDepth f i=12162 ∧ missDepth f i=3648:=by
 obtain ⟨k,n,hd,h5⟩:=(Finset.mem_filter.mp h).2
 have nr:i∉regular f:=fun hr=> (by decide:(1:ℕ)≠2) (k.symm.trans (Finset.mem_filter.mp hr).2.1)
 have nt:i∉three f:=fun ht=> (by decide:(1:ℕ)≠3) (k.symm.trans (Finset.mem_filter.mp ht).2)
 have h4:=Polynomial.coeff_eq_zero_of_natDegree_lt hd
 rw [evalXAt,Polynomial.coeff_map] at h4 h5
 exact ⟨k,n,h5,h4,by simp [primaryDepth,extra,h,nt,nr],by simp [missDepth,extra,h,nr]⟩
theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤14532:=by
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
theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤263151631*q:=by
 rcases hq with rfl | rfl<;>omega
theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5659000):
  wf≤2*(8514*1477220+374*r+1996*t+3648*e)-1:=by omega
theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(25371+4352)+h*4352≤263151631*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(25371+4352-5)+h*4351≤263151631*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤14532):
  q*(4352+2*pd)≤263151631*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤14532):
  q*(4351+2*(pd-k))≤263151631*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤263151631*q+4352*H):d≤263334415*q:=by
 rcases hq with rfl | rfl<;>omega
theorem card_graded_congr {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (TotalSlots w W₁ s q T J) =
  Fintype.card (TotalSlots w W₂ s q T J):=by cases h;rfl
theorem sum_test_card48 {n b:ℕ} (a:Fin n→ℕ) (s v J q T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (B6402RegularSystem.TightTests (a j) s v J q T)) =
  n*Fintype.card (B6402RegularSystem.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]

end ProximityPrize.SubmissionBinaryLower.B64TopBand70
