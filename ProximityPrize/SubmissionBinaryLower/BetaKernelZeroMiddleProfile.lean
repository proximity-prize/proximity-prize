import ProximityPrize.SubmissionBinaryLower.CrossPlan431
set_option Elab.async false
set_option linter.all false
section UnitGroupOfExteriorGraphCapture6411
section
namespace ProximityPrize.SubmissionBinaryLower.uACy
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have bo:(∑ i∈Az,ucU.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[bo]
 ring
noncomputable def excTwo {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2/\exceptional f i
private theorem ue9 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 350,((2600:ℤ)+3*i+1))=1093575:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 350,((2600:ℤ)+3*i+1)*(2*(i:ℤ)+20517+5*i+1))=23848804350:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
  (Fintype.card (yRD (Fin n) 2600 20517 T H (fun _=> 350)):ℤ) -
   Fintype.card (yR7 (Fin n) 2600 20517 T H (fun _=> 350) (fun _=> 2))<=
   n*(2187150*((T:ℤ)+1)+23848804350*H):=by
 have single:
   (∑ i:Fin 350,(((YNd 2600 20517 T H i.val).card:ℤ)-(YNf 2600 20517 T H 2 i.val).card))<=
    2187150*((T:ℤ)+1)+23848804350*H:=by
  have bq:(∑ i∈Finset.range 350,((2600:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(20517+5*(i:ℤ)+1)*H)) =
    2187150*((T:ℤ)+1)+23848804350*H:=by
   have bo:(∑ i∈Finset.range 350,((2600:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(20517+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 350,((2600:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 350,((2600:ℤ)+3*i+1)*(2*(i:ℤ)+20517+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[bo,ufr,uf7];ring
  rw[← bq,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold YNd YNf;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=20517+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2600:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (yRD (Fin n) 2600 20517 T H (fun _=> 350)):ℤ) =
   (n:ℤ)*(∑ i:Fin 350,((YNd 2600 20517 T H i.val).card:ℤ)):=by
  simp only[yRD,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (yR7 (Fin n) 2600 20517 T H (fun _=> 350) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 350,((YNf 2600 20517 T H 2 i.val).card:ℤ)):=by
  simp only[yR7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(6200*A+1100*(regular f).card+1550*(three f).card+350*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 6200+(if i∈regular f then 1100 else 0)+(if i∈three f then 1550 else 0)+(if i∈excTwo f then 350 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1100 else 0)+(if i∈excTwo f then 350 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (22927294399:ℤ)-2200*(n₀+n₁)+900*n₃-1500*E
def localCost (q T H m k:ℕ):ℤ:=
 (Jcl m 2600:ℤ)*(T+1)-q*(JQS m 2600) -
  ((Jcl (m-k) 2599:ℤ)*((T:ℤ)-H+1)-q*(JQS (m-k) 2599))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=373829534*q
 (W+1)*((T+1)*46595759-q*477990942522-h*2931022900) -
  (T+1)*0x6f4a7320f516f06+q*0x15f144c2265e07382e0+h*0x333a73948ce308ec2 -
  tau*((T+1)*2931022900-q*56326199402200-h*3811062102900)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=373829534*q
 (W-WF+2)*((T-H+1)*46567443-q*477584051308-h*2927642900) -
  (T-H+1)*0x6f323277e46f667+q*0x15eb28a22fb68f27f68+h*0x332842c08073a526a -
  tau*((T-H+1)*2927642900-q*56248070704800-h*3805203437100)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=373829534*q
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
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(17917+2600)+2600*tau<=affineWeight n₀ n₁ n₃ E/\
 1048575*(17917+2600-5)+2599*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] Jcl JQS in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (bo:0<=n₀) (bq:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=525066) (ec:E+3*n₃<=279038)
  (tight42:1000*t+1317*(n₀+n₁)<=320563000+1145*n₃) (upper:t<=423126) (ht:tau<=t)
  (row:296226*1000000<=1000000*t+2478426*n₀+1239127*n₁-1147673*n₃-72576*tau+22780*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[bo,bq,hv,he,hz,ec,tight42,upper,ht,plane]
 ·unfold affineWeight
  linarith only[bo,bq,hv,he,hz,ec,tight42,upper,ht,plane]
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.JR5,
    kFE.1,kFE.2,
    kFF.1,kFF.2,
    kFG.1,kFG.2,
    kFH.1,kFH.2,
    kFI.1,kFI.2,
    kFJ.1,kFJ.2,
    kFK.1,kFK.2,
    kFL.1,kFL.2,
    kFM.1,kFM.2] <;>
   linarith only[row,bo,bq,hv,he,hz,ec,ht,upper,tight42]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau:ℤ) (pass:udx q t n₀ n₁ n₃ E tau):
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
 have qp:0<q:=by rcases hq with rfl|rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e|e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(6200*1476900+1100*nr+1550*n₃+350*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(6200*1476900+1100*nr+1550*n₃+350*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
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
 unfold weight;have hA:A=1476900:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476900<=a)=>
  (by omega:2*(6200*1476900+1100*r+1550*t+350*e)-1 <
   a*(2*6200)+r*(2*1100)+t*(2*1550)+e*(2*350)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (6200+r+t+e) k 2600<=l+2*r):
  (2*6200:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2600*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5666000) (h2:ne+3*nt<=279038)
  (h3:w+2*1100*nr<=2*(6200*1476900+1100*nr+1550*nt+350*ne)-1+2600*(wf-1048574)):
  w<=30607206199:=by
 have h4:=Nat.sub_le_sub_right h1 1048574
 have h5:1<=2*(6200*1476900+1100*nr+1550*nt+350*ne):=by apply Nat.succ_le_of_lt;positivity
 have h6:nt<=93012:=by omega
 have h7:=Nat.sub_add_cancel h5
 linarith only[h2,h3,h4,h6,h7]
private theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  (hi:f.WF<=5666000) (charge:(excTwo f).card+3*(three f).card<=279038)
  (wt:ubm Q wY+2*1100*(regular f).card<=weight f+2600*(f.WF-(wY-1))):
  ubm Q wY<=30607206199:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476900:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (bu:(excTwo f).card<=279038)
  (wt:ubm Q wY+2*1100*(regular f).card<=weight f+2600*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2600<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2200 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(6200:ℤ)*((Az.card:ℤ)-(A:ℤ))<=404626600:=by
 classical
 have site (i:I):
   (12400:ℤ)+(if i∈three f then (3100:ℤ) else 0)+(if i∈excTwo f then (700:ℤ) else 0)+2600*(2*(f.k i:ℤ)-1)<=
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
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+2200*((regular f).card:ℤ)<=
   2*(6200*1476900+1100*((regular f).card:ℤ)+1550*((three f).card:ℤ)+350*((excTwo f).card:ℤ))-1+2600*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have bt:=f.lower;rw[hw] at h bt
  have bq:1<=2*(6200*1476900+1100*(regular f).card+1550*(three f).card+350*(excTwo f).card):=
   (fun r t e=> (by omega:1<=2*(6200*1476900+1100*r+1550*t+350*e))) _ _ _
  have hW:(weight f:ℤ)=2*(6200*1476900+1100*((regular f).card:ℤ)+1550*((three f).card:ℤ)+350*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476900:=rfl;rw[hA];zify [bq]
  push_cast [Nat.cast_sub bt] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=80500:=by omega
 have bx:((excTwo f).card:ℤ)<=279038:=by exact_mod_cast bu
 have bo:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(6200:ℤ)*((Az.card:ℤ)-(1476900:ℕ))<=(404626600:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,bx,bo]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 6200 0 +
   (count f.k 1:ℤ)*localCost q T H 6200 1 +
   (exceptionalCount f:ℤ)*localCost q T H 6550 2 +
   ((regular f).card:ℤ)*localCost q T H 7300 2 +
   (count f.k 3:ℤ)*localCost q T H 7750 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let bo:=excTwo f
 let bq:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have bt: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 6200 0 else 0) +
   (if i∈s1 then localCost q T H 6200 1 else 0) +
   (if i∈bo then localCost q T H 6550 2 else 0) +
   (if i∈bq then localCost q T H 7300 2 else 0) +
   (if i∈s3 then localCost q T H 7750 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,bo,bq,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,bo,bq,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,bo,bq,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,bo,bq,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,bo,bq,s3,hki,nr,ne,ht,primaryDepth]
 simp only[bt,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,bo,bq,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2/\
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=7300/\missDepth f i=1100:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=350:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=H) (i:I) (hi:i∈excTwo f):
  ∃ L:YN4 K,L≠0/\Bounds L 0 2 H/\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:YN4 K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i<=9200:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152/\
  (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have bo:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs bo
private theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=373829534*q:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5666000):
 wf<=2*(6200*1476900+1100*r+1550*t+350*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(17917+2600)+h*2600<=373829534*q+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(17917+2600-5)+h*2599<=373829534*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=9200):
  q*(2600+2*pd)<=373829534*q+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=9200):
  q*(2599+2*(pd-k))<=373829534*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=373829534*q+2600*H):d<=373938734*q:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (yR4 w W₁ s q T J d h₀) =
 Fintype.card (yR4 w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.Tests (a j) s v J T)) =
  n*Fintype.card (ubo.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5666000) (n3:(three f).card<=93013)
  (d:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  YNB u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=YPr d
 let T:=373829534*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have bo:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have bC:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) bo
 have bB:(excTwo f).card<=279038:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 have bq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476900:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(17917+2600)+2600*d.natDegree<=weight f:=by
  have:=pass.1;rw[← bq] at this;exact_mod_cast this
 have bt:f.WF<=weight f:=by
  unfold weight;have hA:A=1476900:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(17917+2600-5)+2599*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[← bq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub bt];linarith only[this]
 have sr:q*(17917+2600)+h*2600<=T+1:=ugw hq height bo
 have cr:q*(17917+2600-5)+h*2599<=T-H+1:=ugv hq height bo
 have lowG:JrJ 1048575 (weight f) 2600 q T 17917 d.natDegree h 1<=
   2*(Fintype.card (yR4 wY (weight f) 2600 q T 17917 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2600 q T 17917 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have bA:2*(Fintype.card (yR4 wY (weight f-f.WF) 2599 q (T-H) 17913 d.natDegree h):ℤ)<=
   JrJ 1048575 (weight f-f.WF) 2599 q (T-H) 17913 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2599 q (T-H) 17913 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:JrJ 1048575 (weight f) 2600 q T 17917 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:JrJ 1048575 (weight f-f.WF) 2599 q (T-H) 17913 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub bt,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq bC height bo _ _ _ _ _ _ pass
 have bD:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (YMB (primaryDepth f i) 2600 q T):ℤ) -
    Fintype.card (YMB (primaryDepth f i-f.k i) 2599 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2600+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(2599+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2600 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2599 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:JrJ 1048575 (weight f-f.WF) 2599 q (T-H) 17913 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 7300 2600 1100 17917)*((T:ℤ)+2600*H+1) +
    (exceptionalCount f:ℤ)*(2187150*((T:ℤ)+1)+23848804350*H)) <
   JrJ 1048575 (weight f) 2600 q T 17917 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← bq,← bD] at pos
  have bx:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[bx] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 7300 2600 1100 17917 (T+2600*H)):ℤ) =
   (feeRows 7300 2600 1100 17917:ℤ)*((T:ℤ)+2600*H+1):=by
  rw[ubo.card_tests 7300 2600 1100 17917 _ (by decide) (by decide)]
  norm_num[uf4.JR5,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 2600 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 7300 2600 1100 17917 (T+2600*H)) +
    Fintype.card (yRD (Fin (excTwo f).card) 2600 20517 T H (fun _=> 350)) +
    Fintype.card (yR4 wY (weight f-f.WF) 2599 q (T-H) 17913 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 2600 q T 17917 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 2599 q (T-H))) +
    Fintype.card (yR7 (Fin (excTwo f).card) 2600 20517 T H (fun _=> 350) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,bA,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 2600 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2600 1100 17917 (T+2600*H))) +
    Fintype.card (yRD (Fin (excTwo f).card) 2600 20517 T H (fun _=> 350)) +
    Fintype.card (yR4 wY (weight f-wdeg wY f.F) 2599 q (T-mixed q f.F) 17913 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 2600 q T 17917 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 2599 q (T-H))) +
    Fintype.card (yR7 (Fin (excTwo f).card) 2600 20517 T H (fun _=> 350) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2600 1100 17917 (T+2600*H))) =
    (regular f).card*Fintype.card (ubo.Tests 7300 2600 1100 17917 (T+2600*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (yR4 wY (weight f-wdeg wY f.F) 2599 q (T-mixed q f.F) 17913 d.natDegree h) =
    Fintype.card (yR4 wY (weight f-f.WF) 2599 q (T-H) 17913 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(1100:ℕ)=1100:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\1100=missDepth f i)\/(∃ j,e j=i/\350=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=upP
  (J:=17917) (JB:=20517) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1100 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1100) (fun _=> 350) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=373938734*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=279038:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=30607206199:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have bu:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z bu
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:Jsy (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z bu))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(6200:ℤ)*((Az z).card-(A:ℤ))<=404626600:=by
  have bu:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z bu) bB wt ordQ (gap z bu)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 6200 28317 (373938734*q) 30607206199 404626600
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.uACy
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.uda
open ubi ubw ucq ucK
open umc up3 ucT.Weighted ucV
open scoped Classical BigOperators
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [DecidableEq I]
local notation "Tri" => Jas (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
noncomputable def umZ:K[X] →+* Tri:=C.comp (Polynomial.mapRingHom C)
theorem iI {p:K[X]} (hn:p≠0):umZ p≠0:=
 C_ne_zero.mpr ((Polynomial.map_ne_zero_iff C_injective).mpr hn)
theorem iJ (p:K[X]) (hn:p≠0) (w:ℕ):
  ubm (umZ p) w=p.natDegree:=by
 rw[show umZ p=C (p.map C) from rfl,kEz]
 ·exact natDegree_map_eq_of_injective C_injective p
 ·exact (Polynomial.map_ne_zero_iff C_injective).mpr hn
theorem gK (p:K[X]) (z:K) (P:K[X]):
  BCHKSSubstitutionVanish.triEval (umZ p) z P=p:=by
 rw[←uiw.YQO]
 have h:(evalRingHom z).comp C=RingHom.id K:=by ext c;simp
 simp[umZ,uiw.YQF,Polynomial.map_map,h]
theorem iK (p:K[X]) {a:K} (away:p.eval a≠0) (y:K[X]):
  lineOrd (umZ p) a y=0:=by
 have ev:evalXAt (umZ p) a=C (C (p.eval a)):=by
  simp[evalXAt,umZ,eval_map,eval₂_at_apply]
 have ne:evalXAt (umZ p) a≠0:=by rw[ev];simpa using away
 exact Nat.eq_zero_of_le_zero ((YQV a y ne).trans_eq (natDegree_C _))
theorem gS (p:K[X]) (a:K) (away:p.eval a≠0):
  IsCoprime ((X:K[X])-C a) p:=by
 apply (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
 exact fun h=> away (dvd_iff_isRoot.mp h)
theorem kzA (p:K[X]) (pn:p≠0) (x:I↪K) (S:Finset I)
  (b n w cap seed:ℕ) (away: ∀ i,p.eval (x i)≠0) (Q:Tri) (qn:Q≠0)
  (qreg:locator x S b∣Q) (qext:umZ (p^n)∣Q)
  (qw:ubm Q w<=cap+n*p.natDegree)
  (qz: ∀ j a,((Q.coeff j).coeff a).natDegree<=seed):
  ∃ U:Tri,U≠0/\Q=locator x S b*umZ (p^n)*U/\
   U.natDegree<=Q.natDegree/\ubm U w+2*b*S.card<=cap/\
   (∀ j a,((U.coeff j).coeff a).natDegree<=seed)/\
   (∀ i (y:K[X]),lineOrd Q (x i) y<=(if i∈S then 2*b else 0)+lineOrd U (x i) y)/\
   ∀ (z:K) (P:K[X]),BCHKSSubstitutionVanish.triEval Q z P=0->BCHKSSubstitutionVanish.triEval U z P=0:=by
 classical
 have co:IsCoprime (locator x S b) (umZ (p^n)):=by
  apply IsCoprime.prod_left
  intro i hi
  have h:=((gS p (x i) (away i)).pow (m:=2*b) (n:=n)).map umZ
  simpa [umZ,fibre] using h
 obtain ⟨U,eq⟩:=co.mul_dvd qreg qext
 have un:U≠0:=fun h=> qn (by rw[eq,h,mul_zero])
 have en:=iI (pow_ne_zero n pn)
 have ln:=loc_ne x S b
 have both:=mul_ne_zero ln en
 refine ⟨U,un,eq,?_,?_,u8K Q _ U qn eq _ qz,?_,?_⟩
 ·rw[eq,natDegree_mul both un];omega
 ·rw[eq,uwM _ _ _ both un,uwM _ _ _ ln en,
   kEB,iJ _ (pow_ne_zero n pn),natDegree_pow] at qw
  omega
 ·intro i y
  rw[eq,u7g both un,u7g ln en,iK (p^n) (by simpa using pow_ne_zero n (away i)) y,add_zero]
  exact Nat.add_le_add_right (ord_le x S b i y) _
 ·intro z P root
  rw[eq,uiw.u89,uiw.u89,gK] at root
  exact (mul_eq_zero.mp root).resolve_left (mul_ne_zero (curve_ne x S b z P) (pow_ne_zero n pn))
theorem iL [Fintype I] (x:I↪K) (p Q:K[X]) (pn:p≠0)
  (away: ∀ i,p.eval (x i)≠0) (n:ℕ) (m:I->ℕ)
  (old: ∀ i,(X-C (x i))^(m i)∣Q) (extra:p^n∣Q)
  (budget:Q.natDegree<(∑ i,m i)+n*p.natDegree):Q=0:=by
 classical
 obtain ⟨U,eq⟩:=extra
 by_contra qn
 have un:U≠0:=fun h=> qn (by rw[eq,h,mul_zero])
 have each (i:I):(X-C (x i))^(m i)∣U:=by
  have h:=(gS p (x i) (away i)).pow (m:=m i) (n:=n)
  apply h.dvd_of_dvd_mul_left
  exact eq ▸ old i
 rw[eq,natDegree_mul (pow_ne_zero n pn) un,natDegree_pow] at budget
 exact un (ueP.YPO x U m each (by omega))
end ProximityPrize.SubmissionBinaryLower.uda
end
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [Fintype R]
theorem iM (F G:Jf9 (Polynomial K)) (rho:K[X]) (z:K)
  (P:K[X]) (s n:ℕ) (hf:F.natDegree<=1) (hg:G.natDegree<=s)
  (onF:Jsy (ubu F z) P=0)
  (un:IsCoprime rho (((ubu F z).coeff 1).eval P))
  (div:umZ (rho^n)∣resultant F G 1 s):
  rho^n∣Jsy (ubu G z) P:=by
 obtain ⟨v,hv⟩:=div
 let φ:=Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
 have h:=congrArg (fun Q=> (φ Q).eval P) hv
 have bo:(φ (resultant F G 1 s)).eval P =
   ((ubu F z).coeff 1).eval P^s*Jsy (ubu G z) P:=by
  rw[←Polynomial.resultant_map_map F G 1 s φ]
  exact ul7.uzM (ubu F z) (ubu G z) P s
   (natDegree_map_le.trans hf) (natDegree_map_le.trans hg) onF
 change (φ (resultant F G 1 s)).eval P=(φ (umZ (rho^n)*v)).eval P at h
 rw[bo,map_mul,eval_mul] at h
 change _=BCHKSSubstitutionVanish.triEval (umZ (rho^n)) z P*_ at h
 rw[gK] at h
 exact un.pow.dvd_of_dvd_mul_left ⟨_,h⟩
theorem iN {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (k m b:I->ℕ) (br regularPrimary:R->ℕ) (be er:E->ℕ)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:Jsx w WF 1->K[X]) (F:Jf9 (Polynomial K))
  (bo:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,JsG (localized (x i) (y i) fc) (k i))
  (testOrder: ∀ r,2*regularPrimary r+3*s<=resultantOrder (m (reg r)) (k (reg r)) s)
  (regForm: ∀ r,kdp (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (reg r))))
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:YMW K w W s q T) (v:Aux K m k s 1 q T H)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i,rho.eval (x i)≠0) (extra:ℕ)
  (qext:umZ (rho^extra)∣resultant F (source q T u) 1 s)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (primary: ∀ i,JsG (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (YML q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*regularPrimary r+3*s<=2*l+j->j<=J+4*s →
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->YN4 K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:YN4 K)^(er r)*L r)
  (exTests: ∀ r,YN7 (localized (x (ex r)) (y (ex r)) fc)
   ((X:YN4 K)^(er r)) (L r) (be r) (ug8.YMI (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card<=Fintype.card R*H/\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<=T+s*H)/\
   (∀ i,YQB (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s))/\
   ∀ z∉excluded,∀ P:K[X],P.natDegree<=w->Jsy (ubu F z) P=0 →
    IsCoprime rho (((ubu F z).coeff 1).eval P) →
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i)+extra*rho.natDegree →
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have bq:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI bq u
 have Ftop:F.coeff 1≠0:=by rw[←slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):YQB Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change YQB (resultant F G 1 s) (x i) (y i) _
  rw[bo]
  have p:=u2Y bq hs (x i) (y i) fc (decode (width q T) u)
   (decode (YML q (T-H)) (v i)) (bo ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 have regOrd (r:R):YQB Q (x (reg r)) (y (reg r)) (2*regularPrimary r+3*s):=by
  intro a j small
  exact ordR (reg r) a j (small.trans_le (testOrder r))
 obtain ⟨excluded,count,safe⟩:=u1O.excluded F q H height
  (fun r:R=> x (reg r)) Finset.univ
  (fun r _=> u1O.kdS F _ _ (regF r) (regForm r))
 have loc (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (regularPrimary r) (br r) s J
   slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 have zcap (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 refine ⟨excluded,by simpa only [Finset.card_univ] using count,zcap,ordR,?_⟩
 intro z hz P pd onF units load
 let n (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have pow (i:I):(X-C (x i))^(n i)∣Jsy (ubu G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  ·simp only[n,ite_eq_left h]
   exact urK.fitted (x i) (y i) z P fc (decode (width q T) u)
    (multiplier (decode (YML q (T-H)) (v i))) (m i) (primary i) (bo ▸ onF) h
  simp only[n,ite_eq_right h]
  by_cases d:b i=0
  ·simp[d]
  rcases mark i d with ⟨r,hr,dR⟩|⟨r,hr,dE⟩
  ·have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[←hr,←dep]
   exact und.kdR F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (regForm r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (loc r)
  ·have dep:be r=b (ex r):=dE.trans (congrArg b hr).symm
   rw[←hr,←dep]
   exact u9N.YPN (x (ex r)) (y (ex r)) z P fc (decode (width q T) u)
    (er r) (be r) (L r) (exForm r) (exTests r) (bo ▸ onF) (hr.symm ▸ h)
 have dG:=uy6 w W hw.le (ubu G z) P pd
  (urK.uzR w W G Gw z)
 have extPow:=iM F G rho z P s extra slope.le Gs onF units qext
 letI:=Classical.decEq I
 have vanish:=iL x rho _ pn away extra n pow extPow (dG.trans_lt load)
 exact uxP F G 1 s slope.le Gs (by omega) z P onF vanish
theorem kzB {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:Jsx w WF 1->K[X]) (F:Jf9 (Polynomial K))
  (bo:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,JsG (localized (x i) (y i) fc) (k i))
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:YMW K w W s q T) (v:Aux K m k s 1 q T H)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i,rho.eval (x i)≠0) (extra:ℕ)
  (qext:umZ (rho^extra)∣resultant F (source q T u) 1 s)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (primary: ∀ i,JsG (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (YML q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<=J+4*s →
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->YN4 K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:YN4 K)^(er r)*L r)
  (exTests: ∀ r,YN7 (localized (x (ex r)) (y (ex r)) fc)
   ((X:YN4 K)^(er r)) (L r) (be r) (ug8.YMI (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card<=Fintype.card R*H/\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<=T+s*H)/\
   (∀ i,YQB (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s))/\
   ∀ z∉excluded,∀ P:K[X],P.natDegree<=w->Jsy (ubu F z) P=0 →
    IsCoprime rho (((ubu F z).coeff 1).eval P) →
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i)+extra*rho.natDegree →
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 have bq:0< w:=by omega
 have testOrder (r:R):2*m (reg r)+3*s<=resultantOrder (m (reg r)) (k (reg r)) s:=by
  rw[kreg r]
  simp only[resultantOrder,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3,le_refl]
 have regForm (r:R):kdp (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (reg r))):=by
  have h:=ord (reg r)
  rw[kreg r] at h
  simpa only [und.top F _ _ quartic.le] using
   u9P.form bq (x (reg r)) (y (reg r)) fc F bo h slope inv quartic.le
 exact iN hw hs x y reg ex k m b br (fun r=> m (reg r)) be er mark
  fc F bo height irr slope inv quartic ord testOrder regForm regF
  u v rho pn away extra qext proper qcap primary regTests L exForm exTests
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.ujV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubi ubw ucn
open ubY ubY.ubN udk ucD
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
theorem kzj (D:ubN) (mid:D.gj 1=0):
  D.f1=C (D.gj 2)*X^4+C (D.gj 0):=by
 rw[D.umE,Fin.sum_univ_three]
 norm_num[mid,add_comm]
private theorem ao (D:ubN) (mid:D.gj 1=0) (x y:K):
  YKV x y D.f1=C ((D.gj 2).comp (C x+X))*X^4+
   C ((D.gj 2*(C y)^4+D.gj 0).comp (C x+X)):=by
 have t:(C (C y)+X:Jas K)^4=(C (C y))^4+X^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
 rw[kzj D mid,uwC,ukZ,YMv,uoE,YMy,t,
  YMv,mul_add]
 simp only[←map_pow,←map_mul,add_comp,mul_comp,C_comp]
 rw[map_add]
 ring
theorem u2U (D:ubN) (mid:D.gj 1=0) (i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.gj 2*(C (D.y i))^4+D.gj 0:=by
 apply uum
 intro n hn
 have h:=(D.unm i).2 n 0 (by omega)
 change ((YKV (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff 0).coeff n=0 at h
 rw[ao D mid] at h
 simpa only [coeff_add,coeff_C_mul_X_pow,if_neg (by decide:(0:ℕ)≠4),
  zero_add,coeff_C,ite_true] using h
theorem kzC (D:ubN) (mid:D.gj 1=0)
  (load:2*(D.W_F+1-5*wY)+2097152+(D.W_F+1-wY)<
   4*((Finset.univ:Finset I).filter fun i=>2<=D.k i).card):
  ∃ κ:K[X],hasseDeriv 2 Ndom=κ*Ndom.derivative/\op (D.gj 2) κ (Ndom*D.gj 0)=0:=by
 obtain ⟨κ,kd,rel⟩:=ucP.u7l
 refine ⟨κ,rel,?_⟩
 apply kIx BinaryIRSProfile.domain D.y
  ((Finset.univ:Finset I).filter fun i=>2<=D.k i) (D.gj 2) (D.gj 0) Ndom κ rel kd
 ·intro i hi
  have k:=(Finset.mem_filter.mp hi).2
  exact (pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans (u2U D mid i)
 ·intro i _
  exact ucP.ujw i
 ·have a:=D.uh3 2
  have c:=D.uh3 0
  have M:=ucP.udu
  have da:(D.gj 2).natDegree<=D.W_F+1-5*wY:=a
  have dc:(D.gj 0).natDegree<=D.W_F+1-wY:=c
  omega
end ProximityPrize.SubmissionBinaryLower.ujV
namespace ProximityPrize.SubmissionBinaryLower.uqc
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private theorem a7 {R:Type*} [CommRing R] [CharP R 2] (u v:R):
  (u+v)^4=u^4+v^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  ← pow_mul,← pow_mul]
theorem ur4 {R:Type*} [CommRing R] [CharP R 2] (p:R[X]):
  (p^2).derivative=0:=by
 have h2:((2:ℕ):R)=0:=CharP.cast_eq_zero R 2
 rw[derivative_pow,h2,map_zero,zero_mul,zero_mul]
theorem kzh {R:Type*} [CommRing R] [CharP R 2] (p:R[X]):
  (p^4).derivative=0:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul]
 exact ur4 _
private theorem a8 {D:ubN} (S:ubh D):
  S.p.comp (X^2)≠0:=
 fun z=> S.hp ((uhb _).mp z)
private theorem aq {D:ubN} (S:ubh D)
  (mid:D.gj 1=0):
  S.M21=0/\S.M10=0:=by
 have dn:S.p.comp (X^2)≠0:=a8 S
 obtain ⟨ab,_,bc⟩:=uuj S
 rw[mid,mul_zero,derivative_zero] at ab
 rw[mid,zero_mul,derivative_zero] at bc
 exact ⟨(uhb _).mp ((mul_eq_zero.mp ab.symm).resolve_left dn),
  (uhb _).mp ((mul_eq_zero.mp bc.symm).resolve_left dn)⟩
private theorem av {D:ubN} (S:ubh D)
  (mid:D.gj 1=0):
  D.Pj 1=0/\D.Bj 1=0:=by
 have hb:D.Bj 1=0:=by
  have h:=ulj D 1
  rw[mid,derivative_zero] at h
  exact (uhb _).mp h.symm
 have hp:D.Pj 1=0:=by
  have h:=uk2 S 1
  rw[mid,zero_mul,derivative_zero] at h
  exact (uhb _).mp ((mul_eq_zero.mp h.symm).resolve_left (a8 S))
 exact ⟨hp,hb⟩
theorem uoi {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (y:K):
  let a:=D.gj 2
  let C₀:=D.gj 0+a*C (y^4)
  let B:=(D.A0sh y 2).comp (X^2)
  let L₀:=(D.A0sh y 0).comp (X^2)
  let W:=(a*D.gj 0).derivative
  let δ:=S.p.comp (X^2)
  let U:=S.M20.comp (X^2)
  W=δ*U/\
  (a*C₀).derivative=W/\
  W≠0/\
  C₀≠0/\
  a*L₀+C₀*B=(S.R+C y*δ)*U/\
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
 have dn:δ≠0:=a8 S
 have hW:W=δ*U:=(uuj S).2.1
 have bx:(a*C₀).derivative=W:=by
  have h1:a*C₀=a*c+a^2*C (y^4):=by dsimp[C₀];ring
  have h2:(a^2*C (y^4)).derivative=0:=by
   rw[derivative_mul,ur4,derivative_C,zero_mul,mul_zero,add_zero]
  rw[h1,derivative_add,h2,add_zero]
 obtain ⟨bD,bB⟩:=aq S mid
 have bH:S.Q2=S.M20^2:=by
  unfold ubh.Q2
  rw[bD,bB,mul_zero,add_zero]
 have bq:D.ResY=S.H1*U^4:=by
  rw[S.uARD,bH,pow_comp]
  dsimp[U]
  ring
 have bK:U≠0:=by
  intro z
  apply D.ResY_ne_zero
  rw[bq,z,zero_pow (by decide),mul_zero]
 have bA:W≠0:=by
  rw[hW]
  exact mul_ne_zero dn bK
 have bJ:C₀≠0:=by
  intro z
  apply bA
  rw[← bx,z,mul_zero,derivative_zero]
 obtain ⟨bL,bI⟩:=av S mid
 have hB:B=(D.Pj 2).comp (X^2)+C y*a.derivative:=by
  dsimp[B,a]
  unfold ubN.A0sh ubN.Bsh
  simp only[Fin.val_two,add_comp,mul_comp,C_comp,← ulj D 2]
 have bo:C₀.derivative=c.derivative+C (y^4)*a.derivative:=by
  dsimp[C₀]
  rw[derivative_add,derivative_mul,derivative_C,mul_zero,add_zero]
  ring
 have hL:L₀=(D.Pj 0).comp (X^2)+C (y^4)*(D.Pj 2).comp (X^2) +
   C y*C₀.derivative:=by
  dsimp[L₀]
  rw[bo]
  unfold ubN.A0sh ubN.Bsh
  simp only[Fin.val_zero,bL,bI,mul_zero,add_zero,add_comp,mul_comp,C_comp,
   ← ulj D 0,← ulj D 2]
  dsimp[a,c]
 have bt:a*L₀+C₀*B=(S.R+C y*δ)*U:=by
  apply mul_left_cancel₀ dn
  have bM:δ*(D.Pj 0).comp (X^2)=c.derivative*S.R+c*S.R.derivative:=by
   have h:=uk2 S 0
   rw[derivative_mul] at h
   exact h.symm
  have bE:δ*(D.Pj 2).comp (X^2)=a.derivative*S.R+a*S.R.derivative:=by
   have h:=uk2 S 2
   rw[derivative_mul] at h
   exact h.symm
  have bu:δ*U=a.derivative*C₀+a*C₀.derivative:=by
   rw[← hW,← bx,derivative_mul]
  have hδL:δ*L₀=C₀.derivative*S.R+C₀*S.R.derivative+C y*δ*C₀.derivative:=by
   rw[hL]
   have hmul:δ*((D.Pj 0).comp (X^2)+C (y^4)*(D.Pj 2).comp (X^2) +
    C y*C₀.derivative) =
    (δ*(D.Pj 0).comp (X^2))+C (y^4)*(δ*(D.Pj 2).comp (X^2)) +
    C y*δ*C₀.derivative:=by ring
   rw[hmul,bM,bE,bo]
   dsimp[C₀]
   ring
  have hδB:δ*B=a.derivative*S.R+a*S.R.derivative+C y*δ*a.derivative:=by
   rw[hB]
   have hmul:δ*((D.Pj 2).comp (X^2)+C y*a.derivative) =
    (δ*(D.Pj 2).comp (X^2))+C y*δ*a.derivative:=by ring
   rw[hmul,bE]
  have bF:δ*(a*L₀+C₀*B)=a*(δ*L₀)+C₀*(δ*B):=by ring
  have bC:δ*((S.R+C y*δ)*U)=(S.R+C y*δ)*(δ*U):=by ring
  rw[bF,bC,hδL,hδB,bu]
  have h2:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination h2*(a*C₀*S.R.derivative)
 have bN:S.H1=a*(S.R+C y*δ)^4+C₀*δ^4:=by
  unfold ubh.H1
  rw[mid,mul_zero,add_zero,a7,mul_pow,← map_pow]
  dsimp[C₀,δ,a,c]
  have h2:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination -h2*(a*C (y^4)*δ^4)
 have bG:D.ResY=a*(a*L₀+C₀*B)^4+C₀*W^4:=by
  rw[bq,bN,bt,hW]
  ring
 exact ⟨hW,bx,bA,bJ,bt,bG⟩
theorem u9L {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (μ:K) (d r:K[X]),μ≠0/\d≠0/\r≠0/\
   (D.gj 2*D.gj 0).derivative*d^4=C μ*(D.gj 2)^2*Ndom^2*r^4/\
   ∀ y:K,∃ d₀ v:K[X],d₀≠0/\
    C μ*(D.gj 2*(D.gj 0+D.gj 2*C (y^4))*d₀^4) =
     (D.gj 2*D.gj 0).derivative*Ndom*d₀^4+C μ*((D.gj 2)^2*v^4):=by
 set a:=D.gj 2
 set c:=D.gj 0
 set δ:=S.p.comp (X^2)
 set M:=Ndom
 set W:=(a*c).derivative
 have bE:W≠0:=(uoi S mid 0).2.2.1
 have dn:δ≠0:=a8 S
 have an:a≠0:=D.ucc
 obtain ⟨rN,rD,hrD,hR⟩:=IsFractionRing.div_surjective (A:=K[X]) R
 obtain ⟨tN,tD,bF,hT⟩:=IsFractionRing.div_surjective (A:=K[X]) T
 have bA:rD≠0:=nonZeroDivisors.ne_zero hrD
 have bx:tD≠0:=nonZeroDivisors.ne_zero bF
 set d:=rD*tD
 set r':=rN*tD
 set t':=tN*rD
 have bB:d≠0:=mul_ne_zero bA bx
 have inj:Function.Injective planeMap:=IsFractionRing.injective K[X] E
 have nz (p:K[X]) (hp:p≠0):planeMap p≠0:=
  fun h=> hp (inj (h.trans (map_zero planeMap).symm))
 have hR':R=planeMap r'/planeMap d:=by
  rw[← hR]
  dsimp[r',d]
  rw[map_mul,map_mul]
  have h1:=nz rD bA
  have h2:=nz tD bx
  field_simp
 have hT':T=planeMap t'/planeMap d:=by
  rw[← hT]
  dsimp[t',d]
  rw[map_mul,map_mul]
  have h1:=nz rD bA
  have h2:=nz tD bx
  field_simp
 have bD:(D.f1.map planeMap).eval (planeValue S) =
   planeMap a*(planeMap S.R/planeMap δ)^4+planeMap c:=by
  rw[(unF S).1]
  simp only[quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X,mid,map_zero,zero_mul,
   add_zero]
  rfl
 rw[bD,hR',hT'] at normal
 have bu:planeMap (a*c*(δ*d)^4+a^2*(S.R*d)^4) =
   planeMap (a^2*M^3*(r'*δ)^4+a^2*M^4*(t'*δ)^4):=by
  have han:=nz a an
  have hdnE:=nz d bB
  have hδn:=nz δ dn
  simp only[map_add,map_mul,map_pow]
  field_simp at normal
  linear_combination planeMap a*normal
 have bq:a*c*(δ*d)^4+a^2*(S.R*d)^4 =
   a^2*M^3*(r'*δ)^4+a^2*M^4*(t'*δ)^4:=
  inj bu
 have bo:=congrArg Polynomial.derivative bq
 have bH:(M^3).derivative=M^2*M.derivative:=by
  rw[show M^3=M^2*M by ring,derivative_mul,ur4 M,zero_mul,zero_add]
 simp only[derivative_add,derivative_mul,kzh,ur4,
  bH,mul_zero,zero_mul,add_zero,zero_add] at bo
 obtain ⟨bG,hμn,_⟩:=ucP.ue4
 rw[bG] at bo
 have bC:W=a.derivative*c+a*c.derivative:=derivative_mul
 have bt:δ^4*(W*d^4)=δ^4*(C (Ndom.coeff 1)*a^2*M^2*r'^4):=by
  rw[bC]
  linear_combination bo
 have hEq:W*d^4=C (Ndom.coeff 1)*a^2*M^2*r'^4:=
  mul_left_cancel₀ (pow_ne_zero 4 dn) bt
 have hr'n:r'≠0:=by
  intro z
  have h0:W*d^4=0:=by rw[hEq,z,zero_pow (by decide),mul_zero]
  exact mul_ne_zero bE (pow_ne_zero 4 bB) h0
 refine ⟨Ndom.coeff 1,d,r',hμn,bB,hr'n,hEq,?_⟩
 intro y
 refine ⟨δ*d,S.R*d+M*(t'*δ)+C y*(δ*d),mul_ne_zero dn bB,?_⟩
 have hh:=eq_sub_of_add_eq bq
 rw[CharTwo.sub_eq_add] at hh
 change C (Ndom.coeff 1)*(a*(c+a*C (y^4))*(δ*d)^4) =
   W*M*(δ*d)^4+_
 rw[mul_add a c,add_mul,hh,a7,a7,map_pow]
 linear_combination -(M*δ^4)*hEq
theorem iO {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (μ:K) (d r:K[X]),μ≠0/\d≠0/\r≠0/\
   (D.gj 2*D.gj 0).derivative*d^4=C μ*(D.gj 2)^2*Ndom^2*r^4:=by
 obtain ⟨μ,d,r,hμ,hd,hr,h,_⟩:=u9L S mid R T normal
 exact ⟨μ,d,r,hμ,hd,hr,h⟩
section PolyHelpers
variable {F:Type*} [Field F]
theorem uiK (p:F[X]) (hp:p≠0) (x:F) (n:ℕ):
  (p^n).rootMultiplicity x=n*p.rootMultiplicity x:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp),ih,
   Nat.succ_mul]
theorem kzr (p:F[X]) (x:F) (hp':p.derivative≠0):
  p.rootMultiplicity x-1<=p.derivative.rootMultiplicity x:=by
 set k:=p.rootMultiplicity x with hk
 by_cases h0:k=0
 ·omega
 ·have bt:(X-C x)^k∣p:=hk ▸ pow_rootMultiplicity_dvd p x
  rcases bt with ⟨q,hq⟩
  have bq:(X-C x)^k=(X-C x)^(k-1)*(X-C x):=by
   conv_lhs=> rw[← Nat.sub_add_cancel (Nat.pos_of_ne_zero h0),pow_succ]
  have bo:(X-C x)^(k-1)∣p.derivative:=by
   rw[hq,derivative_mul,derivative_pow]
   refine dvd_add ?_ ?_
   ·refine ⟨C (k:F)*(X-C x).derivative*q,?_⟩
    ring
   ·rw[bq]
    exact ⟨(X-C x)*q.derivative,by ring⟩
  exact (Polynomial.le_rootMultiplicity_iff hp').mpr bo
theorem kzo (p:F[X]) (x:F)
  (hp:p≠0) (h1:p.rootMultiplicity x=1):
  p.derivative.rootMultiplicity x=0:=by
 have bo:(X-C x)^1∣p:=h1 ▸ pow_rootMultiplicity_dvd p x
 rw[pow_one] at bo
 rcases bo with ⟨q,hq⟩
 have bt:q.eval x≠0:=by
  intro hqz
  have bq:X-C x∣q:=dvd_iff_isRoot.mpr hqz
  have h2:(X-C x)^2∣p:=by
   rw[hq,sq]
   exact mul_dvd_mul_left _ bq
  have hle:=(Polynomial.le_rootMultiplicity_iff hp).mpr h2
  omega
 have bu:p.derivative.eval x≠0:=by
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
  exact bt
 exact Polynomial.rootMultiplicity_eq_zero bu
theorem u08 (u:F) (hu:u≠0) (x:F):
  (C u).rootMultiplicity x=0:=
 Polynomial.rootMultiplicity_eq_zero (by simpa using hu)
private theorem aw [CharP F 2] (p:F[X]) (x:F)
  (hp:p≠0) (bq:p.IsRoot x) (bo:p.derivative.eval x≠0):
  p.rootMultiplicity x=1:=by
 have hge:1<=p.rootMultiplicity x:=(rootMultiplicity_pos hp).mpr bq
 have hle:p.rootMultiplicity x<=1:=by
  by_contra hgt
  have h2:(X-C x)^2∣p:=
   (pow_dvd_pow _ (by omega:2<=p.rootMultiplicity x)).trans (pow_rootMultiplicity_dvd p x)
  rcases h2 with ⟨q,hq⟩
  apply bo
  rw[hq,derivative_mul,ur4,zero_mul,zero_add,
   eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow (by decide),zero_mul]
 omega
end PolyHelpers
theorem kzd:Ndom≠0:=by
 obtain ⟨bo,hμn,_⟩:=ucP.ue4
 intro z
 have hz:Ndom.derivative=0:=by rw[z,derivative_zero]
 exact hμn (C_eq_zero.mp (bo.symm.trans hz))
theorem uup (i:I):
  (Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))=1:=by
 have bt:Ndom.map ι≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr kzd
 have bq:(Ndom.map ι).IsRoot (ι (BinaryIRSProfile.domain i)):=by
  rw[IsRoot,eval_map_apply,ucP.ujw i,map_zero]
 have bo:(Ndom.map ι).derivative.eval (ι (BinaryIRSProfile.domain i))≠0:=by
  obtain ⟨bu,hμn,_⟩:=ucP.ue4
  rw[derivative_map,bu,Polynomial.map_C,eval_C]
  exact fun z=> hμn (ι.injective (z.trans (map_zero ι).symm))
 exact aw (Ndom.map ι) _ bt bq bo
theorem u5P (x:L)
  (away: ∀ i:I,ι (BinaryIRSProfile.domain i)≠x):
  (Ndom.map ι).rootMultiplicity x=0:=
 Polynomial.rootMultiplicity_eq_zero (ucP.u0m x away)
theorem u8D {p:K[X]} {x₀:K} {n:ℕ}
  (bq:(X-C (x₀^2))^n∣p):
  (X-C (ι x₀))^(2*n)∣(p.comp (X^2)).map ι:=by
 rcases bq with ⟨q,hq⟩
 have bo:p.comp (X^2)=(X-C x₀)^(2*n)*q.comp (X^2):=by
  rw[hq,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  have hsq:X^2-C (x₀^2)=(X-C x₀)^2:=by
   rw[CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_pow_char _ _ 2,map_pow]
  rw[hsq,← pow_mul]
 rw[bo,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
  Polynomial.map_C]
 exact dvd_mul_right _ _
theorem kzs (D:ubN) (mid:D.gj 1=0)
  (i:I) (hk:D.k i=3):
  (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
 set x:=BinaryIRSProfile.domain i
 set y:=D.y i
 have bo:=(D.unm i).2 0 4 (by omega)
 change ((YKV x y D.f1).coeff 4).coeff 0=0 at bo
 have hshift:YKV x y D.f1 =
   C ((D.gj 2).comp (C x+X))*X^4 +
   C ((D.gj 2*(C y)^4+D.gj 0).comp (C x+X)):=by
  have t:(C (C y)+X:Jas K)^4=(C (C y))^4+X^4:=a7 _ _
  rw[kzj D mid,uwC,ukZ,YMv,uoE,
   YMy,t,YMv,mul_add]
  simp only[← map_pow,← map_mul,add_comp,mul_comp,C_comp]
  rw[map_add]
  ring
 rw[hshift,coeff_add,coeff_C_mul_X_pow,ite_eq_left rfl,coeff_C,
  ite_eq_right (by decide:(4:ℕ)≠0),add_zero] at bo
 simpa [Polynomial.coeff_zero_eq_eval_zero,eval_comp] using bo
theorem kzq (D:ubN) (mid:D.gj 1=0)
  (i:I) (bo:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0):
  (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
 have hc:=congrArg (fun p:K[X]=> p.coeff 4) bo
 rw[kzj D mid] at hc
 simpa [coeff_add,coeff_C_mul_X_pow,coeff_C] using hc
private theorem aA {F:Type*} [Field F]
  (Res a C₀ L₀ B W:F[X]) (x:F) (ℓ b:ℕ)
  (bt:Res≠0) (bC:Res=a*(a*L₀+C₀*B)^4+C₀*W^4)
  (hL:(X-C x)^ℓ∣L₀) (hB:(X-C x)^b∣B):
  min (5*a.rootMultiplicity x+4*ℓ)
   (min (a.rootMultiplicity x+4*C₀.rootMultiplicity x+4*b)
    (C₀.rootMultiplicity x+4*W.rootMultiplicity x))<=
   Res.rootMultiplicity x:=by
 set A₀:=a.rootMultiplicity x
 set C₀m:=C₀.rootMultiplicity x
 set m:=W.rootMultiplicity x
 have bA:(X-C x)^A₀∣a:=pow_rootMultiplicity_dvd a x
 have bx:(X-C x)^C₀m∣C₀:=pow_rootMultiplicity_dvd C₀ x
 have bE:(X-C x)^m∣W:=pow_rootMultiplicity_dvd W x
 have bG:(X-C x)^(A₀+ℓ)∣a*L₀:=by rw[pow_add];exact mul_dvd_mul bA hL
 have bH:(X-C x)^(C₀m+b)∣C₀*B:=by rw[pow_add];exact mul_dvd_mul bx hB
 set t:=min (A₀+ℓ) (C₀m+b)
 have bB:(X-C x)^t∣a*L₀+C₀*B:=
  dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans bG)
   ((pow_dvd_pow _ (min_le_right _ _)).trans bH)
 have bu:(X-C x)^(A₀+4*t)∣a*(a*L₀+C₀*B)^4:=by
  rw[pow_add,mul_comm 4 t,pow_mul]
  exact mul_dvd_mul bA (pow_dvd_pow_of_dvd bB 4)
 have bq:(X-C x)^(C₀m+4*m)∣C₀*W^4:=by
  rw[pow_add,mul_comm 4 m,pow_mul]
  exact mul_dvd_mul bx (pow_dvd_pow_of_dvd bE 4)
 set bound:=min (5*A₀+4*ℓ) (min (A₀+4*C₀m+4*b) (C₀m+4*m))
 have bD:bound<=A₀+4*t:=by dsimp[bound,t];omega
 have bF:bound<=C₀m+4*m:=by dsimp[bound];omega
 have bo:(X-C x)^bound∣Res:=by
  rw[bC]
  exact dvd_add ((pow_dvd_pow _ bD).trans bu) ((pow_dvd_pow _ bF).trans bq)
 exact (Polynomial.le_rootMultiplicity_iff bt).mpr bo
theorem kzg {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (y:K) (x:L) (ℓ b:ℕ)
  (hL:(X-C x)^ℓ∣((D.A0sh y 0).comp (X^2)).map ι)
  (hB:(X-C x)^b∣((D.A0sh y 2).comp (X^2)).map ι):
  min (5*((D.gj 2).map ι).rootMultiplicity x+4*ℓ)
   (min (((D.gj 2).map ι).rootMultiplicity x +
      4*((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x+4*b)
      (((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x +
      4*((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x))<=
   (D.ResY.map ι).rootMultiplicity x:=by
 have bq:=(uoi S mid y).2.2.2.2.2
 have bo:D.ResY.map ι =
   ((D.gj 2).map ι) *
    (((D.gj 2).map ι)*(((D.A0sh y 0).comp (X^2)).map ι) +
     ((D.gj 0+D.gj 2*C (y^4)).map ι)*(((D.A0sh y 2).comp (X^2)).map ι))^4 +
   ((D.gj 0+D.gj 2*C (y^4)).map ι)*((D.gj 2*D.gj 0).derivative.map ι)^4:=by
  have e:=congrArg (Polynomial.map ι) bq
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow] using e
 exact aA (D.ResY.map ι) ((D.gj 2).map ι)
  ((D.gj 0+D.gj 2*C (y^4)).map ι) (((D.A0sh y 0).comp (X^2)).map ι)
  (((D.A0sh y 2).comp (X^2)).map ι) ((D.gj 2*D.gj 0).derivative.map ι) x ℓ b
  ((Polynomial.map_ne_zero_iff ι.injective).mpr D.ResY_ne_zero) bo hL hB
theorem kzt (A₀ C₀ m:ℕ) (hm_ge:A₀+C₀-1<=m)
  (hmod:m % 4=(2*A₀) % 4) (h1:A₀+C₀=1->m=0):
  A₀<=min (5*A₀) (min (A₀+4*C₀) (C₀+4*m)):=by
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
theorem kzu (A₀ C₀ m:ℕ) (hm_ge:A₀+C₀-1<=m):
  A₀<=min (5*A₀) (min (A₀+4*C₀) (C₀+4*m))+1:=by
 omega
theorem kzv (A₀ C₀ m:ℕ) (hC:1<=C₀) (hm_ge:A₀+C₀-1<=m)
  (hmod:m % 4=(2*A₀+2) % 4) (h1:A₀+C₀=1->m=0):
  A₀+4<=min (5*A₀+8) (min (A₀+4*C₀) (C₀+4*m)):=by
 by_cases hA:A₀=0
 ·subst hA
  by_cases hC1:C₀=1
  ·subst hC1
   have:=h1 rfl
   omega
  ·omega
 ·omega
theorem kzw (A₀ C₀ m:ℕ) (hC:3<=C₀) (hm_ge:A₀+C₀-1<=m)
  (hmod:m % 4=(2*A₀+2) % 4):
  A₀+11<=min (5*A₀+16) (min (A₀+4*C₀) (C₀+4*m)):=by
 omega
theorem kzx (A₀ C₀ m:ℕ) (hA:1<=A₀) (hC:3<=C₀)
  (hm_ge:A₀+C₀-1<=m) (hmod:m % 4=(2*A₀+2) % 4):
  A₀+12<=min (5*A₀+16) (min (A₀+4*C₀) (C₀+4*m)):=by
 omega
theorem kzy (A₀ C₀ m:ℕ) (hA:1<=A₀) (hC:5<=C₀)
  (hm_ge:A₀+C₀-1<=m) (hmod:m % 4=(2*A₀+2) % 4):
  A₀+27<=min (5*A₀+24) (min (A₀+4*C₀+8) (C₀+4*m)):=by
 omega
theorem kzl {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (B:Finset L) (common: ∀ x∈B,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x)/\
   ((D.gj 2).map ι).eval x=0/\((D.gj 0).map ι).eval x=0):
  2097176+16*D.n3+nativeExceptional D+4*B.card<=
   8*(D.W_F-5242874)+12*D.n0+7*D.n1:=by
 obtain ⟨μ,d,r,hμn,cU,cO,bN⟩:=iO S mid R T normal
 have cw:(D.gj 2*D.gj 0).derivative≠0:=(uoi S mid 0).2.2.1
 have bo: ∀ p:K[X],p≠0->p.map ι≠0:=
  fun p hp=> (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have bB: ∀ x:L,
   ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x % 4 =
    (2*((D.gj 2).map ι).rootMultiplicity x+2*(Ndom.map ι).rootMultiplicity x) % 4:=by
  intro x
  have hM:=congrArg (Polynomial.map ι) bN
  simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] at hM
  have dj:=congrArg (fun p:L[X]=> p.rootMultiplicity x) hM
  have cH:(D.gj 2*D.gj 0).derivative.map ι≠0:=bo _ cw
  have cN:(d.map ι)^4≠0:=pow_ne_zero 4 (bo d cU)
  have hμL:ι μ≠0:=fun z=> hμn (ι.injective (z.trans (map_zero ι).symm))
  have bE:C (ι μ)≠0:=C_ne_zero.mpr hμL
  have bH:((D.gj 2).map ι)^2≠0:=pow_ne_zero 2 (bo _ D.ucc)
  have bQ:(Ndom.map ι)^2≠0:=pow_ne_zero 2 (bo Ndom kzd)
  have cP:(r.map ι)^4≠0:=pow_ne_zero 4 (bo r cO)
  rw[rootMultiplicity_mul (mul_ne_zero cH cN),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero bE bH) bQ) cP),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero bE bH) bQ),
   rootMultiplicity_mul (mul_ne_zero bE bH),
   uiK _ (bo d cU),
   uiK _ (bo _ D.ucc),
   uiK _ (bo Ndom kzd),
   uiK _ (bo r cO),
   u08 _ hμL,zero_add] at dj
  omega
 have bq: ∀ (y:K) (x:L),
   ((D.gj 2).map ι).rootMultiplicity x +
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x-1<=
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x/\
   (((D.gj 2).map ι).rootMultiplicity x +
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x=1 →
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x=0):=by
  intro y x
  have di:=(uoi S mid y).2.1
  have cF:=(uoi S mid y).2.2.2.1
  have cQ:(D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι≠0:=
   bo _ (mul_ne_zero D.ucc cF)
  have bF:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).rootMultiplicity x =
    ((D.gj 2).map ι).rootMultiplicity x+((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x:=by
   rw[Polynomial.map_mul,
    rootMultiplicity_mul (mul_ne_zero (bo _ D.ucc) (bo _ cF))]
  have bW:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).derivative =
    (D.gj 2*D.gj 0).derivative.map ι:=by
   rw[derivative_map,di]
  refine ⟨?_,?_⟩
  ·rw[← bF,← bW]
   exact kzr _ x (bW.symm ▸ bo _ cw)
  ·intro h1
   rw[← bW]
   exact kzo _ x cQ (bF.trans h1)
 let node:I ↪ L:=⟨fun i=> ι (BinaryIRSProfile.domain i),
  fun _ _ e=> BinaryIRSProfile.domain.injective (ι.injective e)⟩
 let orig:Finset L:=(Finset.univ:Finset I).map node
 let ext:Finset L:=((D.gj 2).map ι).roots.toFinset \ orig
 let U:Finset L:=orig ∪ ext
 have bI:Disjoint orig ext:=Finset.disjoint_sdiff
 have bO:((D.gj 2).map ι).roots.toFinset ⊆ U:=by
  intro x hx
  by_cases h:x∈orig
  ·exact Finset.mem_union_left _ h
  ·exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
 have sub:B ⊆ ext:=by
  intro x hx
  obtain ⟨away,ax,_⟩:=common x hx
  refine Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr
   ((mem_roots (bo _ D.ucc)).mpr ax),?_⟩
  intro hin
  obtain ⟨i,_,eq⟩:=Finset.mem_map.mp hin
  exact away i eq
 have cT: ∀ x∈ext,((D.gj 2).map ι).rootMultiplicity x+(if x∈B then 4 else 0)<=
   (D.ResY.map ι).rootMultiplicity x:=by
  intro x hx
  have ci: ∀ i:I,ι (BinaryIRSProfile.domain i)≠x:=by
   intro i hi
   exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have bu:=bB x
  rw[u5P x ci,mul_zero,add_zero] at bu
  obtain ⟨bt,h1⟩:=bq 0 x
  have bx:=kzg S mid 0 x 0 0 (by simp) (by simp)
  by_cases hb:x∈B
  ·rw[if_pos hb]
   obtain ⟨_,ax,cx⟩:=common x hb
   have apos:=(rootMultiplicity_pos (bo _ D.ucc)).mpr ax
   have cp:0<((D.gj 0+D.gj 2*C ((0:K)^4)).map ι).rootMultiplicity x:=by
    apply (rootMultiplicity_pos (bo _ (uoi S mid 0).2.2.2.1)).mpr
    simpa [Polynomial.IsRoot] using cx
   omega
  ·rw[if_neg hb,add_zero]
   exact (kzt _ _ _ bt bu h1).trans (by simpa using bx)
 let exc (i:I):Prop:=
  D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 let floor (i:I):ℕ:=
  if D.k i=0 then 0
  else if D.k i=1 then 4
  else if D.k i=2 then (if exc i then 12 else 11)
  else 27
 let bump (i:I):ℕ:=if D.k i=0 then 1 else 0
 have cj: ∀ i:I,
   ((D.gj 2).map ι).rootMultiplicity (node i)+floor i<=
    (D.ResY.map ι).rootMultiplicity (node i)+bump i:=by
  intro i
  have bu:=bB (node i)
  change ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity (node i) % 4 =
    (2*((D.gj 2).map ι).rootMultiplicity (node i) +
     2*(Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))) % 4 at bu
  rw[uup i,mul_one] at bu
  obtain ⟨bt,h1⟩:=bq (D.y i) (node i)
  have bA:node i=ι (BinaryIRSProfile.domain i):=rfl
  have hL:(X-C (node i))^(2*D.k i)∣((D.A0sh (D.y i) 0).comp (X^2)).map ι:=by
   rw[bA]
   simpa only [Fin.val_zero,Nat.sub_zero] using
    u8D (D.upQ i 0).1
  have hB:(X-C (node i))^(2*(D.k i-2))∣((D.A0sh (D.y i) 2).comp (X^2)).map ι:=
   u8D (D.upQ i 2).1
  have bx:=kzg S mid (D.y i) (node i) (2*D.k i) (2*(D.k i-2)) hL hB
  have bK:(X-C (node i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
   have bP:=u2U D mid i
   have cW:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
    rw[← map_pow];ring
   rw[cW] at bP
   have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) bP
   rw[bA]
   simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
  have cy:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
   bo _ (uoi S mid (D.y i)).2.2.2.1
  have bG:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (node i):=
   (Polynomial.le_rootMultiplicity_iff cy).mpr bK
  have hcap:=cap i
  have bM:D.k i=0\/D.k i=1\/D.k i=2\/D.k i=3:=by omega
  rcases bM with hk|hk|hk|hk
  ·simp only[floor,bump,hk,↓reduceIte,add_zero]
   have ha:=kzu _ _ _ bt
   rw[hk] at bx
   omega
  ·simp only[floor,bump,hk,show (1:ℕ)≠0 by decide,↓reduceIte,add_zero]
   rw[hk] at bx bG
   have ha:=kzv _ _ _ (by omega) bt bu h1
   omega
  ·simp only[floor,bump,hk,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,
    ↓reduceIte,add_zero]
   rw[hk] at bx bG
   by_cases he:exc i
   ·simp only[he,↓reduceIte]
    have c9:((D.gj 2).map ι).IsRoot (node i):=by
     rw[IsRoot,bA,eval_map_apply,kzq D mid i he.2,map_zero]
    have bJ:1<=((D.gj 2).map ι).rootMultiplicity (node i):=
     (rootMultiplicity_pos (bo _ D.ucc)).mpr c9
    have ha:=kzx _ _ _ bJ (by omega) bt bu
    omega
   ·simp only[he,↓reduceIte]
    have ha:=kzw _ _ _ (by omega) bt bu
    omega
  ·simp only[floor,bump,hk,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,
    show (3:ℕ)≠2 by decide,↓reduceIte,add_zero]
   rw[hk] at bx bG
   have c9:((D.gj 2).map ι).IsRoot (node i):=by
    rw[IsRoot,bA,eval_map_apply,kzs D mid i hk,map_zero]
   have bJ:1<=((D.gj 2).map ι).rootMultiplicity (node i):=
    (rootMultiplicity_pos (bo _ D.ucc)).mpr c9
   have ha:=kzy _ _ _ bJ (by omega) bt bu
   omega
 have hOrigSum:
   (∑ x∈orig,((D.gj 2).map ι).rootMultiplicity x)+(∑ i:I,floor i)<=
    (∑ x∈orig,(D.ResY.map ι).rootMultiplicity x)+(∑ i:I,bump i):=by
  simp only[orig,Finset.sum_map,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=> cj i)
 have bD:=Finset.sum_le_sum cT
 rw[Finset.sum_add_distrib,← Finset.sum_filter,
   show ext.filter (fun x=> x∈B)=B from
    Finset.ext (fun x=> by simp only[Finset.mem_filter];exact ⟨And.right,fun h=> ⟨sub h,h⟩⟩),
   Finset.sum_const,smul_eq_mul] at bD
 have bV:
   (∑ x∈U,((D.gj 2).map ι).rootMultiplicity x)+(∑ i:I,floor i)+4*B.card<=
    (∑ x∈U,(D.ResY.map ι).rootMultiplicity x)+(∑ i:I,bump i):=by
  rw[Finset.sum_union bI,Finset.sum_union bI]
  omega
 have cm:(∑ x∈U,((D.gj 2).map ι).rootMultiplicity x)=(D.gj 2).natDegree:=by
  rw[ujo _ _ bO,natDegree_map_eq_of_injective ι.injective]
 have hRdeg:(∑ x∈U,(D.ResY.map ι).rootMultiplicity x)<=D.ResY.natDegree:=by
  have h:=uj9 (D.ResY.map ι) U
  rwa [natDegree_map_eq_of_injective ι.injective] at h
 have bC:=D.uAGZ
 have bZ:(∑ i:I,bump i)=D.n0:=by
  unfold bump ubN.n0
  rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 have bL:(∑ i:I,floor i) =
   4*D.n1+11*D.n2+nativeExceptional D+27*D.n3:=by
  have cZ: ∀ i∈(Finset.univ:Finset I),floor i =
    (if D.k i=1 then 4 else 0)+(if D.k i=2 then 11 else 0) +
    (if exc i then 1 else 0)+(if 3<=D.k i then 27 else 0):=by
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
  rw[Finset.sum_congr rfl cZ]
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one]
  unfold ubN.n1 ubN.n2 ubN.n3 nativeExceptional
  dsimp only[exc]
  ring
 have cq:=D.n_sum_eq_N
 have cB:=D.hWF_lo
 change D.n0+D.n1+D.n2+D.n3=2097152 at cq
 change 5*1048575<=D.W_F+1 at cB
 change D.ResY.natDegree<=8*D.W_F-20*1048575+4+(D.gj 2).natDegree at bC
 rw[cm,bZ,bL] at bV
 omega
theorem kzD {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  2097176+16*D.n3+nativeExceptional D<=
   8*(D.W_F-5242874)+12*D.n0+7*D.n1:=by
 simpa using kzl S mid cap R T normal ∅ (by simp)
end ProximityPrize.SubmissionBinaryLower.uqc
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck ucz ucK udC
open ucV BCHKSSubstitutionVanish
open udH uda
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R:Type*} [Fintype I] [DecidableEq I] [Fintype R]
private theorem aB {J:Type*} [Fintype J] [DecidableEq J]
  (base extra boost A W:ℕ) (pos:0< base) (ap:0< A)
  (R T Az:Finset J) (m b:J->ℕ)
  (hm: ∀ i,m i=base+(if i∈R then extra else 0)+(if i∈T then boost else 0))
  (hb: ∀ i,b i=if i∈R then extra else 0)
  (Wcap:W<=2*(base*A+extra*R.card+boost*T.card)-1)
  (many:A<=Az.card) (forced:T⊆Az):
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
  W<=2*(base*A+extra*R.card+boost*T.card)-1:=Wcap
  _<2*(base*A+extra*R.card+boost*T.card):=by
   apply Nat.sub_lt _ (by decide)
   positivity
  _<=2*(base*Az.card+extra*R.card+boost*T.card):=
   Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left base many) _) _)
  _=_:=by ring
theorem uxF {w W WF s q T H J:ℕ} (hw:1< w) (hs:1<=s) (hH:H<=T)
  (x:I↪K) (y:I->K[X]) (hy: ∀ i,(y i).natDegree<=q)
  (k m b:I->ℕ) (reg:R->I) (br:R->ℕ)
  (marks: ∀ i,b i≠0-> ∃ r,reg r=i/\br r=b i)
  (R₀ T₀:Finset I) (base extra boost A:ℕ) (pos:0< base) (ap:0< A)
  (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
  (hm: ∀ i,m i=base+(if i∈R₀ then extra else 0)+(if i∈T₀ then boost else 0))
  (hb: ∀ i,b i=if i∈R₀ then extra else 0)
  (Wcap:W<=2*(base*A+extra*R₀.card+boost*T₀.card)-1)
  (fc:Jsx w WF 1->K[X]) (F:Jf9 (Polynomial K))
  (bt:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (bo:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (fweight:wdeg w F<=WF) (bu:w-1<=WF)
  (bq:Irreducible (kd2 F)) (total:JXy F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (ord: ∀ i,JsG (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\JQK (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (YMB (m i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w W s q T J)+
    (∑ i,Fintype.card (YMB (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=Fintype.card R*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   ucT.Weighted.ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1))/\
   (∀ i,resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
   ∀ z∉E,∀ (P:K[X]) (Az:Finset I),P.natDegree<=w->Jsy (ubu F z) P=0 →
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) →
    A<=Az.card->T₀⊆Az →
    triEval Q z P=0:=by
 let JB:=W/(w-1)
 have exRows:Fintype.card (yRD Empty s JB T H Empty.elim)=0:=by
  simp only[yRD,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (yR7 Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[yR7,Fintype.card_sigma,Fintype.sum_empty]
 have bx:
   (∑ i,Fintype.card (YMB (m i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (yRD Empty s JB T H Empty.elim)+
    Fintype.card (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w W s q T J)+
    (∑ i,Fintype.card (YMB (m i-k i) (s-1) q (T-H)))+
    Fintype.card (yR7 Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I) br Empty.elim fc F bt height bo slope inv bq total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) bx
 have deg:=uq4 F (source q T u) s J (fdeg 0) quartic.le td
 obtain ⟨Q',E,qn,qd,ec,zd,wt,ordQ,cap⟩:=urR hw hs x y reg (Empty.elim:Empty->I)
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F bt height bo slope inv fweight bu quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
 refine ⟨Q',E,qn,qd,ec,zd,wt,ordQ,?_⟩
 intro z hz P Az pd root fit many forced
 have load:=aB base extra boost A W pos ap R₀ T₀ Az m b hm hb Wcap many forced
 exact cap z hz P Az pd root fit load
end ProximityPrize.SubmissionBinaryLower.udj
section
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def A6430:ℕ:=1476900
end ProximityPrize.SubmissionBinaryLower.ueX
end
namespace ProximityPrize.SubmissionBinaryLower.uBQ3
open udR ucF
open udH (diagonalTop)
set_option maxHeartbeats 1500000
end ProximityPrize.SubmissionBinaryLower.uBQ3
end
end UnitGroupOfExteriorGraphCapture6411
section UnitGroupOfGateMiddle41
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem aC:
  JrG 1048575 1154 13017 1155 =
   ![667590,513599240,0,538547066283380,0x6787149aa32890b,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aD:
  JrG 1048575 1154 13017 13017 =
   ![14362269,97547250260,0,0x16b643608e47f7c,0x303c1592ebae548a2c,0,0,0]:=by
 apply udB 1048575 1154 13017 1155 5931 0 1154 0 1155 0 0 (by decide) _ _ aC
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aF:
  moments 1048575 1154 13017 =
   (14362269,97547250260,0x16b643608e47f7c,0x303c1592ebae548a2c):=by
 rw[uj1,aD];rfl
private theorem aG:
  JrG 1048575 1153 13012 1154 =
   ![666435,512266370,0,537149452789565,0x672b669b2f7951d,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aH:
  JrG 1048575 1153 13012 13012 =
   ![14344638,97388142082,0,0x16acc794e43d194,0x30232e08f07a5d44a4,0,0,0]:=by
 apply udB 1048575 1153 13012 1154 5929 0 1153 0 1154 0 0 (by decide) _ _ aG
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aI:
  moments 1048575 1153 13012 =
   (14344638,97388142082,0x16acc794e43d194,0x30232e08f07a5d44a4):=by
 rw[uj1,aH];rfl
private theorem a9:
  Jcl 4621 1154=21834650529/\JQS 4621 1154=76023835468735:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ai:
  Jcl 4621 1153=21817959620/\JQS 4621 1153=75957791221237:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aj:
  Jcl 4620 1153=21807964254/\JQS 4620 1153=75908538366816:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ak:
  Jcl 4619 1153=21797971195/\JQS 4619 1153=75859306829075:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem al:
  Jcl 5917 1154=36739739817/\JQS 5917 1154=0x9115792b454f:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem am:
  Jcl 5914 1153=36671937155/\JQS 5914 1153=0x90bcde2379c8:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] Jcl JQS
def fQ (n₃:ℕ):ℕ:=2*(4621*A6430+1296*n₃)-1
noncomputable def fD {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4621+if i∈three f then 1296 else 0
def utg (q T H m k:ℕ):ℤ:=
 (Jcl m 1154:ℤ)*(T+1)-q*JQS m 1154 -
  ((Jcl (m-k) 1153:ℤ)*((T:ℤ)-H+1)-q*JQS (m-k) 1153)
def fM (q T H:ℕ) (n₀ n₁ n₃:ℤ):ℤ:=
 let c:=utg q T H 4621 2
 2097152*c+n₀*(utg q T H 4621 0-c) +
  n₁*(utg q T H 4621 1-c)+n₃*(utg q T H 5917 3-c)
def fH (q:ℕ) (W WF:ℤ) (H:ℕ) (n₀ n₁ n₃:ℤ):ℤ:=
 let T:=1451288316*q
 ((W+1)*(((T:ℤ)+1)*14362269-q*97547250260) -
  (((T:ℤ)+1)*0x16b643608e47f7c-q*0x303c1592ebae548a2c)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*14344638-q*97388142082) -
  (((T:ℤ)-H+1)*0x16acc794e43d194-q*0x30232e08f07a5d44a4)) -
 2*fM q T H n₀ n₁ n₃
def fW (q:ℕ) (upper:Bool) (t n₀ n₁ n₃:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x17b2e9e56eacc2f47f4+0x49f5f58558aec4*t+0xce1ed35f359d86*n₀+0x670c5e253e7914*n₁ -0x5551268eaf2d2a*n₃
  else
   -0x17b2d59a6cafb19e928+0x49f5f5616fa598*t+0xce1ed2fb21af92*n₀+0x670c5df335fc98*n₁ -0x5550ddde05e04a*n₃
 else
  if upper=false then
   -0x2f65d3ca973780d4b26+0x93ebeb09d67bca*t+0x19c3da6bc093b7a*n₀+0xce18bc494bfb62*n₁ -0xaaa24d1c61dd34*n₃
  else
   -0x2f65ab34933d5e28d8e+0x93ebeac2046972*t+0x19c3da5f3e15f92*n₀+0xce18bbe53b026a*n₁ -0xaaa1bbbb0f4374*n₃
theorem gW (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t n₀ n₁ n₃:ℤ):
  fH q (9242*A6430-1+2592*n₃) (t+5242874)
   ((if upper then 42 else 0)*q) n₀ n₁ n₃ =
  fW q upper t n₀ n₁ n₃:=by
 rcases hq with rfl|rfl<;>cases upper <;>
  norm_num[fH,fW,fM,utg,A6430,
   a9.1,a9.2,ai.1,ai.2,
   aj.1,aj.2,ak.1,ak.2,
   al.1,al.2,am.1,am.2] <;>
  ring
private theorem aJ (q:ℕ) (W WF:ℤ) (H:ℕ) (n₀ n₁ n₃:ℤ)
  (hp:0<q) (hi:H<=42*q)
  (p0:0<fH q W WF 0 n₀ n₁ n₃)
  (p1:0<fH q W WF (42*q) n₀ n₁ n₃):
  0<fH q W WF H n₀ n₁ n₃:=by
 have eq:(42*(q:ℤ))*fH q W WF H n₀ n₁ n₃ =
   ((42*(q:ℤ))-H)*fH q W WF 0 n₀ n₁ n₃ +
   (H:ℤ)*fH q W WF (42*q) n₀ n₁ n₃:=by
  unfold fH fM utg
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*fH q W WF H n₀ n₁ n₃<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a|a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def gB (q:ℕ) (t n₀ n₁ n₃:ℤ):Prop:=
 0<fW q false t n₀ n₁ n₃ /\
 0<fW q true t n₀ n₁ n₃
theorem iP (q:ℕ) (hq:q=1\/q=2)
  (t n₀ n₁ n₃:ℕ) (hv:n₃<=93013) (vn:n₃<=t)
  (bo: ¬gB q t n₀ n₁ n₃):
  t+5242874<=5686500/\n₀+n₁<=265000:=by
 have hbase:1000*t+1392*(n₀+n₁)<=336041000+1153*n₃:=by
  unfold gB at bo
  push Not at bo
  by_cases h0:0<fW q false t n₀ n₁ n₃
  ·have h1:=bo h0
   rcases hq with rfl|rfl<;>unfold fW at h1<;>omega
  ·have h1:fW q false t n₀ n₁ n₃<=0:=le_of_not_gt h0
   rcases hq with rfl|rfl<;>unfold fW at h1<;>omega
 omega
def kzz (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ Q:Jas (Polynomial K),Q≠0/\Q.natDegree<=17632/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=1451336784*q)/\
  ubm Q wY<=19456856179/\
  (∀ z∈S,BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4621:ℤ)*((Az z).card-(A6430:ℤ))<=103860000)
private theorem aK {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,utg q T H (fD f i) (f.k i)) =
   fM q T H (count f.k 0) (count f.k 1) (count f.k 3):=by
 let c:=utg q T H 4621 2
 have term (i:I):
   utg q T H (fD f i) (f.k i) =
   c+(if f.k i=0 then utg q T H 4621 0-c else 0) +
    (if f.k i=1 then utg q T H 4621 1-c else 0) +
    (if f.k i=3 then utg q T H 5917 3-c else 0):=by
  have hk:=kcap i
  interval_cases h:f.k i<;>simp[fD,three,h,c]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,fM,c]
 rfl
private theorem aL (W q T:ℕ) (h:1048575*13016<=W) (r:q*13016<=T+1):
  (YQd 1048575 W 1154 q T 13016 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*14362269-q*97547250260) -
    (((T:ℤ)+1)*0x16b643608e47f7c-q*0x303c1592ebae548a2c):=by
 have ss:=ulF 1048575 W 1154 q T 13016 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[aF] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem aM (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*13011<=W-WF) (r:q*13011<=T-H+1):
  (YQd 1048575 (W-WF) 1153 q (T-H) 13011 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*14344638-q*97388142082) -
    (((T:ℤ)-H+1)*0x16acc794e43d194-q*0x30232e08f07a5d44a4):=by
 have cs:=ulF 1048575 (W-WF) 1153 q (T-H) 13011 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[aI] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem aN (wf n₃:ℕ) (hwf:wf<=5872020):
  1048575*13016<=2*(4621*1476900+1296*n₃)-1/\
  1048575*13011<=2*(4621*1476900+1296*n₃)-1-wf/\
  wf<=2*(4621*1476900+1296*n₃)-1:=by
 omega
theorem kzE {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5872020)
  (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
  (vCap:(three f).card<=93013) (vn:count f.k 3<=f.WF-5242874)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (van: ∀ z∈S,Jsy (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A6430<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<=90000):
  kzz u₀ u₁ q S P Az\/
   (f.WF<=5686500/\count f.k 0+count f.k 1<=265000):=by
 have bx:(three f).card=count f.k 3:=rfl
 by_cases hpass:gB q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
 ·left
  let H:=mixed q f.F
  let T:=1451288316*q
  let W:=fQ (three f).card
  have bq:(W:ℤ)=9242*A6430-1+2592*((count f.k 3:ℕ):ℤ):=by
   dsimp only[W,fQ,A6430]
   rw[bx]
   omega
  have bt:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have bN:0<fH q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3):=by
   have he:=gW q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
   rw[ite_eq_right Bool.false_ne_true,zero_mul,← bq,bt] at he
   exact he.symm ▸ hpass.1
  have bO:0<fH q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3):=by
   have he:=gW q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
   rw[ite_eq_left rfl,← bq,bt] at he
   exact he.symm ▸ hpass.2
  have bu:0<fH q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3):=
   aJ q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3)
    (by rcases hq with rfl|rfl<;>decide) height bN bO
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  obtain ⟨bK,bH,bL⟩:=aN f.WF (three f).card wfHi
  have bW:q*13016<=T+1:=by rcases hq with rfl|rfl<;>decide
  have hrc:q*13011<=T-H+1:=by rcases hq with rfl|rfl<;>omega
  have hloc (i:I):
    utg q T H (fD f i) (f.k i) =
     (Fintype.card (YMB (fD f i) 1154 q T):ℤ) -
      Fintype.card (YMB (fD f i-f.k i) 1153 q (T-H)):=by
   have hd:fD f i<=5917:=by unfold fD;split_ifs<;>omega
   have bP:q*(1154+2*fD f i)<=T+1:=by rcases hq with rfl|rfl<;>omega
   have bM:q*(1153+2*(fD f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (fD f i) (f.k i)
    rcases hq with rfl|rfl<;>omega
   have a:=udb (fD f i) 1154 q T bP
   have b:=udb (fD f i-f.k i) 1153 q (T-H) bM
   unfold utg
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(uki wY W 1154 q T 13016 (by decide) bK).1
  have hhigh:=(uki wY (W-f.WF) 1153 q (T-H) 13011 (by decide) bH).2
  have bQ:=aL W q T bK bW
  have c9:=aM W f.WF q T H bL hT bH hrc
  have bD:
    (∑ i,Fintype.card (YMB (fD f i) 1154 q T)) +
     Fintype.card (JR4 wY (W-wdeg wY f.F) 1153 q (T-H) 13011) <
    Fintype.card (JR4 wY W 1154 q T 13016) +
     ∑ i,Fintype.card (YMB (fD f i-f.k i) 1153 q (T-H)):=by
   rw[f.fw]
   have hlin:(YQd wY (W-f.WF) 1153 q (T-H) 13011 2:ℤ) +
     2*(∑ i,utg q T H (fD f i) (f.k i)) <
     (YQd wY W 1154 q T 13016 1:ℤ):=by
    rw[aK f T H kcap]
    change (YQd 1048575 (W-f.WF) 1153 q (T-H) 13011 2:ℤ)+_ <
     (YQd 1048575 W 1154 q T 13016 1:ℤ)
    rw[bQ,c9]
    unfold fH at bu
    dsimp only[T,H,W] at bu ⊢
    linarith only[bu]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=uxF
   (R:=Fin 0) (w:=wY) (W:=W) (WF:=f.WF) (s:=1154) (q:=q) (T:=T) (H:=H) (J:=13016)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (fD f) (fun _=> 0)
   Fin.elim0 (fun _=> 0) (fun _ h=> (h rfl).elim) ∅ (three f) 4621 0 1296 A6430
   (by decide) (by decide) (fun _ h=> (Finset.notMem_empty _ h).elim)
   (fun i=> by simp[fD]) (fun i=> by simp) (by simp[W,fQ])
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> r.elim0) (fun r=> r.elim0)
   (by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using bD)
  simp only[Fintype.card_fin,zero_mul] at exc
  have bI:E = ∅ :=Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have bF:ubm Q wY<=W+1154*(f.WF-(wY-1)):=by simpa using wt
  have bC:ubm Q wY<=19456856179:=by
   have:W+1154*(f.WF-(wY-1))<=19456856179:=by
    dsimp only[W,fQ,A6430]
    change 2*(4621*1476900+1296*(three f).card)-1+1154*(f.WF-1048574)<=_
    omega
   exact bF.trans this
  have bB: ∀ j a,((Q.coeff j).coeff a).natDegree<=1451336784*q:=by
   intro j a
   have:=zcap j a
   have:T+1154*H<=1451336784*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have bA: ∀ z∈S,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=fun z hz=>
   roots z (by simp[bI]) (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i) (many z hz) (forced z hz)
  have bJ: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4621:ℤ)*((Az z).card-(A6430:ℤ))<=103860000:=by
   intro z hz
   have hsite (i:I):
     (9242:ℤ)+(if i∈three f then (2592:ℤ) else 0) +
      (1154:ℤ)*ucU.charge (f.k i)<=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:resultantOrder (fD f i) (f.k i) 1154<=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
     simpa using ord i
    have hk:=kcap i
    unfold resultantOrder fD at o
    unfold ucU.charge
    rw[min_eq_left hk]
    by_cases hi:i∈three f<;>simp only[hi,ite_true,ite_false,add_zero] at o ⊢ <;>
     interval_cases h:f.k i<;>simp at o ⊢<;>omega
   have bo:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at bo
   simp only[nsmul_eq_mul] at bo
   have bV:=urQ f kcap (Az z)
   have bG:=gap z hz
   rw[← bV] at bG
   have ci:wY-1<=f.WF:=f.lower
   have bE:(ubm Q wY:ℤ)<=
     (9242*A6430-1+2592*((three f).card:ℤ))+1154*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr bF
    push_cast [Nat.cast_sub ci] at this
    rw[bq,← bx,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    exact this
   push_cast at bo ⊢
   linarith only[bo,bE,bG]
  exact ⟨Q,qn,qd.trans (by decide),bB,bC,bA,bJ⟩
 ·right
  have result:=iP q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) vCap vn hpass
  omega
end ProximityPrize.SubmissionBinaryLower.ueX
end
section
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private theorem uvr {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m<=J+s) (hi:b<=m) (n:ℕ) (g:R->ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Jcl JQS
namespace uAZB
private theorem uow:
  JrG 1048575 2482 29400 2483 =
   ![3083886,5102803368,0,5350669490198916,0x8a3ebe89754c0fb7,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aY:
  JrG 1048575 2482 29400 29399 =
   ![69902856,0xf92eb6fea6,0,0xf92ea62d60606be,0x4aaf9056d15aecdbd71,0,0,0]:=by
 apply udB 1048575 2482 29400 2483 13458 0 2482 0 2483 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:
  JrG 1048575 2482 29400 29400 =
   ![69905338,0xf933106724,0,0xf932ff9595da337,0x4ab183ce4fb01100910,0,0,0]:=by
 rw[show (29400:ℕ)=29399+1 by decide,JrM,aY]
 decide +kernel
private theorem uoy:
  moments 1048575 2482 29400 =
   (69905338,0xf933106724,0xf932ff9595da337,0x4ab183ce4fb01100910):=by
 rw[uj1,uox];rfl
private theorem uot:
  JrG 1048575 2481 29395 2482 =
   ![3081403,5096640562,0,5344207328978869,0x8a05c3132c1fa6c9,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aZ:
  JrG 1048575 2481 29395 29394 =
   ![69863531,0xf8ff66bc02,0,0xf8ff55edffc5155,0x4a9e1d431494b1db5a9,0,0,0]:=by
 apply udB 1048575 2481 29395 2482 13456 0 2481 0 2482 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:
  JrG 1048575 2481 29395 29395 =
   ![69866012,0xf903bf8134,0,0xf903aeb2e949acb,0x4aa0105b96194c08475,0,0,0]:=by
 rw[show (29395:ℕ)=29394+1 by decide,JrM,aZ]
 decide +kernel
private theorem uov:
  moments 1048575 2481 29395 =
   (69866012,0xf903bf8134,0xf903aeb2e949acb,0x4aa0105b96194c08475):=by
 rw[uj1,uou];rfl
private theorem aO:
  Jcl 10196 2482=229232414583/\JQS 10196 2482=0x63cee8ff6db9c:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aP:
  Jcl 10196 2481=229150673522/\JQS 10196 2481=0x63c496fb8b6dc:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aQ:
  Jcl 10194 2482=229137336074/\JQS 10194 2482=0x63bfe415e9e4c:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aR:
  Jcl 10193 2481=229008116930/\JQS 10193 2481=0x63ae1280c4f75:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aS:
  Jcl 10425 2482=240250225631/\JQS 10425 2482=0x6aaddd7aea9ff:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aT:
  Jcl 10423 2481=240067014765/\JQS 10423 2481=0x6a93241dd839b:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aU:
  Jcl 10192 2482=229042277425/\JQS 10192 2482=0x63b0e0ae8bfcc:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aV:
  Jcl 10190 2481=228865605005/\JQS 10190 2481=0x6397916a646e4:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aW:
  Jcl 13459 2482=410800799854/\JQS 13459 2482=0xe5739ab403e75:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aX:
  Jcl 13456 2481=410458828632/\JQS 13456 2481=0xe534ad0e191fc:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 20384*A6430+466*(regular f).card+2*236400+6538*(three f).card -
  2*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 10196
 else if f.k i=1 then 10194
 else if f.k i=2 then (if i∈regular f then 10425 else 10192)
 else 13459
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 233 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Jcl m 2482:ℤ)*(T+1)-q*JQS m 2482 -
  ((Jcl (m-k) 2481:ℤ)*((T:ℤ)-H+1)-q*JQS (m-k) 2481)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 10196 0 +
 (n₁:ℤ)*uc6 q T H 10194 1 +
 (nₑ:ℤ)*uc6 q T H 10192 2 +
 (nᵣ:ℤ)*uc6 q T H 10425 2 +
 (n₃:ℤ)*uc6 q T H 13459 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=677022727*q
 ((W+1)*(((T:ℤ)+1)*69905338-q*0xf933106724) -
  (((T:ℤ)+1)*0xf932ff9595da337-q*0x4ab183ce4fb01100910)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*69866012-q*0xf903bf8134) -
  (((T:ℤ)-H+1)*0xf903aeb2e949acb-q*0x4aa0105b96194c08475)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 10425 2482 233 29399:ℤ)*((T:ℤ)+2482*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x352c791ab327459cc79+0xa7da7f30cbc1ac*t+0x1c8a9fc5af70d88*n₀+0xe445cc5c7ac586*n₁ -0xb0bfa90aa5a616*n₃+175525671912*nₑ
  else
   -0x352be7dec323327d49f+0xa7da7d2416d7e4*t+0x1c8aa12e0c7df34*n₀+0xe445e5ac0bd4f2*n₁ -0xb0bbf9a9ef15f2*n₃+296205762744*nₑ
 else
  if upper=false then
   -0x6a58f2341507da63b02+94493121780294776*t+0x39153f8aa9d07d2*n₀+0x1c88b98b34d6254*n₁ -99500657226679412*n₃+351051343824*nₑ
  else
   -0x6a57cfbc34ffb424b4e+94493104174059752*t+0x3915425b63eab2a*n₀+0x1c88bcb526f812c*n₁ -99492553673204780*n₃+592411525488*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (20384*A6430-1+466*(nᵣ:ℤ)+2*(236400-t)+6538*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  ug6 q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl|rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   aO.1,aO.2,aP.1,aP.2,
   aQ.1,aQ.2,aR.1,aR.2,
   aS.1,aS.2,aT.1,aT.2,
   aU.1,aU.2,aV.1,aV.2,
   aW.1,aW.2,aX.1,aX.2,part] <;>
  ring
private theorem a_ (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ)
  (hp:0<q) (hi:H<=42*q)
  (p0:0<ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ)
  (p1:0<ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ):
  0<ueB q W WF H n₀ n₁ n₃ nᵣ nₑ:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ =
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ +
   (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a|a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ) (t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ nₑ /\
 0<ug6 q true t n₀ n₁ n₃ nₑ
theorem usD (q:ℕ) (hq:q=1\/q=2)
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃<=t) (hv:n₃<=93013) (bo: ¬ulO q t n₀ n₁ n₃ nₑ):
  1000*t+1360*(n₀+n₁)<=332187000+1053*n₃:=by
 have result:1000*t+1360*(n₀+n₁)<=332187000+1053*n₃:=by
  unfold ulO at bo
  push Not at bo
  by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
  ·have h1:=bo h0
   rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
  ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
   rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
 exact result
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=39327/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=677126971*q)/\
  ubm Q wY<=42224166473/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(10195:ℤ)*((Az z).card-(A6430:ℤ))<=223200000)
private theorem b7 (W q T:ℕ) (h:1048575*29399<=W) (r:q*29399<=T+1):
  (YQd 1048575 W 2482 q T 29399 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*69905338-q*0xf933106724) -
    (((T:ℤ)+1)*0xf932ff9595da337-q*0x4ab183ce4fb01100910):=by
 have ss:=ulF 1048575 W 2482 q T 29399 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem b9 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*29394<=W-WF) (r:q*29394<=T-H+1):
  (YQd 1048575 (W-WF) 2481 q (T-H) 29394 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*69866012-q*0xf903bf8134) -
    (((T:ℤ)-H+1)*0xf903aeb2e949acb-q*0x4aa0105b96194c08475):=by
 have cs:=ulF 1048575 (W-WF) 2481 q (T-H) 29394 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[uov] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem ba
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<=q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
  (marks: ∀ i,b i≠0-> ∃ r,reg r=i/\br r=b i)
  (fc:Jsx w WF 1->K'[X]) (F:Jf9 (Polynomial K'))
  (bt:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (bo:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (fweight:wdeg w F<=WF) (bu:w-1<=WF)
  (bq:Irreducible (kd2 F)) (total:JXy F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (ord: ∀ i,JsG (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\JQK (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (YMB (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w W s q T J) +
    (∑ i,Fintype.card (YMB (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:Jas (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1))/\
   (∀ i,resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree<=w->Jsy (ubu F z) P=0 →
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈Az then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have exRows:Fintype.card (yRD Empty s JB T H Empty.elim)=0:=by
  simp only[yRD,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (yR7 Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[yR7,Fintype.card_sigma,Fintype.sum_empty]
 have bx:
   (∑ i,Fintype.card (YMB (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (yRD Empty s JB T H Empty.elim) +
    Fintype.card (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w W s q T J) +
    (∑ i,Fintype.card (YMB (m i-k i) (s-1) q (T-H))) +
    Fintype.card (yR7 Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F bt height bo slope inv bq total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) bx
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F bt height bo slope inv fweight bu quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem bf {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  let bu:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card bu.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let bo:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let bq:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have bt: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
   (if i∈s0 then uc6 q T H 10196 0 else 0) +
   (if i∈s1 then uc6 q T H 10194 1 else 0) +
   (if i∈bo then uc6 q T H 10192 2 else 0) +
   (if i∈bq then uc6 q T H 10425 2 else 0) +
   (if i∈s3 then uc6 q T H 13459 3 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,bo,bq,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,bo,bq,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,bo,bq,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,bo,bq,s3,hki,nr,ucC]
 simp only[bt,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem bj {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5686500)
  (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az)
  (gapLo:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (466:ℤ) else 0) +
    (if i∈three f then (6534:ℤ) else 0) +
    (if i∈Az then (20384:ℤ)+(if f.k i=0 then 8 else 0)+(if f.k i=1 then 4 else 0) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,ucC]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg]
 have bx:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   466*((regular f).card:ℤ)+6534*((three f).card:ℤ)+20384*(Az.card:ℤ) +
   8*((Az.filter fun i=> f.k i=0).card:ℤ) +
   4*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have bA:(Az.filter fun i=> 3<=f.k i).card=(three f).card:=by
  have bB:(Az.filter fun i=> 3<=f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=kcap i
   constructor
   ·intro h;omega
   ·intro h;exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[bB]
 have bt:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
   (Az.filter fun i=> f.k i=2).card+(Az.filter fun i=> 3<=f.k i).card=Az.card:=by
  have hp: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3<=f.k i then 1 else 0)=1:=by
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
  rw[bA,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(ufJ f:ℤ) =
   20384*A6430-1+466*((regular f).card:ℤ) +
    2*(236400-((f.WF-5242874:ℕ):ℤ))+6538*((three f).card:ℤ):=by
  unfold ufJ A6430
  omega
 apply Int.ofNat_lt.mp
 rw[bx,hW]
 rw[hG] at gapLo
 change (A6430:ℕ)<=Az.card at many
 have hA:(1476900:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have bq:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[← bA];exact_mod_cast bt
 have bo:(A6430:ℤ)=1476900:=rfl
 rw[bo]
 have bu:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[bu]
 linarith only[gapLo,hA,bq]
private theorem bl (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5686500)
  (hnr:2097152-265000-279038<=nr):
  let W:=20384*1476900+466*nr+2*236400+6538*n₃-2*(wf-5242874)-1
  1048575*29399<=W/\1048575*29394<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem bm (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5686500)
  (hn₃:n₃<=93013)
  (hwt:Wq+466*nr<=
   (20384*1476900+466*nr+2*236400+6538*n₃-2*(wf-5242874)-1) +
    2482*(wf-1048574)):
  Wq<=42224166473:=by
 omega
theorem usB {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5686500)
  (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (pCap:count f.k 0+count f.k 1<=265000)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=279038)
  (vCap:(three f).card<=93013)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (van: ∀ z∈S,Jsy (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A6430<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0<=G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)<=90000):
  uj2 u₀ u₁ q S P Az\/
   (1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<=332187000+1053*count f.k 3):=by
 let bo:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have bB:(three f).card=count f.k 3:=rfl
 have bD:count f.k 0+count f.k 1+count f.k 3+(regular f).card+bo.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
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
  have bL:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[bL] at hs
  exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) bo.card
 ·left
  let H:=mixed q f.F
  let T:=677022727*q
  let W:=ufJ f
  have bq:(W:ℤ) =
    20384*A6430-1+466*((regular f).card:ℤ) +
    2*(236400-((f.WF-5242874:ℕ):ℤ))+6538*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430]
   rw[bB]
   omega
  have bx:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have bW:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card bo.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card bo.card bD
   rw[ite_eq_right Bool.false_ne_true,zero_mul,← bq,bx] at he
   exact he.symm ▸ hpass.1
  have bZ:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card bo.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card bo.card bD
   rw[ite_eq_left rfl,← bq,bx] at he
   exact he.symm ▸ hpass.2
  have bC:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card bo.card:=
   a_ q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card bo.card
    (by rcases hq with rfl|rfl<;>decide) height bW bZ
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':bo.card+3*count f.k 3<=279038:=by rw[← bB];exact evCap
  have bE:2097152-265000-279038<=(regular f).card:=by omega
  obtain ⟨bO,bM,bQ⟩:=bl f.WF (regular f).card (three f).card wfLo wfHi bE
  have cv:q*29399<=T+1:=by rcases hq with rfl|rfl<;>decide
  have hrc:q*29394<=T-H+1:=by rcases hq with rfl|rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (YMB (ucC f i) 2482 q T):ℤ) -
      Fintype.card (YMB (ucC f i-f.k i) 2481 q (T-H)):=by
   have hd:ucC f i<=13459:=by unfold ucC;split_ifs<;>omega
   have c9:q*(2482+2*ucC f i)<=T+1:=by rcases hq with rfl|rfl<;>omega
   have bV:q*(2481+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl|rfl<;>omega
   have a:=udb (ucC f i) 2482 q T c9
   have b:=udb (ucC f i-f.k i) 2481 q (T-H) bV
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(uki wY W 2482 q T 29399 (by decide) bO).1
  have hhigh:=(uki wY (W-f.WF) 2481 q (T-H) 29394 (by decide) bM).2
  have cj:=b7 W q T bO cv
  have cy:=b9 W f.WF q T H bQ hT bM hrc
  let R:= ↥(regular f)
  have bA:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=10425:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have bt:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 2482 233 29399 (T+2482*H))) =
     (regular f).card*(feeRows 10425 2482 233 29399*(T+2482*H+1)):=by
   exact uvr 10425 2482 233 29399 (T+2482*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) bA hRdepth
  have bJ:
    (∑ i,Fintype.card (YMB (ucC f i) 2482 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 2482 233 29399 (T+2482*H))) +
     Fintype.card (JR4 wY (W-wdeg wY f.F) 2481 q (T-H) 29394) <
    Fintype.card (JR4 wY W 2482 q T 29399) +
     ∑ i,Fintype.card (YMB (ucC f i-f.k i) 2481 q (T-H)):=by
   rw[f.fw,bt]
   have hlin:(YQd wY (W-f.WF) 2481 q (T-H) 29394 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 10425 2482 233 29399:ℤ)*((T:ℤ)+2482*H+1)) <
     (YQd wY W 2482 q T 29399 1:ℤ):=by
    rw[bf f T H kcap]
    change (YQd 1048575 (W-f.WF) 2481 q (T-H) 29394 2:ℤ)+_ <
     (YQd 1048575 W 2482 q T 29399 1:ℤ)
    rw[cj,cy]
    unfold ueB at bC
    dsimp only[T,H,W,bo] at bC ⊢
    linarith only[bC]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 10425 2482 233 29399*(T+2482*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 10425 2482 233 29399:ℤ)*((T:ℤ)+2482*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=ba
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2482) (q:=q) (T:=T) (H:=H) (J:=29399)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 233) (regular f) 233
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) bJ
  have bF:E.card<=2097152*(42*q):=by
   have bP:Fintype.card R<=2097152:=by
    rw[bA];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul bP height)
  have bH: ∀ j a,((Q.coeff j).coeff a).natDegree<=677126971*q:=by
   intro j a
   have:T+2482*H<=677126971*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have bI:ubm Q wY<=42224166473:=by
   have h1:ubm Q wY+466*(regular f).card<=
     W+2482*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact bm f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have bG: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i)
    (bj f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have bN: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(10195:ℤ)*((Az z).card-(A6430:ℤ))<=223200000:=by
   intro z hz
   have hsite (i:I):
     (20390:ℤ)+2480*ucU.charge (f.k i) +
      (if i∈three f then (6538:ℤ) else 0)<=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o
    unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have bu:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at bu
   simp only[nsmul_eq_mul] at bu
   have cm:=urQ f kcap (Az z)
   have ci:=gapHi z hz
   rw[← cm] at ci
   have cB:wY-1<=f.WF:=f.lower
   have bK:(ubm Q wY:ℤ)+466*((regular f).card:ℤ)<=
     (20384*A6430-1+466*((regular f).card:ℤ) +
      2*(236400-((f.WF-5242874:ℕ):ℤ))+6538*((three f).card:ℤ)) +
     2482*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub cB] at this
    rw[bq,← bB,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at bu ⊢
   change _<=(223200000:ℤ)
   dsimp only[A6430] at bK ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),bF,bH,bI,bG,bN⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) bo.card h3 vCap hpass
end uAZB
end ProximityPrize.SubmissionBinaryLower.ueX
end
end UnitGroupOfGateMiddle41
section UnitBetaKernelZeroMiddleProfile
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
open ubY ubQ uby
open scoped Classical
noncomputable def tax (D:ubN):ℕ:=(denominator (D.gj 2)).natDegree
noncomputable def exceptional (D:ubN):ℕ:=ucu.nativeExceptional D
noncomputable def finiteOnes (D:ubN):ℕ:=(uui D).card
theorem u0L (D:ubN):finiteOnes D<=D.n1:=by
 change (uui D).card<=_
 unfold uui ubN.n1
 apply Finset.card_le_card
 intro i hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
end UnitBetaKernelZeroMiddleProfile
