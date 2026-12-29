import ProximityPrize.SubmissionBinaryLower.BlockCrossExtraMoments501
import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.uAC1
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
private theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
 (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i))=
  (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card +
   5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
  ((Az.filter fun i=>k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
   (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
   (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=>f.k i=2/\exceptional f i
private theorem ue9 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 1,((3140:ℤ)+3*i+1))=3141:=by
 decide +kernel
private theorem uf7:
 (∑ i∈Finset.range 1,((3140:ℤ)+3*i+1)*(2*(i:ℤ)+23997+5*i+1))=75377718:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
 (Fintype.card (ExceptionalRows (Fin n) 3140 23997 T H (fun _=>1)):ℤ) -
  Fintype.card (ExceptionalColumns (Fin n) 3140 23997 T H (fun _=>1) (fun _=>2))<=
  n*(6282*((T:ℤ)+1)+75377718*H):=by
 have single:
  (∑ i:Fin 1,(((testBox 3140 23997 T H i.val).card:ℤ)-(auxBox 3140 23997 T H 2 i.val).card))<=
   6282*((T:ℤ)+1)+75377718*H:=by
  have hsum:(∑ i∈Finset.range 1,((3140:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(23997+5*(i:ℤ)+1)*H))=
   6282*((T:ℤ)+1)+75377718*H:=by
   have hsplit:(∑ i∈Finset.range 1,((3140:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(23997+5*(i:ℤ)+1)*H))=
    (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((3140:ℤ)+3*i+1)) +
    (H:ℤ)*(∑ i∈Finset.range 1,((3140:ℤ)+3*i+1)*(2*(i:ℤ)+23997+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=23997+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((3140:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 3140 23997 T H (fun _=>1)):ℤ)=
  (n:ℤ)*(∑ i:Fin 1,((testBox 3140 23997 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 3140 23997 T H (fun _=>1) (fun _=>2)):ℤ)=
  (n:ℤ)*(∑ i:Fin 1,((auxBox 3140 23997 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(7200*A+1440*(regular f).card+1800*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 7200+(if i∈regular f then 1440 else 0)+(if i∈three f then 1800 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1440 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (27304853759:ℤ)-2880*(n₀+n₁)+720*n₃-2878*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3140:ℤ)*(T+1)-q*(localMoment m 3140) -
  ((rankKerD (m-k) 3139:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 3139))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=583413437*q
 (W+1)*((T+1)*65504549-q*785939952432-h*5162321710) -
  (T+1)*0xb6fd9f0446f5700+q*0x2a214fd5bac50e908c2+h*0x694c548cd74c0d46b -
  tau*((T+1)*5162321710-q*0x694c5bd283fc-h*8106135048510)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=583413437*q
 (W-WF+2)*((T-H+1)*65471133-q*785375341078-h*5157391910) -
  (T-H+1)*0xb6dbf7bd98a86d7+q*0x2a1761058d2a3518d80+h*0x692d2f3cf8954c8bb -
  tau*((T-H+1)*5157391910-q*0x692d36807948-h*8095815334890)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=583413437*q
 n₀*localCost q T H 7200 0 +
 n₁*localCost q T H 7200 1 +
 nₑ*localCost q T H 7201 2 +
 nᵣ*localCost q T H 8640 2 +
 n₃*localCost q T H 9000 3 +
 nᵣ*((feeRows 8640 3140 1440 20857)*((T:ℤ)+3140*H+1)-344120577360*q) +
 nₑ*(6282*((T:ℤ)+1)+75377718*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(20857+3140)+3140*tau<=affineWeight n₀ n₁ n₃ E/\
 1048575*(20857+3140-5)+3139*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:295894*1000000<=1000000*t+2460846*n₀+1230349*n₁-1146553*n₃-75293*tau+144*E):
 udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,ec,tight42,ht]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,ec,tight42,ht]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    uA7V.1,uA7V.2,
    uA7U.1,uA7U.2,
    uA7X.1,uA7X.2,
    uA7T.1,uA7T.2,
    uA8F.1,uA8F.2,
    uA8E.1,uA8E.2,
    uA8J.1,uA8J.2,
    uA8I.1,uA8I.2] <;>
   linarith only[row,hn0,hv,hz,ec,ht,plane]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
 (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
 (t n₀ n₁ n₃ E tau:ℤ) (pass:udx q t n₀ n₁ n₃ E tau):
 0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau=
  (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
  ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
  (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
 ((2*(7200*1476740+1440*nr+1800*n₃+1*E)-1:ℕ):ℤ)=
  affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(7200*1476740+1440*nr+1800*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
 weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
  (if i∈Az then 2*primaryDepth f i else 2*missDepth f i)=
   (if i∈Az then 2*7200 else 0) +
   (if i∈regular f then 2*1440 else 0) +
   (if i∈three f then 2*1800 else 0) +
   (if i∈excTwo f then 2*1 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476740:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476740<=a)=>
  (by omega:2*(7200*1476740+1440*r+1800*t+1*e)-1 <
   a*(2*7200)+r*(2*1440)+t*(2*1800)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
 (eq:resultantOrder (7200+r+t+e) k 3140<=l+2*r):
 (2*7200:ℤ)+2*(t:ℤ)+2*(e:ℤ)+3140*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5669630) (h2:ne+3*nt<=285962)
 (h3:w+2*1440*nr<=2*(7200*1476740+1440*nr+1800*nt+1*ne)-1+3140*(wf-1048574)):
 w<=36118323843:=by
 omega
private theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 (hi:f.WF<=5669630) (charge:(excTwo f).card+3*(three f).card<=285962)
 (wt:ubm Q wY+2*1440*(regular f).card<=weight f+3140*(f.WF-(wY-1))):
 ubm Q wY<=36118323843:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476740:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (hexc:(excTwo f).card<=285962)
 (wt:ubm Q wY+2*1440*(regular f).card<=weight f+3140*(f.WF-(wY-1)))
 (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 3140<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2880 else 0))
 (gapHi:G_val f.WF f.k Az<82301):
 (ubm Q wY:ℤ) -
  (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(7200:ℤ)*((Az.card:ℤ)-(A:ℤ))<=258993923:=by
 classical
 have site (i:I):
  (14400:ℤ)+(if i∈three f then (3600:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+3140*(2*(f.k i:ℤ)-1)<=
   lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1440 else 0) (if i∈three f then 1800 else 0)
   (if i∈excTwo f then 1 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+2880*((regular f).card:ℤ)<=
  2*(7200*1476740+1440*((regular f).card:ℤ)+1800*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+3140*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(7200*1476740+1440*(regular f).card+1800*(three f).card+1*(excTwo f).card):=
   (fun r t e=>(by omega:1<=2*(7200*1476740+1440*r+1800*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(7200*1476740+1440*((regular f).card:ℤ)+1800*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476740:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82300:=by omega
 have hEC:((excTwo f).card:ℤ)<=285962:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(7200:ℤ)*((Az.card:ℤ)-(1476740:ℕ))<=(258993923:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
 (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 (∑ i:I,localCost q T H (primaryDepth f i) (f.k i))=
  (count f.k 0:ℤ)*localCost q T H 7200 0 +
  (count f.k 1:ℤ)*localCost q T H 7200 1 +
  (exceptionalCount f:ℤ)*localCost q T H 7201 2 +
  ((regular f).card:ℤ)*localCost q T H 8640 2 +
  (count f.k 3:ℤ)*localCost q T H 9000 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
  localCost q T H (primaryDepth f i) (f.k i)=
  (if i∈s0 then localCost q T H 7200 0 else 0) +
  (if i∈s1 then localCost q T H 7200 1 else 0) +
  (if i∈s2e then localCost q T H 7201 2 else 0) +
  (if i∈s2r then localCost q T H 8640 2 else 0) +
  (if i∈s3 then localCost q T H 9000 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
 (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
 ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈regular f):f.k i=2/\
 evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=8640/\missDepth f i=1440:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=>fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=1:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
 (height:mixed q f.F<=H) (i:I) (hi:i∈excTwo f):
 ∃ L:Fibre K,L≠0/\Bounds L 0 2 H/\
  (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
 primaryDepth f i<=10441:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
 count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152/\
 (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=583413437*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5669630):
 wf<=2*(7200*1476740+1440*r+1800*t+1*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(20857+3140)+h*3140<=583413437*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(20857+3140-5)+h*3139<=583413437*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=10441):
 q*(3140+2*pd)<=583413437*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=10441):
 q*(3139+2*(pd-k))<=583413437*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
 (h1:d<=583413437*q+3140*H):d<=583545317*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (GradedSlots w W₁ s q T J d h₀)=
 Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
 (same: ∀j,a j=b):
 (∑j,Fintype.card (ubo.TightTests (a j) s v J q T))=
 n*Fintype.card (ubo.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=583413437*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card<=285962:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476740:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(20857+3140)+3140*d.natDegree<=weight f:=by
  have:=pass.1;rw[<- hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476740:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(20857+3140-5)+3139*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(20857+3140)+h*3140<=T+1:=ugw hq height hseed
 have cr:q*(20857+3140-5)+h*3139<=T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 3140 q T 20857 d.natDegree h 1<=
  2*(Fintype.card (GradedSlots wY (weight f) 3140 q T 20857 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 3140 q T 20857 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 3139 q (T-H) 20853 d.natDegree h):ℤ)<=
  rectangleDimension 1048575 (weight f-f.WF) 3139 q (T-H) 20853 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 3139 q (T-H) 20853 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 3140 q T 20857 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 3139 q (T-H) 20853 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i)=
  (Fintype.card (Seeds (primaryDepth f i) 3140 q T):ℤ) -
   Fintype.card (Seeds (primaryDepth f i-f.k i) 3139 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(3140+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(3139+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 3140 q T r1
  have b:=udb (primaryDepth f i-f.k i) 3139 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 3139 q (T-H) 20853 d.natDegree h 2 +
  2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
   ((regular f).card:ℤ)*((feeRows 8640 3140 1440 20857)*((T:ℤ)+3140*H+1)-344120577360*q) +
   (exceptionalCount f:ℤ)*(6282*((T:ℤ)+1)+75377718*H)) <
  rectangleDimension 1048575 (weight f) 3140 q T 20857 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 8640 3140 1440 20857 q (T+3140*H)):ℤ)=
  (feeRows 8640 3140 1440 20857:ℤ)*((T:ℤ)+3140*H+1)-344120577360*q:=by
  have hc:q*(20857+4*3140)<=T+3140*H+1:=by dsimp only[T];clear * - hq;rcases hq with rfl|rfl<;>omega
  have ct:=ubo.uvV 8640 3140 1440 20857 q (T+3140*H) (by omega) (by omega) hc
  rw[show ubo.usd 8640 3140 1440 20857=2064723464160 by unfold ubo.usd;norm_num] at ct
  generalize Fintype.card (ubo.TightTests 8640 3140 1440 20857 q (T+3140*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 3140 q T)) +
   (regular f).card*Fintype.card (ubo.TightTests 8640 3140 1440 20857 q (T+3140*H)) +
   Fintype.card (ExceptionalRows (Fin (excTwo f).card) 3140 23997 T H (fun _=>1)) +
   Fintype.card (GradedSlots wY (weight f-f.WF) 3139 q (T-H) 20853 d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 3140 q T 20857 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3139 q (T-H))) +
   Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 3140 23997 T H (fun _=>1) (fun _=>2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=>exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 3140 q T)) +
   (∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 3140 1440 20857 q (T+3140*H))) +
   Fintype.card (ExceptionalRows (Fin (excTwo f).card) 3140 23997 T H (fun _=>1)) +
   Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3139 q (T-mixed q f.F) 20853 d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 3140 q T 20857 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3139 q (T-H))) +
   Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 3140 23997 T H (fun _=>1) (fun _=>2)):=by
  have tc:(∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 3140 1440 20857 q (T+3140*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 8640 3140 1440 20857 q (T+3140*H)):=by
   exact ugx (fun j=>primaryDepth f (r j)) _ _ _ q _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3139 q (T-mixed q f.F) 20853 d.natDegree h)=
   Fintype.card (GradedSlots wY (weight f-f.WF) 3139 q (T-H) 20853 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(1440:ℕ)=1440:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
  (∃ j,r j=i/\1440=missDepth f i)\/(∃ j,e j=i/\1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uda.u7V
  (J:=20857) (JB:=23997) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1440 f.k (primaryDepth f) (missDepth f)
  (fun _=>1440) (fun _=>1) (fun _=>3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>2) (fun _=>by decide) Ln (fun _=>by decide) Lb Lf num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=583545317*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=285962:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=36118323843:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
  (ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7200:ℤ)*((Az z).card-(A:ℤ))<=258993923:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 7200 33417 (583545317*q) 36118323843 258993923
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.uAC1
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH (BadRows)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem uCPL {w W WF s q T H J JB:ℕ}
 (hw:1< w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
 (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
 (orders primaryOrder:I->ℕ) (reg:R->I) (bad:B->I) (regularDepth regularPrimary:R->ℕ) (exceptionalDepth:B->ℕ)
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (hirrK:Irreducible (liftCRat F))
 (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
 (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
 (fdeg:∀ j,(F.coeff j).natDegree<=5)
 (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
 (exactOrd:∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
 (a L:B->Fibre K) (db:B->ℕ)
 (hd:∀ i,db i<=JB) (hLne:∀ i,L i≠0)
 (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
 (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
 {A:Type*} [Fintype A] (externalRows:Global K w W s q T→ₗ[K] (A->K))
 (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
  (∑ r,Fintype.card (ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)))+
  Fintype.card (ud2 B s JB T H exceptionalDepth)+Fintype.card A+
  Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
   (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
   Fintype.card (ud7 B s JB T H exceptionalDepth db)):
 ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),externalRows u=0/\
  resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<=J/\
  (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
   localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i))/\
  (∀ r:R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s<=2*l+j->j<=J+4*s->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
  (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
   (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)->K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ud7 B s JB T H exceptionalDepth db->K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁:(U×V)→ₗ[K](Global K w W s q T×V):=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows:((U×V)×C)→ₗ[K]((r:R)->ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)->K):=
  LinearMap.pi (fun i =>
   (ubo.uACT F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i:B):C→ₗ[K] ut0 K s JB T H (db i) (exceptionalDepth i):=
  LinearMap.pi fun j =>LinearMap.pi fun t =>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] Eqs49 K s JB T H (exceptionalDepth i):=
  (ug8.urh (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows:((U×V)×C)→ₗ[K](ud2 B s JB T H exceptionalDepth->K):=
  LinearMap.pi fun r =>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=(primaryRows.prod (regularRows.prod BRows)).prod (externalRows.comp sourceRead)
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H:=
  umH.Sharp.uAHz (by omega) _ _ (hy (bad r)) fc F heq height fdeg slope (bad0 r) j
 have unique:∀ u,rows u=0->out u=0->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ both eu
  have eq:=congrArg Prod.fst both
  have p:primary primaryOrder orders x y fc (gradedNative d w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:gradedNative d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (gradedNative d w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p =>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.uAP6 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
  Module.finrank K ((Rows K primaryOrder s q T ×
   (((r:R)->ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)->K)×(ud2 B s JB T H exceptionalDepth->K))) × (A->K))+
   Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
    (J-4) d.natDegree (seedDegree d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 obtain ⟨co,inj⟩:=uAFj dn dp w W s q T J hw F hirr.ne_zero slope inv cap
 obtain ⟨⟨⟨u,v⟩,z⟩,both,notBad⟩:=uAEv rows out _ co inj unique sz
 let U':=gradedNative d w W s q T J u
 have zero:=congrArg Prod.fst both
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=uAFk dn dp w W s q T J hw F hirr hirrK slope inv u notBad
 have cap':=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine ⟨U',v,congrArg Prod.snd both,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_⟩
 ·exact uyy primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p =>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.uACT F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.uAms F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p =>p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=by
   rcases hJB with h | h
   ·exact (uAW9 hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   ·exact (uAlw dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
  exact ug8.uAS7 (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
