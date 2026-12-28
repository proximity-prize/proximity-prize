import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.uAYX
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
section
private theorem aq:JrG 1048575 2800 14159 2801 = ![3924201,7325175200,0,7680991922752400,0xdfe063847333dc24,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem a7:JrG 1048575 2800 14159 14159 = ![35732280,277041783920,0,0x4080f568deaa5c0,0x9650f6c0648beaf16c,0,0,0]:=by
 apply udB 1048575 2800 14159 2801 5679 0 2800 0 2801 0 0 (by decide) _ _ aq
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem a8:JrG 1048575 2800 14159 14160 = ![35735080,277081429120,0,0x40835258c51eaa8,0x965921e3ed3d970d04,0,0,0]:=by
 rw[show (14160:ℕ)=14159+1 by decide,JrM,a7]
 decide +kernel
theorem ufc:JrG 1048575 2800 14159 16960 = ![39655080,336245335320,3660626200,0x4e49c2f1b3ab2e8,0xc9341c5f2ca84064d0,0x33cd3a1984dcdcc0c,56956597712000,5125791346200]:=by
 apply udB 1048575 2800 14159 14160 1400 1 2800 2 2798 2 (-2) (by decide) _ _ a8
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem av:JrG 1048575 2799 14155 2800 = ![3921400,7317332400,0,7672768162663800,0xdf8e95030e90b5a4,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem a9:JrG 1048575 2799 14155 14156 = ![35712522,276826571994,0,0x4074218a3f71460,0x962acf047ab9ae2b2a,0,0,0]:=by
 apply udB 1048575 2799 14155 2800 5678 0 2799 0 2800 0 0 (by decide) _ _ av
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ab:JrG 1048575 2799 14155 16954 = ![39629722,335931244194,3656706200,0x4e370a4c9df4ef8,0xc8f503e1b9e470750e,0x33bb31e0b2b22775c,56879150274800,5118474013800]:=by
 apply udB 1048575 2799 14155 14156 1399 1 2798 2 2798 2 (-2) (by decide) _ _ a9
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:JrG 1048575 2799 14155 16955 = ![39629722,335931244194,3656706200,0x4e370a4c9df4ef8,0xc8f503e1b9e470750e,0x33bb31e0b2b22775c,56879150274800,5118474013800]:=by
 rw[show (16955:ℕ)=16954+1 by decide,JrM,ab]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,864,10797070564,162,147,428178,8872656100,(if q=1 then 19667629512 else 34900031678),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 4800 25359 27330261603 225958076 q (668952957*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem o2:Jcl 4800 2800=49372908600/\JQS 4800 2800=0xbe220490d1f4:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem o3:Jcl 4800 2799=49359385200/\JQS 4800 2799=0xbe0fff64c4a4:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem o4:Jcl 4801 2800=49395877601/\JQS 4801 2800=0xbe40123472ac:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem o5:Jcl 4799 2799=49336428600/\JQS 4799 2799=0xbdf1f7b49edc:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem o6:Jcl 6080 2800=83357984440/\JQS 6080 2800=422201982071540:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem o7:Jcl 6078 2799=83273876319/\JQS 6078 2799=421634651734742:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem o8:Jcl 6000 2800=80965069200/\JQS 6000 2800=405854754204900:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem o9:Jcl 5997 2799=80852935197/\JQS 5997 2799=405102681206708:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have aw:(∑ i∈Az,ucU.charge (k i)) =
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
 rw[aw]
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
private theorem ufr:(∑ i∈Finset.range 1,((2800:ℤ)+3*i+1))=2801:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 1,((2800:ℤ)+3*i+1)*(2*(i:ℤ)+16959+5*i+1))=47504960:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
  (Fintype.card (yRD (Fin n) 2800 16959 T H (fun _=> 1)):ℤ) -
   Fintype.card (yR7 (Fin n) 2800 16959 T H (fun _=> 1) (fun _=> 2))<=
   n*(5602*((T:ℤ)+1)+47504960*H):=by
 have single:
   (∑ i:Fin 1,(((YNd 2800 16959 T H i.val).card:ℤ)-(YNf 2800 16959 T H 2 i.val).card))<=
    5602*((T:ℤ)+1)+47504960*H:=by
  have aA:(∑ i∈Finset.range 1,((2800:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(16959+5*(i:ℤ)+1)*H)) =
    5602*((T:ℤ)+1)+47504960*H:=by
   have aw:(∑ i∈Finset.range 1,((2800:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(16959+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((2800:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((2800:ℤ)+3*i+1)*(2*(i:ℤ)+16959+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[aw,ufr,uf7];ring
  rw[← aA,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold YNd YNf;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=16959+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2800:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (yRD (Fin n) 2800 16959 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((YNd 2800 16959 T H i.val).card:ℤ)):=by
  simp only[yRD,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (yR7 (Fin n) 2800 16959 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((YNf 2800 16959 T H 2 i.val).card:ℤ)):=by
  simp only[yR7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(4800*A+1280*(regular f).card+1200*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4800+(if i∈regular f then 1280 else 0)+(if i∈three f then 1200 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1280 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (19546949119:ℤ)-2560*(n₀+n₁)-160*n₃-2558*E
def localCost (q T H m k:ℕ):ℤ:=
 (Jcl m 2800:ℤ)*(T+1)-q*(JQS m 2800) -
  ((Jcl (m-k) 2799:ℤ)*((T:ℤ)-H+1)-q*(JQS (m-k) 2799))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=668835357*q
 (W+1)*((T+1)*39655080-q*336245335320-h*3660626200) -
  (T+1)*0x4e49c2f1b3ab2e8+q*0xc9341c5f2ca84064d0+h*0x33cd3a1984dcdcc0c -
  tau*((T+1)*3660626200-q*56956597712000-h*5125791346200)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=668835357*q
 (W-WF+2)*((T-H+1)*39629722-q*335931244194-h*3656706200) -
  (T-H+1)*0x4e370a4c9df4ef8+q*0xc8f503e1b9e470750e+h*0x33bb31e0b2b22775c -
  tau*((T-H+1)*3656706200-q*56879150274800-h*5118474013800)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=668835357*q
 n₀*localCost q T H 4800 0 +
 n₁*localCost q T H 4800 1 +
 nₑ*localCost q T H 4801 2 +
 nᵣ*localCost q T H 6080 2 +
 n₃*localCost q T H 6000 3 +
 nᵣ*(feeRows 6080 2800 1280 14159)*((T:ℤ)+2800*H+1) +
 nₑ*(5602*((T:ℤ)+1)+47504960*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(14159+2800)+2800*tau<=affineWeight n₀ n₁ n₃ E/\
 1048575*(14159+2800-5)+2799*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] Jcl JQS in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (aw:0<=n₀) (aA:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=525066) (ec:E+3*n₃<=279038)
  (tight42:1000*t+1317*(n₀+n₁)<=320563000+1145*n₃) (upper:t<=423126) (ht:tau<=t)
  (row:285593*1000000<=1000000*t+2316888*n₀+1158323*n₁-1124016*n₃-98910*tau+129*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[aw,aA,hv,he,hz,ec,tight42,upper,ht,plane]
 ·unfold affineWeight
  linarith only[aw,aA,hv,he,hz,ec,tight42,upper,ht,plane]
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.JR5,
    o2.1,o2.2,
    o3.1,o3.2,
    o4.1,o4.2,
    o5.1,o5.2,
    o6.1,o6.2,
    o7.1,o7.2,
    o8.1,o8.2,
    o9.1,o9.2] <;>
   linarith only[row,aw,aA,hv,he,hz,ec,ht,upper,tight42]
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
  ((2*(4800*1476900+1280*nr+1200*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(4800*1476900+1280*nr+1200*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*4800 else 0) +
    (if i∈regular f then 2*1280 else 0) +
    (if i∈three f then 2*1200 else 0) +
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
 unfold weight;have hA:A=1476900:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476900<=a)=>
  (by omega:2*(4800*1476900+1280*r+1200*t+1*e)-1 <
   a*(2*4800)+r*(2*1280)+t*(2*1200)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (4800+r+t+e) k 2800<=l+2*r):
  (2*4800:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2800*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5666000) (h2:ne+3*nt<=279038)
  (h3:w+2*1280*nr<=2*(4800*1476900+1280*nr+1200*nt+1*ne)-1+2800*(wf-1048574)):
  w<=27330261603:=by
 omega
private theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  (hi:f.WF<=5666000) (charge:(excTwo f).card+3*(three f).card<=279038)
  (wt:ubm Q wY+2*1280*(regular f).card<=weight f+2800*(f.WF-(wY-1))):
  ubm Q wY<=27330261603:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476900:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (aC:(excTwo f).card<=279038)
  (wt:ubm Q wY+2*1280*(regular f).card<=weight f+2800*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2800<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2560 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4800:ℤ)*((Az.card:ℤ)-(A:ℤ))<=225958076:=by
 classical
 have site (i:I):
   (9600:ℤ)+(if i∈three f then (2400:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+2800*(2*(f.k i:ℤ)-1)<=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1280 else 0) (if i∈three f then 1200 else 0)
   (if i∈excTwo f then 1 else 0)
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
 have wI:(ubm Q wY:ℤ)+2560*((regular f).card:ℤ)<=
   2*(4800*1476900+1280*((regular f).card:ℤ)+1200*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+2800*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have aB:=f.lower;rw[hw] at h aB
  have aA:1<=2*(4800*1476900+1280*(regular f).card+1200*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1<=2*(4800*1476900+1280*r+1200*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(4800*1476900+1280*((regular f).card:ℤ)+1200*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476900:=rfl;rw[hA];zify [aA]
  push_cast [Nat.cast_sub aB] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=80500:=by omega
 have aD:((excTwo f).card:ℤ)<=279038:=by exact_mod_cast aC
 have aw:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(4800:ℤ)*((Az.card:ℤ)-(1476900:ℕ))<=(225958076:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,aD,aw]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 4800 0 +
   (count f.k 1:ℤ)*localCost q T H 4800 1 +
   (exceptionalCount f:ℤ)*localCost q T H 4801 2 +
   ((regular f).card:ℤ)*localCost q T H 6080 2 +
   (count f.k 3:ℤ)*localCost q T H 6000 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let aw:=excTwo f
 let aA:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have aB: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 4800 0 else 0) +
   (if i∈s1 then localCost q T H 4800 1 else 0) +
   (if i∈aw then localCost q T H 4801 2 else 0) +
   (if i∈aA then localCost q T H 6080 2 else 0) +
   (if i∈s3 then localCost q T H 6000 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,aw,aA,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,aw,aA,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,aw,aA,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,aw,aA,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,aw,aA,s3,hki,nr,ne,ht,primaryDepth]
 simp only[aB,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,aw,aA,s3]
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=6080/\missDepth f i=1280:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=1:=by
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
  primaryDepth f i<=7281:=by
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
 have aw:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs aw
private theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=668835357*q:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5666000):
 wf<=2*(4800*1476900+1280*r+1200*t+1*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(14159+2800)+h*2800<=668835357*q+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(14159+2800-5)+h*2799<=668835357*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=7281):
  q*(2800+2*pd)<=668835357*q+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=7281):
  q*(2799+2*(pd-k))<=668835357*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=668835357*q+2800*H):d<=668952957*q:=by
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
 let T:=668835357*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have aw:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have aH:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) aw
 have aG:(excTwo f).card<=279038:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 have aA:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476900:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(14159+2800)+2800*d.natDegree<=weight f:=by
  have:=pass.1;rw[← aA] at this;exact_mod_cast this
 have aB:f.WF<=weight f:=by
  unfold weight;have hA:A=1476900:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(14159+2800-5)+2799*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[← aA] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub aB];linarith only[this]
 have sr:q*(14159+2800)+h*2800<=T+1:=ugw hq height aw
 have cr:q*(14159+2800-5)+h*2799<=T-H+1:=ugv hq height aw
 have lowG:JrJ 1048575 (weight f) 2800 q T 14159 d.natDegree h 1<=
   2*(Fintype.card (yR4 wY (weight f) 2800 q T 14159 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2800 q T 14159 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have aF:2*(Fintype.card (yR4 wY (weight f-f.WF) 2799 q (T-H) 14155 d.natDegree h):ℤ)<=
   JrJ 1048575 (weight f-f.WF) 2799 q (T-H) 14155 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2799 q (T-H) 14155 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:JrJ 1048575 (weight f) 2800 q T 14159 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:JrJ 1048575 (weight f-f.WF) 2799 q (T-H) 14155 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub aB,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq aH height aw _ _ _ _ _ _ pass
 have aI:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (YMB (primaryDepth f i) 2800 q T):ℤ) -
    Fintype.card (YMB (primaryDepth f i-f.k i) 2799 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2800+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(2799+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2800 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2799 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:JrJ 1048575 (weight f-f.WF) 2799 q (T-H) 14155 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 6080 2800 1280 14159)*((T:ℤ)+2800*H+1) +
    (exceptionalCount f:ℤ)*(5602*((T:ℤ)+1)+47504960*H)) <
   JrJ 1048575 (weight f) 2800 q T 14159 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← aA,← aI] at pos
  have aD:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[aD] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 6080 2800 1280 14159 (T+2800*H)):ℤ) =
   (feeRows 6080 2800 1280 14159:ℤ)*((T:ℤ)+2800*H+1):=by
  rw[ubo.card_tests 6080 2800 1280 14159 _ (by decide) (by decide)]
  norm_num[uf4.JR5,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 2800 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 6080 2800 1280 14159 (T+2800*H)) +
    Fintype.card (yRD (Fin (excTwo f).card) 2800 16959 T H (fun _=> 1)) +
    Fintype.card (yR4 wY (weight f-f.WF) 2799 q (T-H) 14155 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 2800 q T 14159 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 2799 q (T-H))) +
    Fintype.card (yR7 (Fin (excTwo f).card) 2800 16959 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,aF,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 2800 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2800 1280 14159 (T+2800*H))) +
    Fintype.card (yRD (Fin (excTwo f).card) 2800 16959 T H (fun _=> 1)) +
    Fintype.card (yR4 wY (weight f-wdeg wY f.F) 2799 q (T-mixed q f.F) 14155 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 2800 q T 14159 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 2799 q (T-H))) +
    Fintype.card (yR7 (Fin (excTwo f).card) 2800 16959 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2800 1280 14159 (T+2800*H))) =
    (regular f).card*Fintype.card (ubo.Tests 6080 2800 1280 14159 (T+2800*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (yR4 wY (weight f-wdeg wY f.F) 2799 q (T-mixed q f.F) 14155 d.natDegree h) =
    Fintype.card (yR4 wY (weight f-f.WF) 2799 q (T-H) 14155 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(1280:ℕ)=1280:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\1280=missDepth f i)\/(∃ j,e j=i/\1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=upP
  (J:=14159) (JB:=16959) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1280 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1280) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=668952957*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=279038:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=27330261603:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have aC:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z aC
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:Jsy (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z aC))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4800:ℤ)*((Az z).card-(A:ℤ))<=225958076:=by
  have aC:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z aC) aG wt ordQ (gap z aC)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 4800 25359 (668952957*q) 27330261603 225958076
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end ProximityPrize.SubmissionBinaryLower.uAYX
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ai:JrG 1048575 3140 20857 3141 = ![4934511,10329576360,0,0x267b099ef6c284,0x162077843bfbd14ed,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aj:JrG 1048575 3140 20857 20857 = ![60571609,677891301142,0,0x9dd56d292687976,0x21b667bb4818ad0d41d,0,0,0]:=by
 apply udB 1048575 3140 20857 3141 8858 0 3140 0 3141 0 0 (by decide) _ _ ai
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ak:JrG 1048575 3140 20857 20858 = ![60574749,677956792122,0,0x9dd95479075f66c,0x21b7a5c3e2fe3baba63,0,0,0]:=by
 rw[show (20858:ℕ)=20857+1 by decide,JrM,aj]
 decide +kernel
theorem ufc:JrG 1048575 3140 20857 23998 = ![65504549,785939952432,5162321710,0xb6fd9f0446f5700,0x2a214fd5bac50e908c2,0x694c548cd74c0d46b,0x694c5bd283fc,8106135048510]:=by
 apply udB 1048575 3140 20857 20858 1570 1 3140 2 3138 2 (-2) (by decide) _ _ ak
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem al:JrG 1048575 3139 20853 3140 = ![4931370,10319713620,0,0x2671a1ba988002,0x1619419f6ab955265,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem am:JrG 1048575 3139 20853 20854 = ![60544473,677482308188,0,0x9dbd0c6e35b7e19,0x21aff040a69b4b9a7ef,0,0,0]:=by
 apply udB 1048575 3139 20853 3140 8857 0 3139 0 3140 0 0 (by decide) _ _ al
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ao:JrG 1048575 3139 20853 23992 = ![65471133,785375341078,5157391910,0xb6dbf7bd98a86d7,0x2a1761058d2a3518d80,0x692d2f3cf8954c8bb,0x692d36807948,8095815334890]:=by
 apply udB 1048575 3139 20853 20854 1569 1 3138 2 3138 2 (-2) (by decide) _ _ am
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:JrG 1048575 3139 20853 23993 = ![65471133,785375341078,5157391910,0xb6dbf7bd98a86d7,0x2a1761058d2a3518d80,0x692d2f3cf8954c8bb,0x692d36807948,8095815334890]:=by
 rw[show (23993:ℕ)=23992+1 by decide,JrM,ao]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,969,11107968867,208,139,428186,9944937222,(if q=1 then 21050808937 else 37130266696),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 7200 33417 36100920843 253328076 q (596792312*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem kYT:Jcl 7200 3140=132480124410/\JQS 7200 3140=785540294457045:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kYU:Jcl 7200 3139=132445956980/\JQS 7200 3139=785286284925265:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kYV:Jcl 7201 3140=132520422521/\JQS 7201 3140=785865951651615:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kYW:Jcl 7199 3139=132405676410/\JQS 7199 3139=784960821845835:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kYX:Jcl 8640 3140=197017022730/\JQS 8640 3140=0x4cfdd00ad0235:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kYY:Jcl 8638 3139=196865927479/\JQS 8638 3139=0x4ce9d76e2e417:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kYZ:Jcl 9000 3140=215186291310/\JQS 9000 3140=0x56fde4269030d:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kZa:Jcl 8997 3139=214973884607/\JQS 8997 3139=0x56e08c2741ac7:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAC1
end
