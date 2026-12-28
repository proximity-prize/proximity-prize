import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQP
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem a7:JrG 1048575 2640 19145 2641 = ![3488761,6140219360,0,6438477445302320,0xb0f05ef73d0ab54c,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:JrG 1048575 2640 19145 19145 = ![47067573,480822433196,0,0x6ff33834c74e664,0x15ed38bd22f4ecb54e4,0,0,0]:=by
 apply udB 1048575 2640 19145 2641 8252 0 2640 0 2641 0 0 (by decide) _ _ a7
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:JrG 1048575 2640 19145 19146 = ![47070213,480872975996,0,0x6ff63b6d63c863c,0x15ee1a0907a30bc457c,0,0,0]:=by
 rw[show (19146:ℕ)=19145+1 by decide,JrM,ulX]
 decide +kernel
theorem ufc:JrG 1048575 2640 19145 21786 = ![50555013,550657837956,3068365960,0x8035bacf9aa177c,0x1ae65344cceaf5e82b0,0x391c8e5d5019eb1f4,62794876026960,4051009722760]:=by
 apply udB 1048575 2640 19145 19146 1320 1 2640 2 2638 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem a8:JrG 1048575 2639 19141 2640 = ![3486120,6133247120,0,6431166532230440,0xb0abccfb1abaf2cc,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:JrG 1048575 2639 19141 19142 = ![47043149,480491075570,0,0x6fdf78187cd2f6b,0x15e875faa47b09acf2a,0,0,0]:=by
 apply udB 1048575 2639 19141 2640 8251 0 2639 0 2640 0 0 (by decide) _ _ a8
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:JrG 1048575 2639 19141 21780 = ![50525309,550207981290,3064881160,0x801aea8ceb20293,0x1adf2b8cd6487823dd6,0x3908bd76523c760e4,62709766759200,4044876475640]:=by
 apply udB 1048575 2639 19141 19142 1319 1 2638 2 2638 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:JrG 1048575 2639 19141 21781 = ![50525309,550207981290,3064881160,0x801aea8ceb20293,0x1adf2b8cd6487823dd6,0x3908bd76523c760e4,62709766759200,4044876475640]:=by
 rw[show (21781:ℕ)=21780+1 by decide,JrM,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,815,10923476678,189,158,428167,8368215269,(if q=1 then 19289594795 else 34396192059),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 6697 29705 32258452251 213078076 q (709263550*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem z4G:Jcl 6697 2640=98163682013/\JQS 6697 2640=530778033454612:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem z4H:Jcl 6697 2639=98133022107/\JQS 6697 2639=530574713191668:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem z4I:Jcl 6698 2640=98195568031/\JQS 6698 2640=531014924148918:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem z4J:Jcl 6696 2639=98101152124/\JQS 6696 2639=530337982919940:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem z4K:Jcl 7763 2640=135151910446/\JQS 7763 2640=825587540249948:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem z4L:Jcl 7761 2639=135033659839/\JQS 7761 2639=824636457307780:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem z4M:Jcl 8239 2640=153606335960/\JQS 8239 2640=986557268479860:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem z4N:Jcl 8236 2639=153436699314/\JQS 8236 2639=985106682860880:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQP
namespace ProximityPrize.SubmissionBinaryLower.uAQP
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have a9:(∑ i∈Az,ucU.charge (k i)) =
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
 rw[a9]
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
private theorem ufr:(∑ i∈Finset.range 1,((2640:ℤ)+3*i+1))=2641:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 1,((2640:ℤ)+3*i+1)*(2*(i:ℤ)+21785+5*i+1))=57536826:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
  (Fintype.card (yRD (Fin n) 2640 21785 T H (fun _=> 1)):ℤ) -
   Fintype.card (yR7 (Fin n) 2640 21785 T H (fun _=> 1) (fun _=> 2))<=
   n*(5282*((T:ℤ)+1)+57536826*H):=by
 have single:
   (∑ i:Fin 1,(((YNd 2640 21785 T H i.val).card:ℤ)-(YNf 2640 21785 T H 2 i.val).card))<=
    5282*((T:ℤ)+1)+57536826*H:=by
  have ab:(∑ i∈Finset.range 1,((2640:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(21785+5*(i:ℤ)+1)*H)) =
    5282*((T:ℤ)+1)+57536826*H:=by
   have a9:(∑ i∈Finset.range 1,((2640:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(21785+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((2640:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((2640:ℤ)+3*i+1)*(2*(i:ℤ)+21785+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[a9,ufr,uf7];ring
  rw[← ab,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold YNd YNf;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=21785+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2640:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (yRD (Fin n) 2640 21785 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((YNd 2640 21785 T H i.val).card:ℤ)):=by
  simp only[yRD,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (yR7 (Fin n) 2640 21785 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((YNf 2640 21785 T H 2 i.val).card:ℤ)):=by
  simp only[yR7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(6697*A+1066*(regular f).card+1542*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 6697+(if i∈regular f then 1066 else 0)+(if i∈three f then 1542 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1066 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (24252726663:ℤ)-2132*(n₀+n₁)+(952)*n₃-2130*E
def localCost (q T H m k:ℕ):ℤ:=
 (Jcl m 2640:ℤ)*(T+1)-q*(JQS m 2640) -
  ((Jcl (m-k) 2639:ℤ)*((T:ℤ)-H+1)-q*(JQS (m-k) 2639))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=709152670*q
 (W+1)*((T+1)*50555013-q*550657837956-h*3068365960) -
  (T+1)*0x8035bacf9aa177c+q*0x1ae65344cceaf5e82b0+h*0x391c8e5d5019eb1f4 -
  tau*((T+1)*3068365960-q*62794876026960-h*4051009722760)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=709152670*q
 (W-WF+2)*((T-H+1)*50525309-q*550207981290-h*3064881160) -
  (T-H+1)*0x801aea8ceb20293+q*0x1adf2b8cd6487823dd6+h*0x3908bd76523c760e4 -
  tau*((T-H+1)*3064881160-q*62709766759200-h*4044876475640)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=709152670*q
 n₀*localCost q T H 6697 0 +
 n₁*localCost q T H 6697 1 +
 nₑ*localCost q T H 6698 2 +
 nᵣ*localCost q T H 7763 2 +
 n₃*localCost q T H 8239 3 +
 nᵣ*(feeRows 7763 2640 1066 19145)*((T:ℤ)+2640*H+1) +
 nₑ*(5282*((T:ℤ)+1)+57536826*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(19145+2640)+2640*tau<=affineWeight n₀ n₁ n₃ E/\
 1048575*(19145+2640-5)+2639*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] Jcl JQS in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (a9:0<=n₀) (ab:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=525066) (ec:E+3*n₃<=279038)
  (tight42:1000*t+1317*(n₀+n₁)<=320563000+1145*n₃) (upper:t<=423126) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294060*1000000)
  (row:300133*1000000<=1000000*t+2521551*n₀+1260696*n₁-1162101*n₃-67279*tau+146*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[row,a9,ab,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 ·unfold affineWeight
  linarith only[row,a9,ab,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.JR5,
    z4G.1,z4G.2,
    z4H.1,z4H.2,
    z4I.1,z4I.2,
    z4J.1,z4J.2,
    z4K.1,z4K.2,
    z4L.1,z4L.2,
    z4M.1,z4M.2,
    z4N.1,z4N.2] <;>
   linarith only[row,a9,ab,hv,he,hz,ec,ht,upper,tight42,plane,saved]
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
  ((2*(6697*1476900+1066*nr+1542*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(6697*1476900+1066*nr+1542*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*6697 else 0) +
    (if i∈regular f then 2*1066 else 0) +
    (if i∈three f then 2*1542 else 0) +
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
  (by omega:2*(6697*1476900+1066*r+1542*t+1*e)-1 <
   a*(2*6697)+r*(2*1066)+t*(2*1542)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (6697+r+t+e) k 2640<=l+2*r):
  (2*6697:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2640*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5666000) (h2:ne+3*nt<=279038)
  (h3:w+2*1066*nr<=2*(6697*1476900+1066*nr+1542*nt+1*ne)-1+2640*(wf-1048574)):
  w<=32258452251:=by
 omega
private theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  (hi:f.WF<=5666000) (charge:(excTwo f).card+3*(three f).card<=279038)
  (wt:ubm Q wY+2*1066*(regular f).card<=weight f+2640*(f.WF-(wY-1))):
  ubm Q wY<=32258452251:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476900:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (aj:(excTwo f).card<=279038)
  (wt:ubm Q wY+2*1066*(regular f).card<=weight f+2640*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2640<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2132 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(6697:ℤ)*((Az.card:ℤ)-(A:ℤ))<=213078076:=by
 classical
 have site (i:I):
   (13394:ℤ)+(if i∈three f then (3084:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+2640*(2*(f.k i:ℤ)-1)<=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1066 else 0) (if i∈three f then 1542 else 0)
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
 have wI:(ubm Q wY:ℤ)+2132*((regular f).card:ℤ)<=
   2*(6697*1476900+1066*((regular f).card:ℤ)+1542*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+2640*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have ai:=f.lower;rw[hw] at h ai
  have ab:1<=2*(6697*1476900+1066*(regular f).card+1542*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1<=2*(6697*1476900+1066*r+1542*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(6697*1476900+1066*((regular f).card:ℤ)+1542*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476900:=rfl;rw[hA];zify [ab]
  push_cast [Nat.cast_sub ai] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=80500:=by omega
 have ak:((excTwo f).card:ℤ)<=279038:=by exact_mod_cast aj
 have a9:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(6697:ℤ)*((Az.card:ℤ)-(1476900:ℕ))<=(213078076:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,ak,a9]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 6697 0 +
   (count f.k 1:ℤ)*localCost q T H 6697 1 +
   (exceptionalCount f:ℤ)*localCost q T H 6698 2 +
   ((regular f).card:ℤ)*localCost q T H 7763 2 +
   (count f.k 3:ℤ)*localCost q T H 8239 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let a9:=excTwo f
 let ab:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have ai: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 6697 0 else 0) +
   (if i∈s1 then localCost q T H 6697 1 else 0) +
   (if i∈a9 then localCost q T H 6698 2 else 0) +
   (if i∈ab then localCost q T H 7763 2 else 0) +
   (if i∈s3 then localCost q T H 8239 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,a9,ab,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,a9,ab,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,a9,ab,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,a9,ab,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,a9,ab,s3,hki,nr,ne,ht,primaryDepth]
 simp only[ai,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,a9,ab,s3]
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=7763/\missDepth f i=1066:=by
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
  primaryDepth f i<=9306:=by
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
 have a9:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs a9
private theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=709152670*q:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5666000):
 wf<=2*(6697*1476900+1066*r+1542*t+1*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(19145+2640)+h*2640<=709152670*q+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(19145+2640-5)+h*2639<=709152670*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=9306):
  q*(2640+2*pd)<=709152670*q+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=9306):
  q*(2639+2*(pd-k))<=709152670*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=709152670*q+2640*H):d<=709263550*q:=by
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
 let T:=709152670*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have a9:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have ao:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) a9
 have am:(excTwo f).card<=279038:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 have ab:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476900:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(19145+2640)+2640*d.natDegree<=weight f:=by
  have:=pass.1;rw[← ab] at this;exact_mod_cast this
 have ai:f.WF<=weight f:=by
  unfold weight;have hA:A=1476900:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(19145+2640-5)+2639*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[← ab] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub ai];linarith only[this]
 have sr:q*(19145+2640)+h*2640<=T+1:=ugw hq height a9
 have cr:q*(19145+2640-5)+h*2639<=T-H+1:=ugv hq height a9
 have lowG:JrJ 1048575 (weight f) 2640 q T 19145 d.natDegree h 1<=
   2*(Fintype.card (yR4 wY (weight f) 2640 q T 19145 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2640 q T 19145 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have al:2*(Fintype.card (yR4 wY (weight f-f.WF) 2639 q (T-H) 19141 d.natDegree h):ℤ)<=
   JrJ 1048575 (weight f-f.WF) 2639 q (T-H) 19141 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2639 q (T-H) 19141 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:JrJ 1048575 (weight f) 2640 q T 19145 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:JrJ 1048575 (weight f-f.WF) 2639 q (T-H) 19141 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub ai,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq ao height a9 _ _ _ _ _ _ pass
 have aq:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (YMB (primaryDepth f i) 2640 q T):ℤ) -
    Fintype.card (YMB (primaryDepth f i-f.k i) 2639 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2640+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(2639+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2640 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2639 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:JrJ 1048575 (weight f-f.WF) 2639 q (T-H) 19141 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 7763 2640 1066 19145)*((T:ℤ)+2640*H+1) +
    (exceptionalCount f:ℤ)*(5282*((T:ℤ)+1)+57536826*H)) <
   JrJ 1048575 (weight f) 2640 q T 19145 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← ab,← aq] at pos
  have ak:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[ak] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 7763 2640 1066 19145 (T+2640*H)):ℤ) =
   (feeRows 7763 2640 1066 19145:ℤ)*((T:ℤ)+2640*H+1):=by
  rw[ubo.card_tests 7763 2640 1066 19145 _ (by decide) (by decide)]
  norm_num[uf4.JR5,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 2640 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 7763 2640 1066 19145 (T+2640*H)) +
    Fintype.card (yRD (Fin (excTwo f).card) 2640 21785 T H (fun _=> 1)) +
    Fintype.card (yR4 wY (weight f-f.WF) 2639 q (T-H) 19141 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 2640 q T 19145 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 2639 q (T-H))) +
    Fintype.card (yR7 (Fin (excTwo f).card) 2640 21785 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,al,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 2640 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2640 1066 19145 (T+2640*H))) +
    Fintype.card (yRD (Fin (excTwo f).card) 2640 21785 T H (fun _=> 1)) +
    Fintype.card (yR4 wY (weight f-wdeg wY f.F) 2639 q (T-mixed q f.F) 19141 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 2640 q T 19145 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 2639 q (T-H))) +
    Fintype.card (yR7 (Fin (excTwo f).card) 2640 21785 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2640 1066 19145 (T+2640*H))) =
    (regular f).card*Fintype.card (ubo.Tests 7763 2640 1066 19145 (T+2640*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (yR4 wY (weight f-wdeg wY f.F) 2639 q (T-mixed q f.F) 19141 d.natDegree h) =
    Fintype.card (yR4 wY (weight f-f.WF) 2639 q (T-H) 19141 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(1066:ℕ)=1066:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\1066=missDepth f i)\/(∃ j,e j=i/\1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=upP
  (J:=19145) (JB:=21785) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1066 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1066) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=709263550*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=279038:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=32258452251:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have aj:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z aj
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:Jsy (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z aj))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(6697:ℤ)*((Az z).card-(A:ℤ))<=213078076:=by
  have aj:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z aj) am wt ordQ (gap z aj)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 6697 29705 (709263550*q) 32258452251 213078076
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
