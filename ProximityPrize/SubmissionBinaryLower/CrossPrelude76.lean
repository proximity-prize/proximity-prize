import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BlockCrossExtraMoments501
import ProximityPrize.SubmissionBinaryLower.BetaLocal9bStep63
import ProximityPrize.SubmissionBinaryLower.BetaTall52
import ProximityPrize.SubmissionBinaryLower.BetaSteep69
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsCrossExtra65
namespace ProximityPrize.SubmissionBinaryLower.uAYb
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
section
private theorem uDcA:affineMoments 1048575 2200 14363 2201=![2423301,3554174800,0,0xd3d85373b6508,0x5559d3ff4aa006d2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbl:affineMoments 1048575 2200 14363 14363=![29185782,225187664242,0,0x346e37564af70a6,0x7b6b1e9a38b4be348a,0,0,0]:=by
 apply udB 1048575 2200 14363 2201 6081 0 2200 0 2201 0 0 (by decide) _ _ uDcA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbm:affineMoments 1048575 2200 14363 14364=![29187982,225219262842,0,0x3470197e3285fca,0x7b71b953867fcf4d56,0,0,0]:=by
 rw[show (14364:ℕ)=14363+1 by decide,momentsNext,uDbl]
 decide +kernel
theorem ufc:affineMoments 1048575 2200 14363 16564=![31607982,261753599142,1775876300,0x3cf1b6a40bc1bda,0x9ad5557b3a601c7e5c,0x18f9b6a0bb094db56,27460818893200,1953907596300]:=by
 apply udB 1048575 2200 14363 14364 1100 1 2200 2 2198 2 (-2) (by decide) _ _ uDbm
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBev:affineMoments 1048575 2199 14359 2200=![2421100,3549332600,0,0xd38e70a2a394c,0x553224abff102f32,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeU:affineMoments 1048575 2199 14359 14360=![29167020,224992180280,0,0x3462907debd31cc,0x7b48ff36053b016672,0,0,0]:=by
 apply udB 1048575 2199 14359 2200 6080 0 2199 0 2200 0 0 (by decide) _ _ uBev
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeb:affineMoments 1048575 2199 14359 16558=![31584820,261482826780,1773456300,0x3ce192fcab56b18,0x9aa0b0ccf5e2551194,0x18ef247bc277de54e,27415417275400,1950358263700]:=by
 apply udB 1048575 2199 14359 14360 1099 1 2198 2 2198 2 (-2) (by decide) _ _ uBeU
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2199 14359 16559=![31584820,261482826780,1773456300,0x3ce192fcab56b18,0x9aa0b0ccf5e2551194,0x18ef247bc277de54e,27415417275400,1950358263700]:=by
 rw[show (16559:ℕ)=16558+1 by decide,momentsNext,uBeb]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1587,11052224057,144,87,428078,16313798276,(if q=1 then 27363925181 else 46572047231),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 4900 23163 24867681599 415769599 q (363811373*q)
  (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5C:rankKerD 4900 2200=42756063750/\localMoment 4900 2200=0x9dde4e15846e:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5A:rankKerD 4899 2199=42721273750/\localMoment 4899 2199=0x9db30a8e0f16:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5B:rankKerD 4900 2199=42740409950/\localMoment 4900 2199=0x9dcba0db363e:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5Z:rankKerD 5300 2200=50766543950/\localMoment 5300 2200=0xc788d886b5fe:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5Y:rankKerD 5298 2199=50705902549/\localMoment 5298 2199=0xc737cd2f0df8:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA53:rankKerD 5823 2200=62302491976/\localMoment 5823 2200=290637235371998:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA52:rankKerD 5821 2199=62232581969/\localMoment 5821 2199=290205603001070:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6D:rankKerD 6100 2200=68899984350/\localMoment 6100 2200=333971065893150:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6C:rankKerD 6097 2199=68800537547/\localMoment 6097 2199=333327133406358:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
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
private theorem ufr:(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1))=1040000:=by
 decide +kernel
private theorem uf7:
 (∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)*(2*(i:ℤ)+16563+5*i+1))=18753586200:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 (Fin n) 2200 16563 T H (fun _=>400)):ℤ) -
  Fintype.card (ud7 (Fin n) 2200 16563 T H (fun _=>400) (fun _=>2))<=
  n*(2080000*((T:ℤ)+1)+18753586200*H):=by
 have single:
  (∑ i:Fin 400,(((ugH 2200 16563 T H i.val).card:ℤ)-(ugN 2200 16563 T H 2 i.val).card))<=
   2080000*((T:ℤ)+1)+18753586200*H:=by
  have hsum:(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(16563+5*(i:ℤ)+1)*H))=
   2080000*((T:ℤ)+1)+18753586200*H:=by
   have hsplit:(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(16563+5*(i:ℤ)+1)*H))=
    (2*((T:ℤ)+1))*(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)) +
    (H:ℤ)*(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)*(2*(i:ℤ)+16563+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=16563+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2200:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2200 16563 T H (fun _=>400)):ℤ)=
  (n:ℤ)*(∑ i:Fin 400,((ugH 2200 16563 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2200 16563 T H (fun _=>400) (fun _=>2)):ℤ)=
  (n:ℤ)*(∑ i:Fin 400,((ugN 2200 16563 T H 2 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(4900*A+923*(regular f).card+1200*(three f).card+400*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4900+(if i∈regular f then 923 else 0)+(if i∈three f then 1200 else 0)+(if i∈excTwo f then 400 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 923 else 0)+(if i∈excTwo f then 400 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (18343394591:ℤ)-1846*(n₀+n₁)+554*n₃-1046*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2200:ℤ)*(T+1)-q*(localMoment m 2200) -
  ((rankKerD (m-k) 2199:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2199))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=363718973*q
 (W+1)*((T+1)*31607982-q*261753599142-h*1775876300) -
  (T+1)*0x3cf1b6a40bc1bda+q*0x9ad5557b3a601c7e5c+h*0x18f9b6a0bb094db56 -
  tau*((T+1)*1775876300-q*27460818893200-h*1953907596300)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=363718973*q
 (W-WF+2)*((T-H+1)*31584820-q*261482826780-h*1773456300) -
  (T-H+1)*0x3ce192fcab56b18+q*0x9aa0b0ccf5e2551194+h*0x18ef247bc277de54e -
  tau*((T-H+1)*1773456300-q*27415417275400-h*1950358263700)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=363718973*q
 n₀*localCost q T H 4900 0 +
 n₁*localCost q T H 4900 1 +
 nₑ*localCost q T H 5300 2 +
 nᵣ*localCost q T H 5823 2 +
 n₃*localCost q T H 6100 3 +
 nᵣ*(feeRows 5823 2200 923 14363)*((T:ℤ)+2200*H+1) +
 nₑ*(2080000*((T:ℤ)+1)+18753586200*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(14363+2200)+2200*tau<=affineWeight n₀ n₁ n₃ E/\
 1048575*(14363+2200-5)+2199*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=323000000+1145*n₃) (upper:t<=427000) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295233*1000000)
 (row:294754*1000000<=1000000*t+2418879*n₀+1209322*n₁-1118652*n₃-76475*tau+30003*E):
 udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,ec,ht,saved,row]
 ·unfold affineWeight
  linarith only[hn0,hn1,ec,ht,saved,row]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    uA5C.1,uA5C.2,
    uA5A.1,uA5A.2,
    uA5B.1,uA5B.2,
    uA5Z.1,uA5Z.2,
    uA5Y.1,uA5Y.2,
    uA53.1,uA53.2,
    uA52.1,uA52.2,
    uA6D.1,uA6D.2,
    uA6C.1,uA6C.2] <;>
   linarith only[row,hn0,hn1,he,ec,ht,upper,tight42]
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
 ((2*(4900*1476740+923*nr+1200*n₃+400*E)-1:ℕ):ℤ)=
  affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(4900*1476740+923*nr+1200*n₃+400*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
 weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
  (if i∈Az then 2*primaryDepth f i else 2*missDepth f i)=
   (if i∈Az then 2*4900 else 0) +
   (if i∈regular f then 2*923 else 0) +
   (if i∈three f then 2*1200 else 0) +
   (if i∈excTwo f then 2*400 else 0):=by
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
  (by omega:2*(4900*1476740+923*r+1200*t+400*e)-1 <
   a*(2*4900)+r*(2*923)+t*(2*1200)+e*(2*400)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
 (eq:resultantOrder (4900+r+t+e) k 2200<=l+2*r):
 (2*4900:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2200*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5669874) (h2:ne+3*nt<=285962)
 (h3:w+2*923*nr<=2*(4900*1476740+923*nr+1200*nt+400*ne)-1+2200*(wf-1048574)):
 w<=24867681599:=by
 have hw:wf-1048574<=4621300:=by omega
 have ha:w+2*923*nr+1<=2*(4900*1476740+923*nr+1200*nt+400*ne)+2200*(wf-1048574):=by
  have hn:1<=2*(4900*1476740+923*nr+1200*nt+400*ne):=by
   exact Nat.succ_le_of_lt (Nat.mul_pos (by decide) (by positivity))
  have h:=Nat.add_le_add_right h3 1
  rw[add_right_comm _ (2200*(wf-1048574)) 1,Nat.sub_add_cancel hn] at h
  exact h
 linarith only[hw,ha,h2]
private theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 (hi:f.WF<=5669874) (charge:(excTwo f).card+3*(three f).card<=285962)
 (wt:ubm Q wY+2*923*(regular f).card<=weight f+2200*(f.WF-(wY-1))):
 ubm Q wY<=24867681599:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476740:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (hexc:(excTwo f).card<=285962)
 (wt:ubm Q wY+2*923*(regular f).card<=weight f+2200*(f.WF-(wY-1)))
 (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2200<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 1846 else 0))
 (gapHi:G_val f.WF f.k Az<85001):
 (ubm Q wY:ℤ) -
  (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(4900:ℤ)*((Az.card:ℤ)-(A:ℤ))<=415769599:=by
 classical
 have site (i:I):
  (9800:ℤ)+(if i∈three f then (2400:ℤ) else 0)+(if i∈excTwo f then (800:ℤ) else 0)+2200*(2*(f.k i:ℤ)-1)<=
   lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 923 else 0) (if i∈three f then 1200 else 0)
   (if i∈excTwo f then 400 else 0)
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
 have wI:(ubm Q wY:ℤ)+1846*((regular f).card:ℤ)<=
  2*(4900*1476740+923*((regular f).card:ℤ)+1200*((three f).card:ℤ)+400*((excTwo f).card:ℤ))-1+2200*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(4900*1476740+923*(regular f).card+1200*(three f).card+400*(excTwo f).card):=
   (fun r t e=>(by omega:1<=2*(4900*1476740+923*r+1200*t+400*e))) _ _ _
  have hW:(weight f:ℤ)=2*(4900*1476740+923*((regular f).card:ℤ)+1200*((three f).card:ℤ)+400*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476740:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=85000:=by clear*-cg gapHi;omega
 have hEC:((excTwo f).card:ℤ)<=285962:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(4900:ℤ)*((Az.card:ℤ)-(1476740:ℕ))<=(415769599:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
 (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 (∑ i:I,localCost q T H (primaryDepth f i) (f.k i))=
  (count f.k 0:ℤ)*localCost q T H 4900 0 +
  (count f.k 1:ℤ)*localCost q T H 4900 1 +
  (exceptionalCount f:ℤ)*localCost q T H 5300 2 +
  ((regular f).card:ℤ)*localCost q T H 5823 2 +
  (count f.k 3:ℤ)*localCost q T H 6100 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
  localCost q T H (primaryDepth f i) (f.k i)=
  (if i∈s0 then localCost q T H 4900 0 else 0) +
  (if i∈s1 then localCost q T H 4900 1 else 0) +
  (if i∈s2e then localCost q T H 5300 2 else 0) +
  (if i∈s2r then localCost q T H 5823 2 else 0) +
  (if i∈s3 then localCost q T H 6100 3 else 0):=by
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
 evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=5823/\missDepth f i=923:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=>fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=400:=by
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
 primaryDepth f i<=9050:=by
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
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=363718973*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5669874):
 wf<=2*(4900*1476740+923*r+1200*t+400*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(14363+2200)+h*2200<=363718973*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(14363+2200-5)+h*2199<=363718973*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=9050):
 q*(2200+2*pd)<=363718973*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=9050):
 q*(2199+2*(pd-k))<=363718973*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
 (h1:d<=363718973*q+2200*H):d<=363811373*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (GradedSlots w W₁ s q T J d h₀)=
 Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J T:ℕ)
 (same: ∀j,a j=b):
 (∑j,Fintype.card (ubo.Tests (a j) s v J T))=
 n*Fintype.card (ubo.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669874) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=363718973*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card<=285962:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  clear*-hc;omega
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476740:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(14363+2200)+2200*d.natDegree<=weight f:=by
  have:=pass.1;rw[<- hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476740:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(14363+2200-5)+2199*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(14363+2200)+h*2200<=T+1:=ugw hq height hseed
 have cr:q*(14363+2200-5)+h*2199<=T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2200 q T 14363 d.natDegree h 1<=
  2*(Fintype.card (GradedSlots wY (weight f) 2200 q T 14363 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2200 q T 14363 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2199 q (T-H) 14359 d.natDegree h):ℤ)<=
  rectangleDimension 1048575 (weight f-f.WF) 2199 q (T-H) 14359 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2199 q (T-H) 14359 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2200 q T 14363 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2199 q (T-H) 14359 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i)=
  (Fintype.card (Seeds (primaryDepth f i) 2200 q T):ℤ) -
   Fintype.card (Seeds (primaryDepth f i-f.k i) 2199 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2200+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(2199+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2200 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2199 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2199 q (T-H) 14359 d.natDegree h 2 +
  2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
   ((regular f).card:ℤ)*(feeRows 5823 2200 923 14363)*((T:ℤ)+2200*H+1) +
   (exceptionalCount f:ℤ)*(2080000*((T:ℤ)+1)+18753586200*H)) <
  rectangleDimension 1048575 (weight f) 2200 q T 14363 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 5823 2200 923 14363 (T+2200*H)):ℤ)=
  (feeRows 5823 2200 923 14363:ℤ)*((T:ℤ)+2200*H+1):=by
  rw[ubo.card_tests 5823 2200 923 14363 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 2200 q T)) +
   (regular f).card*Fintype.card (ubo.Tests 5823 2200 923 14363 (T+2200*H)) +
   Fintype.card (ud2 (Fin (excTwo f).card) 2200 16563 T H (fun _=>400)) +
   Fintype.card (GradedSlots wY (weight f-f.WF) 2199 q (T-H) 14359 d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 2200 q T 14363 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2199 q (T-H))) +
   Fintype.card (ud7 (Fin (excTwo f).card) 2200 16563 T H (fun _=>400) (fun _=>2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=>exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 2200 q T)) +
   (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2200 923 14363 (T+2200*H))) +
   Fintype.card (ud2 (Fin (excTwo f).card) 2200 16563 T H (fun _=>400)) +
   Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2199 q (T-mixed q f.F) 14359 d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 2200 q T 14363 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2199 q (T-H))) +
   Fintype.card (ud7 (Fin (excTwo f).card) 2200 16563 T H (fun _=>400) (fun _=>2)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2200 923 14363 (T+2200*H)))=
   (regular f).card*Fintype.card (ubo.Tests 5823 2200 923 14363 (T+2200*H)):=by
   exact ugx (fun j=>primaryDepth f (r j)) _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2199 q (T-mixed q f.F) 14359 d.natDegree h)=
   Fintype.card (GradedSlots wY (weight f-f.WF) 2199 q (T-H) 14359 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(923:ℕ)=923:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
  (∃ j,r j=i/\923=missDepth f i)\/(∃ j,e j=i/\400=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uti
  (J:=14363) (JB:=16563) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 923 f.k (primaryDepth f) (missDepth f)
  (fun _=>923) (fun _=>400) (fun _=>3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>2) (fun _=>by decide) Ln (fun _=>by decide) Lb Lf (fun j=>(exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=363811373*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=285962:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  clear*-ch;omega
 have qw:ubm Q wY<=24867681599:=ufw hi hcharge wt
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
   2*(4900:ℤ)*((Az z).card-(A:ℤ))<=415769599:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 4900 23163 (363811373*q) 24867681599 415769599
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end ProximityPrize.SubmissionBinaryLower.uAYb
end ProofsCrossExtra65
section ProofsBetaClose62
section UnitBetaJoint62
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open Polynomial ubl ubY ubY.ubN u1R
open ubQ ucB ucP udk
open BetaKernel.NativeTypes ucw ucG ujy
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
local notation "Fld" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure Fld
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r}
theorem uCRS (F:wdt data) (five:F.j=5):
 3*(∑ i:I,wdW data (uh4 i))<=(data.source.natDegree:ℤ)+4550:=by
 let u:=F.d0.map jK
 let v:=F.e0.map jK
 have un:u≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr F.d_nonzero
 have vn:v≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr F.e_nonzero
 have cop:IsCoprime u v:=F.reduced.map (Polynomial.mapRingHom jK)
 have sz:u.natDegree=v.natDegree+8192:=by
  have hh:=data.degree_d
  rw[F.numerator,F.denominator,five,natDegree_pow,natDegree_pow] at hh
  unfold u v
  rw[natDegree_map,natDegree_map]
  norm_num at hh
  omega
 obtain ⟨P,b,f,ju,ev,src⟩:=uA8i _ u v (Ndom.map jK) un vn cop sz ujy.uAXS
 have he:P.U=data.source.map jK:=by
  rw[src,data.source_form,F.denominator,F.numerator,five,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,<-pow_mul,<-pow_mul]
  rfl
 let A:Finset I:=Finset.univ.filter fun i=>0<wdW data (uh4 i)
 let R:=A.map uh4
 have joint:Joint P R:=by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hm:=(Finset.mem_filter.mp hi).2
  unfold wdW at hm
  have hn:data.source.map jK≠0:=by rw[<-he];exact f.un
  have hr:(data.source.map jK).eval (uh4 i)=0:=
   (rootMultiplicity_pos hn).mp (by exact_mod_cast hm)
  have hw:(Ndom.map jK).eval (uh4 i)=0:=by
   change (Ndom.map jK).eval (jK (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,show Ndom.eval _=0 from ujw i,map_zero]
  have z:=hr
  rw[<-he,src,eval_add,eval_mul,hw,zero_mul,zero_add,eval_pow] at z
  have j:u.eval (uh4 i)=0:=by
   by_contra nz
   exact pow_ne_zero _ nz z
  rw[ju,he,ev]
  refine ⟨j,hr,?_⟩
  intro ve
  obtain ⟨a,b,eq⟩:=cop
  have h:=congrArg (Polynomial.eval (uh4 i)) eq
  simp [eval_add,eval_mul,j,ve] at h
 have bd:=umz.uAeU _ f joint
 rw[he,natDegree_map,show R.card=A.card from Finset.card_map _] at bd
 have sub:(∑ i:I,wdW data (uh4 i))<=(A.card:ℤ):=by
  have sep:(data.source.map jK).Separable:=
   (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
  calc
   _<=∑ i:I,if 0<wdW data (uh4 i) then (1:ℤ) else 0:=by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with ht
    ·unfold wdW
     exact_mod_cast rootMultiplicity_le_one_of_separable sep (uh4 i)
    exact le_of_not_gt ht
   _=_:=by rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaJoint62
section UnitBetaResult60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
local notation "∂" =>rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.ufn
open ProximityPrize.SubmissionBinaryLower.ufn.J60
open udk
namespace Jet60
variable {x:L} {A T V W J:G} {a H ρ τ y θ γ u i m:ℤ} {k l:ℕ}
set_option maxHeartbeats 1950000
end Jet60
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open Polynomial ubl ubY ubY.ubN u1R
open ubQ ucB ucP udk
open ujA uby
open BetaKernel.NativeTypes ubQ.Jet60
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
set_option linter.unusedSectionVars false
local notation "Fld" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure Fld
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r} {g:Fld}
section
def level (F:wdt data) (D₁:Lab data g):ℕ:=if 2<=F.j then D₁.j else 5
noncomputable def amount (F:wdt data) (D₁:Lab data g) (x:L):ℤ:=
 if level F D₁<=4\/D₁.j<=1 then D₁.fee x else 0
theorem xRP {F:wdt data} {D₁:Lab data g} {x:L}
 {k:ℕ} {a H ρ τ y t i m:ℤ}
 (B:Site k (level F D₁) a H ρ τ y t (D₁.fee x) i m):
 Site k (level F D₁) a H ρ τ y t (amount F D₁ x) i m:=by
 unfold amount
 split_ifs with hh
 ·exact B
 have h: ¬level F D₁<=4:=fun u =>hh (Or.inl u)
 exact ⟨B.kind,B.ha,B.ht,B.intt,B.nn,B.mn,B.one,B.two,B.node,B.low,B.mid,B.z,B.o,B.d,
  B.tri,B.out,(fun ek=>by
   obtain ⟨a1,a2,a3,a4,a5,_⟩:=B.extra ek
   exact ⟨a1,a2,a3,a4,a5,fun eq=>False.elim (h (by omega))⟩),
  fun e=>False.elim (h e),B.hit,by omega,by omega,fun e=>False.elim (h e),B.ext62,by omega,B.fresh1,by omega,B.node63,by omega,fun e=>False.elim (h e)⟩
theorem label (F:wdt data) (D₁:Lab data g)
 (h:level F D₁<=4):2<=F.j/\level F D₁=D₁.j:=by
 unfold level at *
 split_ifs at *<;>omega
theorem zYJ (P:Fld[X]) (i:I):
 po P (uh4 i)=(P.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 unfold po
 rw[show uh4 i=jK (BinaryIRSProfile.domain i) from rfl,
  <-eq_rootMultiplicity_map (jK).injective]
theorem grid (F:wdt data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0) (x:L) (h:level F D₁<=4):
 wtr (level F D₁) (zz (wdk D x) (wkv data x) (wdK data x) (wdW data x))
 (tt (po q x) (wdK data x) (wdW data x)) (D₁.fee x):=by
 obtain ⟨hf,e⟩:=label F D₁ h
 rw[e]
 exact lower F hf c qn D₁ x
theorem qBz (F:wdt data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0):
 (∑ x∈uoo data,amount F D₁ x)<=0:=by
 by_cases h:level F D₁<=4\/D₁.j<=1
 ·simp only[amount,ite_eq_left h]
  apply D₁.sum
  intro x hx
  have miss (f:L[X]) (cover:f.roots.toFinset⊆uoo data):
   f.rootMultiplicity x=0:=by
   rw[<-count_roots]
   exact Multiset.count_eq_zero.mpr (fun i=>hx (cover (Multiset.mem_toFinset.mpr i)))
  have empty:wdK data x=0:=by
   have no:¬0<wdK data x:=fun hp=>hx (by
    have u:=(XiB data x).mpr hp
    simp only[uoo,Finset.mem_union];exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr u)))))
   have nn:0<=wdK data x:=Int.natCast_nonneg _
   clear*-nn no;omega
  rcases h with h|h
  ·have f:=grid F D₁ c qn x h
   rw[empty] at f
   unfold zz tt po wdk wdW wkv ord at f
   rw[miss,miss,miss,miss,miss] at f
   ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
    exact f.miss
   all_goals intro y hy;clear*-hy;simp only[uoo,Finset.mem_union];tauto
  have f:=uAuC c qn D₁ x
  rw[empty] at f
  unfold zz tt po wdk wdW wkv ord at f
  rw[miss,miss,miss,miss,miss] at f
  ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
   rcases (by clear*-h;omega:D₁.j=0\/D₁.j=1) with e|e
   ·simpa using f.first e
   ·simpa using f.second e
  all_goals intro y hy;clear*-hy;simp only[uoo,Finset.mem_union];tauto
 simp[amount,h]
end
section
structure Marks (F:wdt data) (J J₄:Finset I):Prop where
 cap:∀ i,D.k i<=3
 prim:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
 hit:∀ i,((D.k i=1/\2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))\/
  (D.k i=2/\1<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)))->
   2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)->
   (if F.j<=2 then 16 else 32)<=q.rootMultiplicity (BinaryIRSProfile.domain i)->i∈J
 hit₄:∀ i,D.k i=1->2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)->
  2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)->
  (if F.j<=2 then 16 else 32)<=q.rootMultiplicity (BinaryIRSProfile.domain i)->
  (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0->i∈J₄
def mark (J:Finset I) (i:I):ℤ:=if i∈J then 1 else 0
def sample (F:wdt data) (D₁:Lab data g) (x:L) (k:ℕ) (a b:ℤ):Prop:=
 Site k (level F D₁) (wdk D x) (whf D x) (wkv data x) (wdK data x)
  (wdW data x) (tt (po q x) (wdK data x) (wdW data x)) (amount F D₁ x) a b
theorem atNode (F:wdt data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:wfO D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (i:I):
 sample F D₁ (uh4 i) (D.k i) (mark J i) (mark J₄ i):=by
 obtain ⟨liftY,_,_,_,row,hH3,hpole3,_⟩:=
  jRS data i ((M.cap i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
 have pos (hk:D.k i=3):wnE D i=1/\0<za7 data i:=
  uCaW data G i hk (M.prim i)
 obtain ⟨hL,h0,h3,_⟩:=uCTf row (M.cap i) pos hH3 hpole3
 have one:=data.uCRh i liftY G.middle row
 have enter (ha:1<=((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ))
  (hh:1<=ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom))
  (ht:4<=(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)):
  (if F.j<=2 then 16 else 32)<=q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have sy:=row.source_order
  have wr:=row.wronskian_order
  split_ifs with sm
  ·clear*-ha hh ht sy wr;split_ifs at sy<;>omega
  have div:=(uCNu F sm).trans (F.u45 (uh4 i))
  rw[jhf] at div
  unfold zI5 at div
  clear*-ha hh ht sy wr div;split_ifs at sy<;>omega
 have check (ht:0<wdK data (uh4 i)):
  po Ndom (uh4 i)=wdW data (uh4 i):=by
  rw[zYJ,uA96,(XnN i).2,Nat.cast_one]
  rw[jhf] at ht
  exact (row.source_order.trans (ite_eq_left ht)).symm
 have R:=fun h=>ready c G.qNonzero (uh4 i) h (check h)
 have fl:=grid F D₁ c G.qNonzero (uh4 i)
 unfold sample
 apply xRP
 simp only[Fcj,VvV,jhf,uA96,zYJ] at R fl ⊢
 rw[FfN D G.middle]
 refine xKG row (M.cap i) hL h0 h3 (fun hk=>(pos hk).1) hH3 one (xWM G i liftY row) D₁
  (fun h=>(label F D₁ h).2) R fl (by unfold mark;split_ifs<;>decide)
  (by unfold mark;split_ifs<;>decide) ?_ ?_ ?_ ?_
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inl ⟨hk,by clear*-ha;omega⟩) (Xk6 i G.middle hh)
   (enter (by clear*-ha;omega) hh ht)
  simp[mark,v]
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inr ⟨hk,by clear*-ha;omega⟩) (Xk6 i G.middle hh)
   (enter ha hh (by clear*-ht;omega))
  simp[mark,v]
 ·intro hk ha hh ht hu
  have v:=M.hit₄ i hk (by clear*-ha;omega) (Xk6 i G.middle hh)
   (enter (by clear*-ha;omega) hh ht) (u0 i hu)
  simp[mark,v]
 ·intro hk ha hh hu
  exact k2top i hk (M.prim i) (by clear*-ha;omega) (Xk6 i G.middle hh) (u0 i hu)
theorem outside (F:wdt data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:wfO D p q r) (x:L) (out:Outside x):
 sample F D₁ x 4 0 0:=by
 obtain ⟨liftY,_,row,hpole⟩:=
  uA9e data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x out
 have hpole':wdK data x=0->wkv data x<0->
  BetaExteriorPoleClass (wdk D x) (u2P D x) (wkv data x) (wdW data x):=by
  intro ht hr
  have ht0:(data.d.map jK).rootMultiplicity x=0:=by
   unfold wdK at ht;exact_mod_cast ht
  exact hpole ht0 hr
 obtain ⟨hD,ho,he⟩:=uCTd row hpole'
 have check (ht:0<wdK data x):po Ndom x=wdW data x:=by
  rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x out),Nat.cast_zero]
  exact (row.source_unit_at_denominator_root ht).symm
 unfold sample
 apply xRP
 rw[FX2 D G.middle x out]
 exact qt6 row hpole' (uCZT G x liftY row) hD ho (fun i j k=>(he i j k).1) (uCCC G x liftY row) D₁ (fun h=>(label F D₁ h).2)
  (fun h=>ready c G.qNonzero x h (check h)) (grid F D₁ c G.qNonzero x)
end
section
theorem zxL (D:ubN) (cap:∀ i,D.k i<=3) (w:Rate):
 (∑ i:I,w.node (D.k i))=w.z*D.n0+w.o*D.n1-w.v*D.n3:=by
 have hterm (i:I):w.node (D.k i)=
  (if D.k i=0 then w.z else 0)+(if D.k i=1 then w.o else 0)-
  (if 3<=D.k i then w.v else 0):=by
  have hi:=cap i
  simp only[Rate.node,show D.k i=3↔3<=D.k i by clear*-hi;omega]
 have hc0:(Finset.univ.filter fun i:I=>D.k i=0).card=D.n0:=by
  unfold ubN.n0;congr 1
 have hc1:(Finset.univ.filter fun i:I=>D.k i=1).card=D.n1:=by
  unfold ubN.n1;congr 1
 have hc3:(Finset.univ.filter fun i:I=>3<=D.k i).card=D.n3:=by
  unfold ubN.n3;congr 1
 simp_rw[hterm]
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,
  <-Finset.sum_filter,<-Finset.sum_filter,<-Finset.sum_filter,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,hc0,hc1,hc3]
 simp only[nsmul_eq_mul]
 ring
theorem zLW (D:ubN) (w:Rate):
 (∑ i:I,w.pen (D.k i) (wdk D (uh4 i)))=
  w.e*(ujU D).card:=by
 have pt (i:I):w.pen (D.k i) (wdk D (uh4 i))=
  if D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then w.e else 0:=by
  rw[Fcj]
  have mult:=rootMultiplicity_pos (x:=BinaryIRSProfile.domain i) D.ucc
  unfold Rate.pen wnE
  simp only[Polynomial.IsRoot] at mult
  have cond:1<=((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ)↔
   (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
   refine Iff.trans ?_ mult
   clear*-mult;omega
  simp only[cond]
 simp only[pt,<-Finset.sum_filter,ujU,Finset.sum_const,nsmul_eq_mul]
 ring
theorem sum_mark (J:Finset I):(∑ i:I,mark J i)=(J.card:ℤ):=by
 simp[mark,<-Finset.sum_filter]
theorem qEy (F:wdt data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0) (x:L)
 (m:0<wdK data x->po Ndom x=wdW data x):
 wdd D₁.j (wdk D x) (wkv data x) (wdK data x) (wdW data x)
  (tt (po q x) (wdK data x) (wdW data x)) (amount F D₁ x):=by
 have eq (e:D₁.j<=1):amount F D₁ x=D₁.fee x:=by
  exact if_pos (Or.inr e)
 have f:=uAuC c qn D₁ x
 refine ⟨⟨?_,f.firstEven,?_,f.secondEven⟩,?_,?_⟩
 ·intro h;rw[eq (by omega)];exact f.first h
 ·intro h;rw[eq (by omega)];exact f.second h
 ·intro level ht
  have hp:0<wdK data x:=by omega
  exact (ready c qn x hp (m hp)).zfI D₁ level ht
 intro hr
 have r:=ready c qn x hr.1 (m hr.1)
 have b:=r.uB7r D₁ (Int.natCast_nonneg _) hr
 refine ⟨b.parity,?_,?_,b.shifted⟩
 ·intro h;rw[eq (by omega)];exact b.first h
 ·intro h;rw[eq (by omega)];exact b.second h
private theorem zkk {x:L} {A V e:FractionRing L[X]} {a m:ℤ}
 (ha:Ge x A a) (hV:Ge x (V+e) (-m)) (he:Ge x e 0):
 Ge x (rationalDerivative (A*V)) (min a (a-m)-1):=by
 have p:Ge x (A*(V+e)) (min a (a-m)):=
  (ha.prod hV).weak (by omega)
 have q:Ge x (A*e) (min a (a-m)):=
  (ha.prod he).weak (by omega)
 have z:=p.add q
 have eq:A*(V+e)+A*e=A*V:=by
  rw[mul_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 rw[eq] at z
 exact z.diff (Or.inl le_rfl)
private theorem zyC {x:L} {V:FractionRing L[X]} {k:ℕ} {a H ρ τ y m:ℤ}
 (budget:0<=m->m<=2*(a+2*ρ)+2-(if k=4 then 0 else ufX k))
 (h:Ge x (rationalDerivative V) (min a (a-m)-1)) (g:u9T x V a H ρ τ y):
 wmb k a H ρ τ y:=by
 intro ht ha hb hc
 have hl:min a (-a-4*ρ-2+(if k=4 then 0 else ufX k))-1<=min a (a-m)-1:=by
  by_cases hm:0<=m
  ·have p:=budget hm
   clear*-p;omega
  ·clear*-hm;omega
 exact g ht ha hb hc _ (h.weak hl)
private theorem zKF (G:wfO D p q r) (cap:∀ i,D.k i<=3) (i:I):
 wmb (D.k i) (wdk D (uh4 i)) (whf D (uh4 i))
  (wkv data (uh4 i)) (wdK data (uh4 i)) (wdW data (uh4 i)):=by
 obtain ⟨liftY,_,_,vn,row,_,_,_⟩:=jRS data i ((cap i).trans (by decide))
  G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
 let x:=BinaryIRSProfile.domain i
 let m:ℤ:=-ord x (planeValue S+planeMap liftY)
 have ha:Ge (uh4 i) (pol (D.gj 2)) (wnE D i):=by
  right
  rw[pol,extend_algebraMap,ord_algebraMap]
  unfold wnE
  rw[show uh4 i=jK x from rfl,<-eq_rootMultiplicity_map (jK).injective]
 have ve:Ge (uh4 i) (extend jK (planeValue S)+pol liftY) (-m):=by
  right
  rw[pol,<-map_add,show uh4 i=jK x from rfl,ord_extend jK x _ vn]
  dsimp[m]
  simp only [neg_neg,le_refl]
 have hu:Ge (uh4 i) (pol liftY) 0:=by
  right
  rw[pol,extend_algebraMap,ord_algebraMap]
  positivity
 have d:=zkk ha ve hu
 have g:=xWM G i liftY row
 rw[Fcj,FfN D G.middle,VvV,jhf,uA96]
 apply zyC (m:=m) (V:=zv S) ?_ d g
 intro hn
 have hw:=row.plane_pole hn
 rw[row.determinant_order] at hw
 simpa only[m,x,wnE,za7,if_neg (show D.k i≠4 by have:=cap i;clear*-this;omega)] using hw
private theorem zC2 (G:wfO D p q r) (x:L) (out:Outside x):
 wmb 4 (wdk D x) (whf D x) (wkv data x)
  (wdK data x) (wdW data x):=by
 obtain ⟨liftY,_,row,_⟩:=uA9e data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x out
 let e:FractionRing L[X]:=algebraMap L[X] (FractionRing L[X]) liftY
 let m:ℤ:=-ord x (extend jK (planeValue S)+e)
 have ha:Ge x (pol (D.gj 2)) (wdk D x):=(wvN x _ D.ucc).ge
 have ve:Ge x (extend jK (planeValue S)+e) (-m):=Or.inr (by simp only [m,neg_neg,le_refl])
 have hu:Ge x e 0:=by
  right
  rw[show e=algebraMap L[X] (FractionRing L[X]) liftY from rfl,ord_algebraMap]
  positivity
 have d:=zkk ha ve hu
 have g:=uCCC G x liftY row
 rw[FX2 D G.middle x out]
 apply zyC (k:=4) (m:=m) (V:=zv S) ?_ d g
 intro hn
 have hw:=row.plane_pole
 rw[row.determinant_order] at hw
 rw[if_pos (show (4:ℕ)=4 by rfl),sub_zero]
 change m<=2*(wdk D x+2*wkv data x)+2
 have hwb:m<=2*(wdk D x+2*wkv data x):=by
  simpa only[m,e,wdk,wkv] using hw
 clear*-hwb;omega
open ucb ucg udD udj ucZ ucV ucK ucu
local notation "K" =>BinaryIRSProfile.Field
theorem wqh {D:ubN} {S:ubh D} {p q r:K[X]}
 (data:NativeFlatBetaData S p q r) (G:wfO D p q r)
 (p0:S.P0=0) (m21:S.M21≠0):
 2*((ujU D).card:ℤ)<=((D.gj 2).natDegree:ℤ)+(denominator (D.gj 2)).natDegree:=by
 let w:J60.Rate:=⟨0,0,0,0,0,2,0⟩
 have nodes:(Finset.univ:Finset I).map uh4 ⊆ uoo data:=by
  intro x hx
  simp only[uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hn (i:I):
  w.pen (D.k i) (wdk D (uh4 i))<=
   wdk D (uh4 i)+wdk D (uh4 i)%2:=by
  have ha:0<=wdk D (uh4 i):=Int.natCast_nonneg _
  unfold J60.Rate.pen
  dsimp [w]
  clear*-ha;split_ifs<;>omega
 have hsum:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hn i)
 have hb:=Finset.sum_le_sum_of_subset_of_nonneg nodes
  (fun x _ _ =>show 0<=wdk D x+wdk D x%2 from by
   have ha:0<=wdk D x:=Int.natCast_nonneg _
   clear*-ha;omega)
 rw[Finset.sum_map] at hb
 have hs:=hsum.trans hb
 rw[J60.zLW,Finset.sum_add_distrib] at hs
 obtain ⟨ha,_,_,_,ho⟩:=jd1 data
 rw[ha,ho] at hs
 change 2*((ujU D).card:ℤ)<=_ at hs
 exact hs
theorem xuC {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
 (cap:∀ i,f.k i<=3) (many:ubx.A<=Az.card):
 G_val f.WF f.k Az<=(f.WF:ℤ)-5242874+4*count f.k 0+2*count f.k 1-
  2*count f.k 3-235920:=by
 have split (i:I):
  2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
   (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
  have hi:=cap i
  interval_cases f.k i<;>decide
 have forced:=uADf.upI d
 have one (k:ℕ):(Az.filter (fun i=>f.k i=k)).card<=count f.k k:=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have third:Az.filter (fun i=>f.k i=3)=three f:=by
  ext i
  simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
  exact ⟨And.right,fun hi=>⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hi⟩⟩
 have charge:=uld.uz9 d cap
 rw[charge]
 simp_rw[split]
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
 simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
  third,show (three f).card=count f.k 3 from rfl]
 have manyZ:(1476740:ℤ)<=Az.card:=by exact_mod_cast many
 have h0:((Az.filter (fun i=>f.k i=0)).card:ℤ)<=count f.k 0:=by exact_mod_cast one 0
 have h1:((Az.filter (fun i=>f.k i=1)).card:ℤ)<=count f.k 1:=by exact_mod_cast one 1
 linarith only[manyZ,h0,h1]
open ubQ.Jet60
private theorem qmq {k l:ℕ} {a H r τ y t p i m:ℤ}
 (s:Site k l a H r τ y t p i m):
 (if k=2/\1<=a then (1:ℤ) else 0)<=
  8*a+20*r-8*τ+y+(if k=0 then 12 else 0)+(if k=1 then 7 else 0)-(if k=3 then 16 else 0):=by
 have cap:=s.kind
 interval_cases k
 ·have y0:=s.node (by decide)
  simp only [show ¬(0:ℕ)=2 by decide,false_and,if_false,if_true,show ¬(0:ℕ)=1 by decide,
   show ¬(0:ℕ)=3 by decide,add_zero,sub_zero]
  have h:=(s.z rfl).1
  split_ifs at y0<;>omega
 ·have hy:=s.node (by decide)
  obtain ⟨hd,_,h,_,_⟩:=s.o rfl
  norm_num
  by_cases eq:8*a+20*r-8*τ=-8
  ·have ty:0<τ:=(h eq).1
   rw[if_pos ty] at hy
   omega
  ·split_ifs at hy<;>omega
 ·have hy:=s.node (by decide)
  obtain ⟨hd,h,_,_,_,_⟩:=s.d rfl
  norm_num
  by_cases ha:1<=a
  ·rw[if_pos ha]
   rcases h with ⟨hz,he⟩ | ⟨hp,he⟩
   ·rw[if_neg (by omega)] at hy
    omega
   ·rw[if_pos hp] at hy
    omega
  ·rw[if_neg ha]
   split_ifs at hy<;>omega
 ·have hy:=s.node (by decide)
  have hd:=(s.tri rfl).1
  norm_num
  split_ifs at hy<;>omega
 ·have h:=s.out rfl
  norm_num
  omega
def qkv (p:Mix) (r:Rate) (h ν:ℤ) (l j:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m->h∣τ->
 wmi a H ρ τ->wdd j a ρ τ y t φ->wmb k a H ρ τ y->
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (wci h τ) φ+r.node k+(r.i*i+r.m*m)+(if k<=3 then ν*y else 0)
def Invoices (h:ℤ) (l j:ℕ) (A R H Y₀ U C B Yn n0 n1 v den E i m:ℤ):Prop:=
 ∀ (p:Mix) (r:Rate) (ν:ℤ),qkv p r h ν l j->
  r.den*den+r.e*E<=p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B+
   (r.z*n0+r.o*n1-r.v*v)+(r.i*i+r.m*m)+ν*Yn
def zPf (h A:ℤ) (order l j:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ R H Y₀ S U C B Yn:ℤ,Bounds W A R H Y₀ S U C B/\A<=W/\
  (order=5->3*Yn<=S+4550)/\Invoices h l j A R H Y₀ U C B Yn n0 n1 v den E i m
theorem zq0 (F:wdt data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:wfO D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0):
 zPf F.order (D.gj 2).natDegree F.j (level F D₁) D₁.j (wfE D) D.n0 D.n1 D.n3
  (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=jd1 data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear*-this;omega
 have lead:=Vqy data G p0 m21
 refine ⟨spatialDegree data.R,∑ x∈s,whf D x,∑ x∈s,wdW data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,wci F.order (wdK data x),∑ x∈s,amount F D₁ x,
  ∑ i:I,wdW data (uh4 i),
  ⟨VR0 data G M.cap,lead.1,hsy,he,VwP F s,
   Int.natCast_nonneg _,qBz F D₁ c G.qNonzero,Xen data G⟩,lead.2,uCRS F,?_⟩
 intro b w ν test
 let cost (x:L):ℤ:=b.eval (8*wdk D x+20*wkv data x-8*wdK data x)
  (whf D x) (wdk D x) (wdW data x) (wdK data x)
  (wci F.order (wdK data x)) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
  w.den*(wdk D (uh4 i)%2)+w.pen (D.k i) (wdk D (uh4 i))<=
  cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i)+ν*wdW data (uh4 i):=by
  have h:=test (atNode F D₁ c G M i) (F.u45 _) (by
   obtain ⟨_,_,_,_,_,_,_,h⟩:=jRS data i ((M.cap i).trans (by decide))
    G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[Fcj,VvV,jhf,FfN D G.middle]
   exact h) (qEy F D₁ c G.qNonzero _ (by
    intro ht
    have site:=atNode F D₁ c G M i
    unfold sample at site
    have hy:=site.node (M.cap i)
    rw[zYJ,(XnN i).2,Nat.cast_one]
    exact (hy.trans (if_pos ht)).symm)) (zKF G M.cap i)
  rw[if_pos (M.cap i)] at h
  exact h
 have hext (x:L) (hx:x∈ext):w.den*(wdk D x%2)<=cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain ⟨_,_,_,_,raw72⟩:=uAim data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x hout
  have pole:wmi (wdk D x) (whf D x) (wkv data x) (wdK data x):=by
   rw[FX2 D G.middle x hout]
   exact raw72
  have site:=outside F D₁ c G x hout
  have h:=test site (F.u45 x) pole (qEy F D₁ c G.qNonzero x (by
   intro ht
   rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x hout),Nat.cast_zero]
   unfold sample at site
   exact ((site.out rfl).2.1 ht).symm)) (zC2 G x hout)
  simpa [Rate.pen,Rate.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,sum_mark,sum_mark]
 have hyMark:(∑ i:I,ν*wdW data (uh4 i))=
  ν*∑ i:I,wdW data (uh4 i):=by rw[Finset.mul_sum]
 have all:
  (∑ x∈s,w.den*(wdk D x%2))+w.e*(ujU D).card<=
  (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card)+
   ν*(∑ i:I,wdW data (uh4 i)):=by
  rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   Finset.sum_add_distrib,hp,hyMark,zLW,zxL D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[<-Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact all
theorem geometry {W A R H Y0 S U C B Yn n m v z E i j h:ℤ} {l k:ℕ}
 (b:Bounds W A R H Y0 S U C B) (bill:Invoices h l k A R H Y0 U C B Yn n m v z E i j):
 2097176+16*v+E<=8*W+12*n+7*m:=by
 have paid:=bill ⟨1,0,0,1,0,0,0⟩ ⟨12,7,16,0,0,1,0⟩ 0 (by
  intro k a H r τ y t φ i m s _ _ _ _
  have hs:=qmq s
  simp [Rate.pen,Rate.node,Mix.eval]
  linarith only[hs])
 simp [Mix.eval] at paid
 linarith only[paid,b.hu,b.hy]
end
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaResult60
end ProofsBetaClose62
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60.Flat6477
open ubQ ubQ.Jet60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
theorem qc1 {u:Int} (hu:0<=u):wci 1 u=u-u%2:=by
 unfold wci ucQ
 repeat (first | split | omega)
theorem qc2 {u:Int} (hu:0<=u) (dv:(2:Int) ∣ u):wci 2 u=u-u%4:=by
 unfold wci ucQ
 repeat (first | split | omega)
theorem qc4 {u:Int} (hu:0<=u) (dv:(4:Int) ∣ u):wci 4 u=u-u%8:=by
 unfold wci ucQ
 repeat (first | split | omega)
theorem readyAux {a H D r u y t:Int} (ha:0<=a) (ht:0<=t)
 (hy:0<=y/\y<=1) (hu:0<u) (d:D=8*a+20*r-8*u) (lo : -12<=D) :
 uiu a r u y t:=by
 refine ⟨hu,ht,?_,by omega⟩
 unfold ufA
 simp only [le_min_iff]
 refine ⟨by omega,by omega,by omega⟩
theorem deepAux {j:Nat} {a H r u y t p:Int} (info:wdd j a r u y t p)
 (lev:2<=j) (ha:0<=a) (ht:0<=t) (hy:0<=y/\y<=1) (hu:0<=u)
 (lo : -12<=8*a+20*r-8*u) :
 t%2=0/\(a+y+r-2*u)%2=0/\
 (u=2->t=2->a+y=4->r=0->False)/\
 (u=0\/a+y+r-2*u+t>=0\/(a+y+r-2*u+t)%4=0):=by
 have t0:=info.floor.secondEven lev
 have z0:=info.floor.firstEven (by omega)
 unfold zz at z0
 refine ⟨t0,z0,fun u2 t2 eq r0 => info.zfI lev u2 t2 eq r0 hy.1 hy.2,?_⟩
 by_cases up:0<u
 ·have sh:=((info.law (readyAux (H:=H) ha ht hy up rfl lo)).shifted lev).1
  unfold zz wd1 at sh
  omega
 omega
theorem feeAux {j:Nat} {a H r u y t p:Int} (info:wdd j a r u y t p)
 (lev:j<=1) (ha:0<=a) (ht:0<=t) (hy:0<=y/\y<=1) (hu:0<=u)
 (lo : -12<=8*a+20*r-8*u) (eq:2*t=a+H+y) :
 let z:=a+y+r-2*u;
 -1<=p/\(u=0\/2*p>=-z-t-2)/\(z%2≠0\/t%2≠0\/p>=0)/\
 (u=0\/z>=0\/z%2=0)/\(u=0\/z+t>=0\/(z+t)%2=0)/\
 (u=0\/z≠ -8\/t≠2\/p>=4)/\
 (u≠2\/a≠2\/H≠2\/r≠0\/y≠0\/p>=1):=by
 have hf:=info.floor.first
 have hs:=info.floor.second
 unfold zz at hf
 have fp : -1<=p/\((a+y+r-2*u)%2≠0\/t%2≠0\/p>=0):=by
  clear *- lev hf hs
  omega
 by_cases up:0<u
 ·have aux:=readyAux (H:=H) ha ht hy up rfl lo
  obtain ⟨⟨pa,pb⟩,fst,snd,_⟩:=info.law aux
  unfold zz at pa pb fst snd
  have nonneg:=aux.2.2.1
  have special:u=2->a=2->H=2->r=0->y=0->1<=p:=by
   intro eu ea eh er ey
   subst u a H r y
   have et:t=2:=by omega
   subst t
   simp [wfi,ufA] at fst snd
   clear *- fst snd lev;omega
  unfold wfi at fst
  dsimp only
  have weak:=fp.1
  refine ⟨fp.1,?_,fp.2,?_,?_,?_,?_⟩
  ·clear *- lev weak ht nonneg fst snd
   by_cases h:0<=a+y+r-2*u+t
   ·omega
   rcases (show j=0\/j=1 by omega) with e|e
   ·have f:=fst e
    clear *- ht nonneg f h;omega
   ·have f:=snd e (by omega)
    clear *- ht nonneg f h;omega
  ·clear *- pa;omega
  ·clear *- pb;omega
  ·clear *- lev nonneg fst snd;omega
  ·clear *- special;omega
 dsimp only
 clear *- hu up fp
 omega
theorem outsideAux {l:Nat} {a H r u y t p i m:Int}
 (s:Site 4 l a H r u y t p i m) :
 u=0\/4*a<=8*a+20*r-8*u+4*H\/a+16*u+3*H<=8*a+20*r-8*u\/3*a+32*u<=8*a+20*r-8*u:=by
 obtain ⟨th,g,v,b⟩:=(s.ext62 rfl).1
 have alt:=b.minimum_alternative
 have wr:=b.wronskian_order
 have ct:=b.middle_wronskian_contact
 have pos:=b.source_unit_at_denominator_root
 have nn:=s.ht
 rcases alt with g|g|g <;> omega
theorem oddAux {l:Nat} {a H r u y t p i m:Int} (s:Site 1 l a H r u y t p i m)
 (jl:3<=l/\l<=4) (par:(a+y+r-2*u+t)%4=0) :
 8*a+20*r-8*u≠ -8\/u<8\/3*t+(a+y+r-2*u)>=0\/(3*t+(a+y+r-2*u))%8=0:=by
 by_cases de:8*a+20*r-8*u=-8
 ·by_cases big:8<=u
  ·have h:=(s.hard jl.2 big (Or.inl ⟨rfl,de⟩)).odd jl.1
   unfold wd1 at h
   omega
  omega
 omega
section
open ProximityPrize.SubmissionBinaryLower.ReceiptTree ProximityPrize.SubmissionBinaryLower.FQ
set_option maxHeartbeats 15000000
set_option maxRecDepth 18000
private def qr0:List R:=[.lt (.v 21) (.k 2),
 .lt (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.mul 26 (.v 2)) (.mul 155 (.v 1))) (.mul 5 (.v 0))) (.mul 4 (.v 5))) (.mul 160 (.v 4))) (.mul 200 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 557)) (.mul 10 (.v 9))) (.mul 37 (.v 10))) (.add (.mul 95 (.v 21)) (.k 0)),
 .eq (.k 0) (.v 23),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 4),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .le (.v 0) (.add (.add (.v 2) (.v 1)) (.k 14)),
 .eq (.v 17) (.k 0),
 .eq (.v 16) (.k 0),
 .ge (.v 10) (.k 0),
 .ge (.v 9) (.k 0),
 .ge (.v 4) (.k 0),
 .ge (.v 2) (.neg (.k 12)),
 .ge (.v 1) (.neg (.k 1)),
 .ge (.v 0) (.k 0)]
private def qp0:List P:=[.either (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.gt (.v 4) (.k 0)))) (.both (.atom (.eq (.v 5) (.k 0))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.k 16)))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 13)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 20))))))]
private theorem qf0:verify 48 (sub 4) qr0 qp0 (cutTable 11 0x10261f8e40128006fe6a00cc0937b35004df8d4018) 0xd200298c0224308d40c1ea40e01c1a533860aec10643030018bec0416a4001f18048a611520700e0d0f9c32081411b04190c0c0062fb01058139100002444011cec08323092e4c220272488009bd0195030580a61015223042901fb66060c007023720000a808010208200c5f606321828d960c821c3c046e81001c22a41273985430b00a0080012d80c0500804ea09850c224a308500e1ea8305e40c1244065f18142c9c0c80800057820048760214d848506104a183c057890d8518280f0481f064202df0c0818563a300280c03a404331815482403844667100dd830a060b00701c0c1696300280c0336302e90514824038453671027d830a060b0073d58182ca807908008b580494602ad98114822038415b70f01c1c3d305b74c142fb040030612040c00103008010092103588160c5250503000f8c0231308a9038070687ce19a40a08d820c860600317d8082c84a06012200102c24a40f01c1da40b32181fe80c0082030185015010000410400814b100916b0a29044070800a5901f043870f4c16643048bec1000c18440000302276418000f0085ce0790302a62c2b5414520900e116418406470f17d82401c3140600159c11686063d585b482aa41301c245a308940c182fb0500405a00c0028300f94102060ca20800aa905ac82e104c4a803000a0c03e50208182a881c026a414b20a84121190110000c8000001282=true:=by decide +kernel
theorem row4_0 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=-1))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=-12))
 (h4:(u>=0))
 (h5:(u % 4=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H+16)\/(a+16*u+3*H<=D+13)\/(3*a+32*u<=D+20))
 (h13:(t % 2=0))
 (h14:((z+t) % 4=0))
 (h15:(a<=D+H+14))
 (h16:(y>=0))
 (h17:(y<=1))
 : 26*D+155*H+5*a-4*y-160*u+200*(u-u%8)+0*p+557+10*i+37*m>=95*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 8)<=4):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 8)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_az:(0=(z% 2)):=by clear *- h0 h2 h4 h5 h6 h7 h13 h14;omega
 exact runQ 4 qf0 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_lt_of_pos _ (by decide)),bad,extra_az,extra_za,extra_f0,extra_ur,h17,h16,h15,h14,h13,h10,h9,h4,h3,h1,h0,trivial⟩
  ⟨h11,h12,trivial⟩
private def qr1:List R:=[.lt (.v 21) (.k 2),
 .ge (.v 21) (.k 0),
 .lt (.v 29) (.k 8),
 .ge (.v 29) (.k 0),
 .lt (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.mul 26 (.v 2)) (.mul 155 (.v 1))) (.mul 5 (.v 0))) (.mul 4 (.v 5))) (.mul 160 (.v 4))) (.mul 200 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 265)) (.mul 10 (.v 9))) (.mul 37 (.v 10))) (.add (.mul 95 (.v 21)) (.k 0)),
 .eq (.k 0) (.v 23),
 .eq (.k 0) (.v 22),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 4),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .le (.v 0) (.add (.add (.v 2) (.v 1)) (.k 14)),
 .eq (.v 17) (.k 0),
 .eq (.v 16) (.k 0),
 .ge (.v 10) (.k 0),
 .ge (.v 9) (.k 0),
 .ge (.v 7) (.k 0),
 .ge (.v 4) (.k 0),
 .ge (.v 2) (.neg (.k 8)),
 .ge (.v 1) (.neg (.k 1)),
 .ge (.v 0) (.k 0)]
private def qp1:List P:=[.either (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.gt (.v 4) (.k 0)))) (.both (.atom (.eq (.v 5) (.k 0))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.k 12)))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 11)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 15)))))),
 .either (.atom (.lt (.v 4) (.k 4))) (.either (.atom (.lt (.v 0) (.k 2))) (.either (.atom (.lt (.v 1) (.k 1))) (.atom (.ge (.v 9) (.k 1))))),
 .either (.atom (.lt (.v 4) (.k 4))) (.either (.atom (.gt (.v 4) (.k 4))) (.either (.atom (.lt (.v 0) (.k 3))) (.either (.atom (.gt (.v 0) (.k 3))) (.either (.atom (.lt (.v 3) (.k 0))) (.either (.atom (.gt (.v 3) (.k 0))) (.either (.atom (.lt (.v 1) (.k 4))) (.either (.atom (.gt (.v 1) (.k 4))) (.atom (.ge (.v 10) (.k 1)))))))))),
 .either (.atom (.lt (.v 2) (.neg (.k 8)))) (.either (.atom (.gt (.v 2) (.neg (.k 8)))) (.either (.atom (.lt (.v 4) (.k 8))) (.either (.atom (.ge (.add (.mul 3 (.v 7)) (.v 6)) (.k 0))) (.atom (.eq (.v 29) (.k 0))))))]
private theorem qf1:verify 48 (sub 4) qr1 qp1 (cutTable 31 0x10471fcdbf837f39027208940018532f069f8f3e1a81370261ecd40938233046e00d401e7e36fe6a00940187e39024a0c941187d39004e14dc019) 0x4db0006e0222008b4c0600e540a0bc16038494827a4160a1a180148041b81488082d303005690302f0700e15520b136c3416032040000d590059630323ac10340cc81835ab70e961841d16141bd85fc8319030d067d0c002b8053460317c0e5f3041063e8e1a26b07320c205b309cd8e2c2530bd1060350d686001a1808be6030dc0c017a40d0bc1e2b309168c2a03859482e7ab0d861ba1408c00a030086e042201882c0c01240b8585e0d26d844070a290542cc004108009998060c6036498140260860a0bc1a03851482b5030b936c32160f80134601023020085f0317cc0e4162fc304d60d64183cb66129b1c504a616a20b8689921000045a40089e066205c5ac1a023a40704e0f03c24099240a378c2c3c30b843590301864047440003a21002132440209e0862068264921c138440f0a01d1122ede30c0f0c3316b0e061001100401801c024c5c18ae0800840222019101c881c21e441e07a200040c028414820ba106c071083a0e825a1f80020606a2865104806988380c80607e7c7ba40005c02c40400814d82c2f06110380709a90509b6180ad20000801002203020047d02c2f06110380709a9050e96180a1a18005a605009d205950303f0686e0e220780e14520a936c321634300280c022d303805e9034a81c1b840882203859482e4db0d858442100046c0400c6ec0c04d34056903aa0613034ba0500884917f098650461aa818782d406000b581c83cbe612641851082a2530d5106ce83c4130f85100c0028300d14268831441c01e6210039e1d9b4c001b80b480ce40b00e0bc26441401c32a41a0cd8782a6c6004b180c37029eac1a022178589f6174d9c6c070e29077484016343004d8c049630206e063d583804b48281785c9f6184d9c70070ea9078303700510048060240181c68165515e20c87f1c1018742708002830087e0440181e8a1cc411081866883b451e0230a6d180004388016418080a78805e61844882a36b0be40c350c30d8c8c3c029e48f928c401f8843508004403220280a80f9100300021004880e4408120321060002202110180808841400088160400044021190300002602243a302e39383716180050601201810880a2248416a28c858c34c420092d14180100602a284840c294418a20e00f3108020d8acd6806000190200b48080182fb0791048070ba90603361c720e851a1980a0100025b022f8c10440c0dc2140308aa0c254038b128c2e1f863a836166d30069015c81401a1f84437091104c070c290643361d0a020820039c60269180c170445ac1601e1784ea7615821c60d261901c34a41b0c029620000c908012f9808170480800a59022178507a616c91864070da90722d6200c0fc01840240181a8a14c40da288840c2a03e1058641f8030802440620182188174410111a20a8401539000307040089291008044440290c010120783e8826125248a54ec2a103040c030712397230f05e1f0d1e1801bc60111c0406044038195101005644090ae15620b00c0922e1386c064881c51d894330800203013100e080e340e420aa145c6a30c41c09e4d8006f60107c051d302d101d366151a0b2945e5861ac25873c8441fb128609e006f18044701011d100a17fc40381f1015c2ac41605ff245c270d0f0c4516b1286111eac005f3022d0c122b38780a87e190dc345a30f80e205210e90902c6801040122031901c682242862c341b08086b2000056c80211c0602f8402210555b717d21866f861a03aa206c1f8f250c402831086040c0104068204806b143d0a2c841f0240800020701103e4d8001f00c74c0944064d9850682aa5169618670961b1bd883c8421fb1206040c004402c20387e0a6208d105845e883610000440e0223420031008880a02462a351d063130220010110380980d88e0317f38c01363008082100c0b82a2d60d0118218482f0ad4ec2e9b38d80e1c520e8617060c001f814880e40304d1044449082d841a621004969615951487e004018068a0b450c08184006988380e504e4c00044010221220000101129000008c000026c0004c40001360000005000005000001900004b0000136000054000017600000128c=true:=by decide +kernel
theorem row4_1 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=-1))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=-8))
 (h4:(u>=0))
 (h5:(u % 4=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H+12)\/(a+16*u+3*H<=D+11)\/(3*a+32*u<=D+15))
 (h13:(t % 2=0))
 (h14:((z+t) % 4=0))
 (h15:(u < 4)\/(a < 2)\/(H < 1)\/(i>=1))
 (h16:(u < 4)\/(u > 4)\/(a < 3)\/(a > 3)\/(r < 0)\/(r > 0)\/(H < 4)\/(H > 4)\/(m>=1))
 (h17:(D < -8)\/(D > -8)\/(u < 8)\/(3*t+z>=0)\/((3*t+z) % 8=0))
 (h18:(a<=D+H+14))
 (h19:(y>=0))
 (h20:(y<=1))
 : 26*D+155*H+5*a-4*y-160*u+200*(u-u%8)+0*p+265+10*i+37*m>=95*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 8)<=4):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 8)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_dg:(0=(D% 4)):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_az:(0=(z% 2)):=by clear *- h0 h2 h4 h5 h6 h7 h13 h14;omega
 exact runQ 4 qf1 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),bad,extra_az,extra_dg,extra_za,extra_f0,extra_ur,h20,h19,h18,h14,h13,h10,h9,h8,h4,h3,h1,h0,trivial⟩
  ⟨h11,h12,h15,h16,h17,trivial⟩
private def qr2:List R:=[.ge (.v 20) (.k 0),
 .lt (.v 21) (.k 2),
 .lt (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.mul 26 (.v 2)) (.mul 155 (.v 1))) (.mul 5 (.v 0))) (.mul 4 (.v 5))) (.mul 160 (.v 4))) (.mul 200 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 0)) (.mul 10 (.v 9))) (.mul 37 (.v 10))) (.add (.mul 95 (.v 21)) (.k 100)),
 .eq (.k 0) (.v 23),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 4),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .le (.v 0) (.add (.add (.v 2) (.v 1)) (.k 14)),
 .ge (.v 0) (.k 1),
 .eq (.v 17) (.k 0),
 .eq (.v 16) (.k 0),
 .ge (.v 10) (.k 0),
 .ge (.v 9) (.k 0),
 .ge (.v 4) (.k 0),
 .ge (.v 2) (.k 0),
 .ge (.v 1) (.k 0)]
private def qp2:List P:=[.either (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.gt (.v 4) (.k 0)))) (.both (.atom (.eq (.v 5) (.k 0))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.neg (.k 4))))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 3)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 5))))))]
private theorem qf2:verify 48 (sub 4) qr2 qp2 (cutTable 19 0x10266001c01a8825086a0cc419c82350049f81c09c80330262049c2037c35004dfcd4018) 0x1a40053180448615a8184d482407844a671015d82cc860900617d8142c170046ec0209ae40b031e102873309ea6c25363887fcc1808fc4055d01c08898060b014020002a601018f20082a616520981e12c79c4540610135834c860a00717d81830b4091080039d804054080219184d72612a81c46447100137a032a060b014c2029480fdb3030608d810011bb018442100b5030c208c2be130a011092240697407028a101ba4090269a0202cd0600739805f86043a1815482a07850fc7130e9c48d960e3218340245f6080c34081800206010020164208b103818ccc83e6002202140c0a40b0e290640f0c69050c861000d101830280700800035c20040516804e0186bc83237b0c6b8e2c11b0a4b0c20340d012760302cc407d080007c02038104d61aa20c094c2e03c59f46152d98499060f20c2f982c30c004cc80001042004d960273986aa0618520b81e16999854c860e82183002c5f60a0c2f07c000b80c070109ac3144161298566c7132d98419060d01e164145f3048617000801811000fa1000038041f0109ac2b44131298480788be8c205b306b20c1440e5f30306169081501000046e40081041004e730aa90480f08808dd021043879b2c16643048030bec0a18020840000999004e730b540c28a41303c25333089b2c1864305410c1000e2fb03065f0c0002ec400809f100411a040182e060f585c2861525185004d8913c818327c70a220486258c0140301cd8c0da417520a81e144d9c4c9f60e321830024f56080b2c620041004206024284a103805818aca8a4a000050602520ad103f281de40c060a9800064080101402008063c8030a98554824078471e71050183c4d60c00617d8143022108008dd8048d80802a8185904613f098480884910034ba032a060bd2038134d00c16a03006900ccc606520a81e14199c4c3760e2818343a60b00903c1016012079840054ec033e301754c0c2fb0455cc1a6cb0893ec24eab8981e14520a8613840c001030080100b21045881c0c4c4a00084010040321401800506010a180804e8a1f440e6206d102c206090924232200009106805804829100011800004d8000004a00023004=true:=by decide +kernel
theorem row4_2 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=0))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=0))
 (h4:(u>=0))
 (h5:(u % 4=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H + -4)\/(a+16*u+3*H<=D+3)\/(3*a+32*u<=D+5))
 (h13:(t % 2=0))
 (h14:((z+t) % 4=0))
 (h15:(a>=1))
 (h16:(a<=D+H+14))
 (h17:(y>=0))
 (h18:(y<=1))
 : 26*D+155*H+5*a-4*y-160*u+200*(u-u%8)+0*p+0+10*i+37*m>=95*(a%2)+100:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 8)<=4):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 8)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_az:(0=(z% 2)):=by clear *- h0 h2 h4 h5 h6 h7 h13 h14;omega
 exact runQ 4 qf2 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),bad,extra_az,extra_za,extra_f0,extra_ur,h18,h17,h16,h15,h14,h13,h10,h9,h4,h3,h1,trivial⟩
  ⟨h11,h12,trivial⟩
private def qr3:List R:=[.lt (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.mul 26 (.v 2)) (.mul 155 (.v 1))) (.mul 5 (.v 0))) (.mul 4 (.v 5))) (.mul 160 (.v 4))) (.mul 200 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 0)) (.mul 10 (.v 9))) (.mul 37 (.v 10))) (.add (.mul 95 (.v 21)) (.k 0)),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 4),
 .le (.v 5) (.k 1),
 .eq (.v 0) (.k 0),
 .eq (.v 16) (.k 0),
 .ge (.v 10) (.k 0),
 .ge (.v 9) (.k 0),
 .ge (.v 2) (.k 0),
 .ge (.v 1) (.k 0),
 .ge (.v 0) (.k 0)]
private def qp3:List P:=[.either (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.gt (.v 4) (.k 0)))) (.both (.atom (.eq (.v 5) (.k 0))) (.atom (.eq (.v 4) (.k 0))))]
private theorem qf3:verify 48 (sub 4) qr3 qp3 (cutTable 3 0x1004e041c018) 0x280c013630169031481612b0526ce127ab0413ec0e503030bec080061602a0400410c03363012902c2560a4d9c242560827d81d7060617d81000c2c8d906009b18042e60b520504ac129b38432ac0e4fb03190c082fb018010591140c02440026d8374818a40b0958285a6083218145f6040030a100220108400690482901080=true:=by decide +kernel
theorem row4_2z {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=0))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=0))
 (h4:(u>=0))
 (h5:(u % 4=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H + -4)\/(a+16*u+3*H<=D+3)\/(3*a+32*u<=D+5))
 (h13:(t % 2=0))
 (h14:((z+t) % 4=0))
 (h15:(a=0))
 (h16:(a<=D+H+14))
 (h17:(y>=0))
 (h18:(y<=1))
 : 26*D+155*H+5*a-4*y-160*u+200*(u-u%8)+0*p+0+10*i+37*m>=95*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 8)<=4):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 8)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 4 qf3 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨bad,extra_za,extra_f0,extra_ur,h18,h15,h13,h10,h9,h3,h1,h0,trivial⟩
  ⟨h11,trivial⟩
private def qr4:List R:=[.lt (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.mul 26 (.v 2)) (.mul 155 (.v 1))) (.mul 5 (.v 0))) (.mul 4 (.v 5))) (.mul 160 (.v 4))) (.mul 200 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 550)) (.mul 10 (.v 9))) (.mul 37 (.v 10))) (.add (.mul 95 (.v 21)) (.k 0)),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 4),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .eq (.v 17) (.k 0),
 .eq (.v 16) (.k 0),
 .eq (.v 0) (.k 1),
 .ge (.v 10) (.k 0),
 .ge (.v 9) (.k 0),
 .ge (.v 2) (.k 16),
 .ge (.v 1) (.k 0)]
private def qp4:List P:=[]
private theorem qf4:verify 48 (sub 4) qr4 qp4 (cutTable 6 0x200cc0937c35004dfcd4018) 0x80c0a80800026c2004be604641817aa6079b1c275e60b129832881b540e0b003a018026c60217d810c860527d81d3670a3d582c2560c5206e90382c940119060001902005a460317d81503608191c28d270b4c58302560d52075503c30015406009b18105f6062818209f6094d9c30f560d095839481fa4100b401800506010a18100418a1b450ca205d102820608092423401800506010a18080398a17450aa204d1020206060922212200006884904003029000=true:=by decide +kernel
theorem row4_3 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=0))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=16))
 (h4:(u>=0))
 (h5:(u % 4=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(a=1))
 (h13:(t % 2=0))
 (h14:((z+t) % 4=0))
 (h15:(a<=D+H+14))
 (h16:(y>=0))
 (h17:(y<=1))
 : 26*D+155*H+5*a-4*y-160*u+200*(u-u%8)+0*p-550+10*i+37*m>=95*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 8)<=4):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 8)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 4 qf4 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨bad,extra_za,extra_f0,extra_ur,h17,h16,h14,h13,h12,h10,h9,h3,h1,trivial⟩
  trivial
private def qr5:List R:=[.lt (.v 21) (.k 2),
 .lt (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.mul 26 (.v 2)) (.mul 155 (.v 1))) (.mul 5 (.v 0))) (.mul 4 (.v 5))) (.mul 160 (.v 4))) (.mul 200 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 0)) (.mul 10 (.v 9))) (.mul 37 (.v 10))) (.add (.mul 95 (.v 21)) (.k 0)),
 .eq (.k 0) (.v 23),
 .eq (.k 0) (.v 22),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 4),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .le (.v 0) (.add (.add (.v 2) (.v 1)) (.k 14)),
 .eq (.v 17) (.k 0),
 .eq (.v 16) (.k 0),
 .ge (.v 10) (.k 0),
 .ge (.v 9) (.k 0),
 .ge (.v 4) (.k 0),
 .ge (.v 2) (.k 0),
 .ge (.v 1) (.k 0),
 .ge (.v 0) (.k 0)]
private def qp5:List P:=[.either (.atom (.eq (.v 5) (.k 0))) (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.k 0)))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 0)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 0))))))]
private theorem qf5:verify 48 (sub 4) qr5 qp5 (cutTable 21 0x43128332ee72009431b8106fe69f8e40928007006e0cd41188239026a00cc0937b35004df8d4018) 0xf9800a0607205861482a0b8534822440f11c1a012203040500a8100013806a82f5030b510544a6149b1c4baa60f0dc1a413af304059b05e0003c02038184d616a20a094c2603c49f46112d983c370610417cc0e1856026640007e0173985aa0614520982e12999844d960d11c170430400389e060c2a03c0013804070216cc1a26b0a510484a6119b1c3c370500f072062f981430a42f0000e0303c025b30609ac2744111298400787be8c1c1b824814be6040c28220008080a0099070291690014c60115d80848613a8184548200b83ca670e11c100082780c2f48003e300846c0465309a00c22a41005c1e1f38708e0800413c061602444000530100473b020139100a026f4030c8c28b9309809c922550306c88c12a408ed981c30a06001d180b480a6630306ec0ea41505c283338988e0e00905c1016030040000b91002076c40145ac0a06d04031a8c0e23856e461401b4244c0fa080eb91c2a8812186a6896300280c033630213ec0ba415520982e124d9c44a060c0073d58182ccc08dc8000dc027730303e173718532e613191c441f0687e0c8dd82ac81004154038600be100002b640084d8100410d640201d5100e2830aa50c2813c4af860ed218355b70b4204861f8c01703012a0c087e3032aec0ea41505c283f389970e2423834024dd6080c2e32008a9d8027c60103cc200baa60513c175730693ec22eab8902e13520a0f4c3018c40008180440602820280b214490822840f4206849898123a0c01d0301009c90064db021f0c0c1430a128c27903061d0c1244085f181c2d28600be18076860326d8102861425184c8460f8418351060c251c248810165f0400081806880402a8406052e028020004b6020140200d50604ea0a050c244a308d00e2190305110197c6050b272d02372000370083e053b981c1f0c1b8c2b9730a0c8e240898406c6ec176409020aa02031506000dc024d303a9054170a0c8e2434b0888e0d151c2c0244f04059605e0003c02038104d616a20a094c2603c49f46112d983c370610417cc0e1856026640007e01365815ce616a8185148260b84a6661111c170430400389e060c2a03c0013804070116cc1a26b0a510484a6119b1c3c370500f072062f981430a42f0000e0103c045b30609ac2744111298400787be8c1c1b824814be6040c282102a020000820801029620087a6038b585148220b840052c80f821c38470489e080050ca0180168602159830f5614d209a90441708168c1e238244f04002859386e0001902007206030b983531615aa0a29048170886e10191c3c4f0480306280c00b43020acc1c7ab0b6905548260b848b46112818304f0500385a00c0028300840c19e40ea20800aa905ac82e104c4a803000a0c021030579032881c026a414b20a841211911000000be00006400008200000c80000fa00004d80001a4000001280011800002300a=true:=by decide +kernel
theorem row4_4 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=0))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=0))
 (h4:(u>=0))
 (h5:(u % 4=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=0)\/(y=1/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H+0)\/(a+16*u+3*H<=D+0)\/(3*a+32*u<=D+0))
 (h13:(t % 2=0))
 (h14:((z+t) % 4=0))
 (h15:(a<=D+H+14))
 (h16:(y>=0))
 (h17:(y<=1))
 : 26*D+155*H+5*a-4*y-160*u+200*(u-u%8)+0*p+0+10*i+37*m>=95*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 8)<=4):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 8)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_dg:(0=(D% 4)):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_az:(0=(z% 2)):=by clear *- h0 h2 h4 h5 h6 h7 h13 h14;omega
 exact runQ 4 qf5 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_lt_of_pos _ (by decide)),bad,extra_az,extra_dg,extra_za,extra_f0,extra_ur,h17,h16,h15,h14,h13,h10,h9,h4,h3,h1,h0,trivial⟩
  ⟨h11,h12,trivial⟩
private def qr6:List R:=[.ge (.v 20) (.k 0),
 .lt (.v 21) (.k 2),
 .ge (.v 21) (.k 0),
 .lt (.v 17) (.k 4),
 .ge (.v 17) (.k 0),
 .lt (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.mul 10 (.v 2)) (.mul 138 (.v 1))) (.mul 0 (.v 0))) (.mul 21 (.v 5))) (.mul 138 (.v 4))) (.mul 193 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 314)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 56 (.v 21)) (.k 0)),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 2),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .le (.v 0) (.add (.add (.v 2) (.v 1)) (.k 14)),
 .eq (.v 23) (.k 0),
 .eq (.v 16) (.k 0),
 .ge (.v 7) (.k 0),
 .ge (.v 4) (.k 0),
 .ge (.v 2) (.neg (.k 12)),
 .ge (.v 1) (.neg (.k 1)),
 .ge (.v 0) (.k 0)]
private def qp6:List P:=[.either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.k 16)))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 13)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 20)))))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.ge (.add (.v 6) (.v 7)) (.k 0))) (.atom (.eq (.v 17) (.k 0))))]
private theorem qf6:verify 48 (sub 2) qr6 qp6 (cutTable 9 0x40928130fe0dfcd40198031020e009bf1c) 0x148003c3008d8c285b309078e2019b06182c140101c30204858c00a4010a18089e615a288fd034c160b0090e181425146000a180876615a288a903fe81a60b05804870c0a124c021c400008990039402fb1858a860e0182203508142e30384234c00bbb00808a100619302450e25951155d8398260d20a3f581828a8a06005201074c2c2838907ac1c4530686ec180141c30304c10020803440200342099104019146000a181076617a289a9047e81e60b06805870c0e124c525045300050c023b30a51441481df40c305828020386040920c818016c601011420093a6158a18442d60d30582c3860a0093218202800088024080262220a000440100803000202022127451800546012558502a6105207182c15f409008ca02049312800050c04f415a207d1034145b60006082005b860201586050dc60f0d1834df60942041c2c081202264001008089102b74142a1834060880c70182908121064300510061c6020e9856a81a1d306004870c0a10480004401003032020180028601620a0095103a88181030503919100=true:=by decide +kernel
theorem row2_0 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=-1))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=-12))
 (h4:(u>=0))
 (h5:(u % 2=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H+16)\/(a+16*u+3*H<=D+13)\/(3*a+32*u<=D+20))
 (h13:(t % 2=0))
 (h14:(z % 2=0))
 (h15:(u=0)\/(z+t>=0)\/((z+t) % 4=0))
 (h16:(a<=D+H+14))
 (h17:(y>=0))
 (h18:(y<=1))
 : 10*D+138*H+0*a-21*y-138*u+193*(u-u%4)+0*p+314+0*i+0*m>=56*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 4)<=2):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 4)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 2 qf6 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),bad,extra_za,extra_f0,extra_ur,h18,h17,h16,h14,h13,h8,h4,h3,h1,h0,trivial⟩
  ⟨h12,h15,trivial⟩
private def qr7:List R:=[.ge (.v 20) (.k 0),
 .lt (.v 21) (.k 2),
 .ge (.v 21) (.k 0),
 .lt (.v 17) (.k 4),
 .ge (.v 17) (.k 0),
 .lt (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.mul 10 (.v 2)) (.mul 138 (.v 1))) (.mul 0 (.v 0))) (.mul 21 (.v 5))) (.mul 138 (.v 4))) (.mul 193 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 157)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 56 (.v 21)) (.k 0)),
 .eq (.k 0) (.v 22),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 2),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .eq (.v 23) (.k 0),
 .eq (.v 16) (.k 0),
 .ge (.v 7) (.k 0),
 .ge (.v 4) (.k 0),
 .ge (.v 2) (.neg (.k 8)),
 .ge (.v 1) (.neg (.k 1)),
 .ge (.v 0) (.k 0)]
private def qp7:List P:=[.either (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.gt (.v 4) (.k 0)))) (.both (.atom (.eq (.v 5) (.k 0))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.k 12)))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 11)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 15)))))),
 .either (.atom (.lt (.v 4) (.k 2))) (.either (.atom (.gt (.v 4) (.k 2))) (.either (.atom (.lt (.v 7) (.k 2))) (.either (.atom (.gt (.v 7) (.k 2))) (.either (.atom (.lt (.add (.v 0) (.v 5)) (.k 4))) (.either (.atom (.gt (.add (.v 0) (.v 5)) (.k 4))) (.either (.atom (.lt (.v 3) (.k 0))) (.atom (.gt (.v 3) (.k 0))))))))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.ge (.add (.v 6) (.v 7)) (.k 0))) (.atom (.eq (.v 17) (.k 0)))),
 .either (.atom (.gt (.v 4) (.k 0))) (.atom (.le (.v 0) (.add (.v 2) (.k 11))))]
private theorem qf7:verify 48 (sub 2) qr7 qp7 (cutTable 24 0x8133007220dc19c8737064a00dc1188238fe6e04e40987e06fe7200d40927f07006608cc0937d35004dfcd4018) 0x1b5800071c801020fa0080ac88156918380f1480ca204882c0a1006d14006500c370201a77030fc30882431021840c645824213c6005201d40c036416541c50bd61101c1e0186b304049bb20c0160300ad8c0438302a74c30b030a03f130b584407078060504331000bbb0180e0100a1016403009f5030080b48a06e1301dc60480c108108206051d98b68c000f808a060303c2d540f01c1a0158407082b1b9800a06015201074c2e2838987ac200383c02c170384940c001930083e0403c31541101c200198409081d18003260109c040f8102f8a13ec22038400307260809373c3718004060252018e0c0a3930c040c28541103c2001812c8300d80c08b63000e0c0e9d30d2c0c2c0fc542d61301c2201c14da30003e0328181c0f0d5504c07088076102c20ad3e6000157200567602329818270385f1527d8521861100d0b582828ec9e080144018201001a105088240cda30003e042818140f0c5504407078066102420acb0c4da60007c025030101e15aa0700e0c009c203041080529000786012d981417032eec1a19b07878e243630b04850c0007872a82a0785037613520880802e0c080d180028601701811880c1230e5145e882ad511083a086620002e2c8015dd8157a61b05c5a45c370b7e2c2a0608409c103f8060b0a3908180088030402a2032106a082c841400f0835e200220c028403a202e1064ea1c0c701430001e06aa0281e1f01c2ca41401305c1e10c40062009020d014026083a651b1a8a041b3c0c00c83008cac088130f16cc387830d03f1901c2a0240b83828d4286002200840c098406a20c5105c049881c1068440000120511100d0533000002022400120202202b4f180148035030159055507132f584007070059acc0e126f440007c041d30b5503c3a60e21d834028170304050c000781aa80a07874070a29048044170684400c00138040f0213ec0a078182f8c80e14201c480441706851b3c0c00c83008cac088130e16cc347830c03f1701c260200b83028d7986002b1807f46040fc0c13c5dcc616239855826120ad84083c7060b0b348018000f0093ec040780c270285f1601c224038780702e0a0a3300000202240010020220218200040c034402420841048055082c0e40044020030172152131120703ca20001eb8801a818100cf0805275858067891301e5204bda6110121a038c8161464566260a400361804270116cc2417c409f60d01c16010523020488ac0004da400828f9004b413028fa44005c780d0182202d0810034d402049b8c00a4021d180d88604311c487760f03c1c0143930304b68c002db0129cc08a730294ee268630800e0e00b1b5828df6070a07c00323010e8c0a138182f8a13ec226d3080060e4c10120000060400040a022010086d30014ec022db0204e070be2a36b8a0cac24038400341704850e8c011a301a04c081381c2f8a874c2832b0929cc2201a0b82428bc2f000c8c040f80c7460527d844da61000c1c9820200008184500c000880402006a73001d0c0281301d38c0ca738a0cac220383c0303a60a05c1014445c4e02b24000dac02e83013a0c067438883e0ec118308812e4302849601e000bc0213809482617c409f60d01c160106130204909683e003698082d6011c98543061201c180b82c02422880010301a105405108270411420783962d8c019030087e044e9858270905ac1e03834170600503e090a003200022b00d5b180320601c118081f0607e0705c1e16b0904e154e9864282f00608c0411b829c0c0e6130ca90607061505c1e01a12546e300046e0a70303984c32a4181c18540f0882e0f00d0920180050601a201f941420611018520cd906820a4a080600a2008a0c05e50308183c059482f64180827000220080401801800011193101280008a00008660000228000114000019000001c000011400006088=true:=by decide +kernel
theorem row2_1 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=-1))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=-8))
 (h4:(u>=0))
 (h5:(u % 2=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H+12)\/(a+16*u+3*H<=D+11)\/(3*a+32*u<=D+15))
 (h13:(t % 2=0))
 (h14:(z % 2=0))
 (h15:(u < 2)\/(u > 2)\/(t < 2)\/(t > 2)\/(a+y < 4)\/(a+y > 4)\/(r < 0)\/(r > 0))
 (h16:(u=0)\/(z+t>=0)\/((z+t) % 4=0))
 (h17:(u > 0)\/(a<=D+11))
 (h18:(a<=D+H+14))
 (h19:(y>=0))
 (h20:(y<=1))
 : 10*D+138*H+0*a-21*y-138*u+193*(u-u%4)+0*p+157+0*i+0*m>=56*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 4)<=2):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 4)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_dg:(0=(D% 4)):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 2 qf7 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),bad,extra_dg,extra_za,extra_f0,extra_ur,h20,h19,h14,h13,h8,h4,h3,h1,h0,trivial⟩
  ⟨h11,h12,h15,h16,h17,trivial⟩
private def qr8:List R:=[.lt (.v 21) (.k 2),
 .ge (.v 21) (.k 0),
 .lt (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.mul 10 (.v 2)) (.mul 138 (.v 1))) (.mul 0 (.v 0))) (.mul 21 (.v 5))) (.mul 138 (.v 4))) (.mul 193 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 0)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 56 (.v 21)) (.k 26)),
 .eq (.k 0) (.v 22),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 2),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .ge (.v 0) (.k 1),
 .eq (.v 23) (.k 0),
 .eq (.v 16) (.k 0),
 .ge (.v 4) (.k 0),
 .ge (.v 2) (.k 0),
 .ge (.v 1) (.k 0)]
private def qp8:List P:=[.either (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.gt (.v 4) (.k 0)))) (.both (.atom (.eq (.v 5) (.k 0))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.neg (.k 4))))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 3)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 5)))))),
 .either (.atom (.gt (.v 4) (.k 0))) (.atom (.le (.v 0) (.v 2)))]
private theorem qf8:verify 48 (sub 2) qr8 qp8 (cutTable 19 0x1004a00e40998007046e08c41928131006600dc11c8225027204dc0927f07004dfce4018) 0x36b0000e39002083e40180d53022041f48700b87014078a4045101804608040906d1200328060b810066a8140368a44408c980d04862033081202a040384bc0c00c8300ad8c048130a1e0c2217c406560d01c160120781c28b821988005dd8082e2c8055e984c171691005c1ff8b0683e0b8204700c0c1468da30005e025018103709140e1e32b0580e0900703c0a125a873000f0c025030204e13141c3c6560c01c160100781824706000c1804b060309c2b85110b5838aa60dba060050486e003698045b60309c2a36b88904c1c038300285560809271c1800e46017e98093a6038a181d147121c98442d60e01c1a01414a73000b6c066d303450c0e8a3890dae228630700e0c00a37d82028d4d0cd0e6000bc0544030dc29540d01c180120781c20326005018042f0206e14281c446560d01c180120781c24ce08010401a201001a1044881c0cda30005e04501818370a140e2232b0680e0b00903c0e125a5c646d30005e0150180c3708940e1c32b0500e0800603c081242b630008ac02cf30101141026a830603e0a16d826081158b03048d0c00078055060267984c05628110fd8324360ad2848d02024c7146001418082f020096d02849b0680a8f016740962181c203f007d01148104f30d590628a2e0384403c0f06849c0c003830087e0209c0a6130d0e0c2e11b0a00e1152080078518228c001f8062860209c084fb01a28e2c03841481e01c61306051791000880200400c431041631510e0828381800270107e041c1818c26171c18502361101c1ca40d00c0a2e00120202202d22000009010d04e082221200e0e5944000bc041b84aa8161b8288760900703c0a10c83003b2c083c30300b8500a038140c85f1502736041a81d6c30604c60c00a8300960c07af302b3cc328c30a9b2c2721b08058c1e340e0a2b3c18019060137580c270c16cc2c17c500707806960c1612541f800880210301e101a8827441100d62058414970c01540103c06138087060509c2c038342e70c00b0928001003022000000102222109c024fb00228c0514302a90491471001c140106130304a10060805440301242030290139300007e01a2063d02e88140abbb000433100217164012f4c200b8b48682e0cfc58281f0441017806030a37180148025030186e11141c383d60a09c1200c0781024206010fc08025440f6207510341a8a004030107e04012a207b10382060b0720250818003f00807d10318817440a06212422000071058048040291800005000001d00001900000450001820000866000007000006088=true:=by decide +kernel
theorem row2_2 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=0))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=0))
 (h4:(u>=0))
 (h5:(u % 2=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H + -4)\/(a+16*u+3*H<=D+3)\/(3*a+32*u<=D+5))
 (h13:(t % 2=0))
 (h14:(z % 2=0))
 (h15:(u > 0)\/(a<=D))
 (h16:(a>=1))
 (h17:(a<=D+H+14))
 (h18:(y>=0))
 (h19:(y<=1))
 : 10*D+138*H+0*a-21*y-138*u+193*(u-u%4)+0*p+0+0*i+0*m>=56*(a%2)+26:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 4)<=2):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 4)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_dg:(0=(D% 4)):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 2 qf8 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),bad,extra_dg,extra_f0,extra_ur,h19,h18,h16,h14,h13,h4,h3,h1,trivial⟩
  ⟨h11,h12,h15,trivial⟩
private def qr9:List R:=[.lt (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.mul 10 (.v 2)) (.mul 138 (.v 1))) (.mul 0 (.v 0))) (.mul 21 (.v 5))) (.mul 138 (.v 4))) (.mul 193 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 0)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 56 (.v 21)) (.k 0)),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 2),
 .le (.v 5) (.k 1),
 .eq (.v 0) (.k 0),
 .eq (.v 16) (.k 0),
 .ge (.v 2) (.k 0),
 .ge (.v 1) (.k 0),
 .ge (.v 0) (.k 0)]
private def qp9:List P:=[.either (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.gt (.v 4) (.k 0)))) (.both (.atom (.eq (.v 5) (.k 0))) (.atom (.eq (.v 4) (.k 0))))]
private theorem qf9:verify 48 (sub 2) qr9 qp9 (cutTable 1 0x4018) 0x450c00a408451c1cc260627d8148a6040dd80c3860200109229806a80045305a9028386083058143860400308100220108400590482901080=true:=by decide +kernel
theorem row2_2z {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=0))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=0))
 (h4:(u>=0))
 (h5:(u % 2=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H + -4)\/(a+16*u+3*H<=D+3)\/(3*a+32*u<=D+5))
 (h13:(t % 2=0))
 (h14:(z % 2=0))
 (h15:(u > 0)\/(a<=D))
 (h16:(a=0))
 (h17:(a<=D+H+14))
 (h18:(y>=0))
 (h19:(y<=1))
 : 10*D+138*H+0*a-21*y-138*u+193*(u-u%4)+0*p+0+0*i+0*m>=56*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 4)<=2):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 4)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 2 qf9 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨bad,extra_za,extra_f0,extra_ur,h19,h16,h13,h3,h1,h0,trivial⟩
  ⟨h11,trivial⟩
private def qr10:List R:=[.lt (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.mul 10 (.v 2)) (.mul 138 (.v 1))) (.mul 0 (.v 0))) (.mul 21 (.v 5))) (.mul 138 (.v 4))) (.mul 193 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 230)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 56 (.v 21)) (.k 0)),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 2),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .eq (.v 16) (.k 0),
 .eq (.v 0) (.k 1),
 .ge (.v 2) (.k 16),
 .ge (.v 1) (.k 0)]
private def qp10:List P:=[]
private theorem qf10:verify 48 (sub 2) qr10 qp10 (cutTable 4 0x80270066041c018) 0x66e300450c041c302114c0c4fb03a28e12613052902c2400c64600321806286020e1810da60627d81d147091c9828248e0801440100b420502001a28c0114301070c0860b0293ec0e8a384984c14a40b0922212200005084103803029000=true:=by decide +kernel
theorem row2_3 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=0))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=16))
 (h4:(u>=0))
 (h5:(u % 2=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(a=1))
 (h13:(t % 2=0))
 (h14:(z % 2=0))
 (h15:(a<=D+H+14))
 (h16:(y>=0))
 (h17:(y<=1))
 : 10*D+138*H+0*a-21*y-138*u+193*(u-u%4)+0*p-230+0*i+0*m>=56*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 4)<=2):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 4)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 2 qf10 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨bad,extra_za,extra_f0,extra_ur,h17,h16,h13,h12,h3,h1,trivial⟩
  trivial
private def qr11:List R:=[.ge (.v 20) (.k 0),
 .lt (.v 21) (.k 2),
 .ge (.v 21) (.k 0),
 .lt (.v 17) (.k 4),
 .ge (.v 17) (.k 0),
 .lt (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.mul 10 (.v 2)) (.mul 138 (.v 1))) (.mul 0 (.v 0))) (.mul 21 (.v 5))) (.mul 138 (.v 4))) (.mul 193 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 0)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 56 (.v 21)) (.k 0)),
 .eq (.k 0) (.v 22),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 2),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .eq (.v 23) (.k 0),
 .eq (.v 16) (.k 0),
 .ge (.v 7) (.k 0),
 .ge (.v 4) (.k 0),
 .ge (.v 2) (.k 0),
 .ge (.v 1) (.k 0),
 .ge (.v 0) (.k 0)]
private def qp11:List P:=[.either (.atom (.eq (.v 5) (.k 0))) (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.k 0)))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 0)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 0)))))),
 .either (.atom (.lt (.v 4) (.k 2))) (.either (.atom (.gt (.v 4) (.k 2))) (.either (.atom (.lt (.v 7) (.k 2))) (.either (.atom (.gt (.v 7) (.k 2))) (.either (.atom (.lt (.add (.v 0) (.v 5)) (.k 4))) (.either (.atom (.gt (.add (.v 0) (.v 5)) (.k 4))) (.either (.atom (.lt (.v 3) (.k 0))) (.atom (.gt (.v 3) (.k 0))))))))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.ge (.add (.v 6) (.v 7)) (.k 0))) (.atom (.eq (.v 17) (.k 0)))),
 .either (.atom (.gt (.v 4) (.k 0))) (.either (.atom (.le (.v 0) (.add (.v 2) (.mul 3 (.v 5))))) (.atom (.le (.mul 4 (.v 0)) (.add (.v 2) (.mul 4 (.v 1))))))]
private theorem qf11:verify 48 (sub 2) qr11 qp11 (cutTable 25 0x409b8238fc0e04d411b7f34fc7204c40997f0700660093f9c8035024a04e40038031040e009bf1a7d0704621494198) 0x140c00a40105c061d30a8a0e221eb0707e0c00903c0a124400102016015211052c0a1800170282e17aa0807e0e520600581e07080d1800286016201840c2b451203c20d50c073d0c02200038108014098081702804060120451960f02736035a8140702404db0c0c1478503000f0c021d30302e18141c4c656110fc1e018078202798600fd1818370111cc2415b0bc50e28e6309b04c1e4182782028b82e60003c0434032202b1410e82ee409073b220008180b80b10902961d000001011200429000786010cd808b660303c08bbb05878e203630a048042900028601fa015900c0f021aec1745102798502548005030087ac041d30a0a0e200b8303760b00803c0812a40005c025030107ac061d30a8a0e221f8300240f0284a90001700850c041eb01900c2b45110fc180120781424000004089084025480027804686022a0796cc08bbb06068c225230a84804a90004f00970c05940fb2021aec182e3089acc2a12a40013c02203011500c72615081844170686ec18012120b8004f008ae023098554828278442360f0fc180121242014a4008a1804d860227d810b66052918197760d451c4824029480150300a78c045eb0259014d660635d83550712095200310c023a3010eec086238902e0e0dd834028726060905c0114300a28c044fb0229055147120fc1a014613030490850c006e300d5020170d02e12520780701e0a08a718001f00817b900408a040180d9901053b879103837068ae0a09395018006460232180c656090e986ca071736984c03c0f0584e40c00b630086e020b582d3a61d8a18643f0a01e130113218402800088024080362320a0004401010030002020223386d1800c8604aa0561074170e07e1303c24020106658400840100201421201501b07372a52000f0c0219b040d8c345b30c078e2c1f8440380f0504b14c01d40137d8152e609c2586cc5716f15848a81e8c30584b70c002db00ef8c0455b0480905036df38b9b8c2c03849081ee03058517010e10002380b2809623063a0c3c021c48d00e164209380c1c1317300368c022db0109e030b5830df61e45d8683f0a8090dac22146c00000c040000040403803a060229d8142703a10c338230b9104ce861115c1e1284001a00a100880c07c84418d400080c06003c100700740c0453b0284e074218670461722099d0c222b83c25fa600619805c86024e980c4f0205ac1a1f85c04c72611093520020301e01800f0501c01d030114ec0a1381d08619c1185c8826743088ae0f092000010235220021004808c806341801e2101a0784111805e001b5809d06073a1870e861808185b0461322080ae0c093405642000120880116d8081208803037a2028278c03e13820805e0f0321203028880040240600c01823201c0e03f440000e6100403f440291cc3015b0efe8e34c130a909398c202783828cc8485700390c0222b025e0c0c1730aaa8c2c5d30c1c8c321284004200c1018883003a441922070399189817940c001d3008f0c0a32b0482e1b141c583f0900781e0b09e61803f46010dc044730a856c351438bb98c2cc130910789e0b0a2e21030820002f0080a6103236b0c00c2102b5a309e08c202b83c881a12585a000283015102fc826a419ca0d032eec002198401009f5032107140b00ee30260f8478060f8206821990161223800804a86080112206ae83203849c0610420704054b1000bbb01022610080362404de8c360a9648b830410261030788e0d01c0202c2805508000bc0236b0103e0372186ea861740185457089103c24b0ac00088020100642403000a0c03e412a205040c2002ea418b20c8415148005100608044411420aa104c180028803c40222089d05d082ae41307420051004206024208a105c05a08260e48504e4c4a4000007000000e000022600001820002280000ac8000482000182000004500000700003040b=true:=by decide +kernel
theorem row2_4 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=0))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=0))
 (h4:(u>=0))
 (h5:(u % 2=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=0)\/(y=1/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H+0)\/(a+16*u+3*H<=D+0)\/(3*a+32*u<=D+0))
 (h13:(t % 2=0))
 (h14:(z % 2=0))
 (h15:(u < 2)\/(u > 2)\/(t < 2)\/(t > 2)\/(a+y < 4)\/(a+y > 4)\/(r < 0)\/(r > 0))
 (h16:(u=0)\/(z+t>=0)\/((z+t) % 4=0))
 (h17:(u > 0)\/(a<=D+3*y)\/(4*a<=D+4*H))
 (h18:(a<=D+H+14))
 (h19:(y>=0))
 (h20:(y<=1))
 : 10*D+138*H+0*a-21*y-138*u+193*(u-u%4)+0*p+0+0*i+0*m>=56*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 4)<=2):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 4)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_dg:(0=(D% 4)):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 2 qf11 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),bad,extra_dg,extra_za,extra_f0,extra_ur,h20,h19,h14,h13,h8,h4,h3,h1,h0,trivial⟩
  ⟨h11,h12,h15,h16,h17,trivial⟩
private def qr12:List R:=[.lt (.v 21) (.k 2),
 .ge (.v 21) (.k 0),
 .lt (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.mul 9 (.v 2)) (.mul 27 (.v 1))) (.mul 0 (.v 0))) (.mul 6 (.v 5))) (.mul 37 (.v 4))) (.mul 24 (.sub (.v 4) (.v 20)))) (.mul 30 (.v 8))) (.k 226)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 11 (.v 21)) (.k 0)),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 2),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .le (.v 0) (.add (.add (.v 2) (.v 1)) (.k 14)),
 .ge (.v 8) (.neg (.k 1)),
 .ge (.v 2) (.neg (.k 12)),
 .ge (.v 1) (.neg (.k 1))]
private def qp12:List P:=[.either (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.gt (.v 4) (.k 0)))) (.both (.atom (.eq (.v 5) (.k 0))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.k 16)))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 13)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 20)))))),
 .either (.atom (.eq (.v 4) (.k 0))) (.atom (.ge (.mul 2 (.v 8)) (.sub (.sub (.neg (.v 6)) (.v 7)) (.k 2))))]
private theorem qf12:verify 48 (sub 2) qr12 qp12 (cutTable 0 0x0) 0x4095804c8124049405c2032502bc817240d090064a001f6c0665028202ed01f0811e40dda0784a50006b603328106cc1fe40dc2042501c01881024276001e1807681c423050d0c122c3046101d080c2030204800001811080000101111000=true:=by decide +kernel
theorem row0_0 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=-1))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=-12))
 (h4:(u>=0))
 (h5:(u % 2=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H+16)\/(a+16*u+3*H<=D+13)\/(3*a+32*u<=D+20))
 (h13:(p>=-1))
 (h14:(u=0)\/(2*p>=-z-t-2))
 (h15:(a<=D+H+14))
 (h16:(y>=0))
 (h17:(y<=1))
 : 9*D+27*H+0*a+6*y-37*u+24*(u-u%4)+30*p+226+0*i+0*m>=11*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 4)<=2):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 4)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 2 qf12 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),bad,extra_za,extra_f0,extra_ur,h17,h16,h15,h13,h3,h1,trivial⟩
  ⟨h11,h12,h14,trivial⟩
private def qr13:List R:=[.lt (.v 21) (.k 2),
 .ge (.v 21) (.k 0),
 .lt (.v 16) (.k 2),
 .ge (.v 16) (.k 0),
 .lt (.v 23) (.k 2),
 .ge (.v 23) (.k 0),
 .lt (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.mul 9 (.v 2)) (.mul 27 (.v 1))) (.mul 0 (.v 0))) (.mul 6 (.v 5))) (.mul 37 (.v 4))) (.mul 24 (.sub (.v 4) (.v 20)))) (.mul 30 (.v 8))) (.k 113)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 11 (.v 21)) (.k 0)),
 .eq (.k 0) (.v 22),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 2),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .ge (.v 8) (.neg (.k 1)),
 .ge (.v 2) (.neg (.k 8)),
 .ge (.v 1) (.neg (.k 1)),
 .ge (.v 0) (.k 0)]
private def qp13:List P:=[.either (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.gt (.v 4) (.k 0)))) (.both (.atom (.eq (.v 5) (.k 0))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.k 12)))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 11)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 15)))))),
 .either (.atom (.eq (.v 4) (.k 0))) (.atom (.ge (.mul 2 (.v 8)) (.sub (.sub (.neg (.v 6)) (.v 7)) (.k 2)))),
 .either (.atom (.lt (.v 23) (.k 0))) (.either (.atom (.gt (.v 23) (.k 0))) (.either (.atom (.lt (.v 16) (.k 0))) (.either (.atom (.gt (.v 16) (.k 0))) (.atom (.ge (.v 8) (.k 0)))))),
 .either (.atom (.lt (.v 2) (.neg (.k 8)))) (.either (.atom (.gt (.v 2) (.neg (.k 8)))) (.both (.atom (.gt (.v 4) (.k 0))) (.atom (.ge (.v 1) (.add (.v 0) (.k 1)))))),
 .either (.atom (.lt (.v 4) (.k 2))) (.either (.atom (.gt (.v 4) (.k 2))) (.either (.atom (.lt (.v 0) (.k 2))) (.either (.atom (.gt (.v 0) (.k 2))) (.either (.atom (.lt (.v 2) (.k 0))) (.either (.atom (.gt (.v 2) (.k 0))) (.either (.atom (.lt (.v 1) (.neg (.k 1)))) (.atom (.gt (.v 1) (.neg (.k 1))))))))))]
private theorem qf13:verify 48 (sub 2) qr13 qp13 (cutTable 11 0x10061f8e401b8026fe0e00cc0128133000e003bf1b) 0x181048c0012b01ed04fc8226410c206a502c029680812440000110b0326000011022400a4a001f6c0665025a0661037c823b413820a04a50006b603328106cc27e411c206a5030028810245860013980c3c605085858426131818498820440e081820274801e401da019941a08309416c2092d04003824a780600701805fe603411815136166e1855a6613c018482060e58182028dc60027181078606c20c86ec2e4230a180c262c308a103c2504600541804f06041e18184f6170c1850c0612161845081e543058514180000050100a8100150300e7cc06223029f6c2d9c30ac8cc2780308ac0c2010307050b0c0027302078c0c10b0b884c2830309b1044881e1030484880c0014300d141d883202f440d06292f00000c0223581800306021b1810276061e181c846151a1853682284101018282b6800aa300968c044830199427c83036b0a80887ac1812000034047a300600c046e301960c08183851b0c367830cb00c2c1eb09a1048288800002226065c00010300d100a0806841542060300887ac00aa300968c05640332848dac2be418da0d0480010180601800110040540c6d6002d18085a6030d9813c8315416c20a008844c18124a5b0e300168c061b302860e0e7830b0a0c263830905ac20840f16182428b0dc6006418053860237180c78606481850c06130dd841081e903048541002880304022202008a10281880002408aca0a858600371808846030f18182c7072f1860606130b1844216102207850078dcc0052b00842c04f4065a08e104c246180dd86424a68801040122012101d0a0c841700f072827220000088681930000098112001800011080100001111000=true:=by decide +kernel
theorem row0_1 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=-1))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=-8))
 (h4:(u>=0))
 (h5:(u % 2=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H+12)\/(a+16*u+3*H<=D+11)\/(3*a+32*u<=D+15))
 (h13:(p>=-1))
 (h14:(u=0)\/(2*p>=-z-t-2))
 (h15:(z % 2 < 0)\/(z % 2 > 0)\/(t % 2 < 0)\/(t % 2 > 0)\/(p>=0))
 (h16:(D < -8)\/(D > -8)\/(u > 0/\H>=a+1))
 (h17:(u < 2)\/(u > 2)\/(a < 2)\/(a > 2)\/(D < 0)\/(D > 0)\/(H < -1)\/(H > -1))
 (h18:(a<=D+H+14))
 (h19:(y>=0))
 (h20:(y<=1))
 : 9*D+27*H+0*a+6*y-37*u+24*(u-u%4)+30*p+113+0*i+0*m>=11*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 4)<=2):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 4)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_dg:(0=(D% 4)):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 2 qf13 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),bad,extra_dg,extra_za,extra_f0,extra_ur,h20,h19,h13,h3,h1,h0,trivial⟩
  ⟨h11,h12,h14,h15,h16,h17,trivial⟩
private def qr14:List R:=[.lt (.v 21) (.k 2),
 .ge (.v 21) (.k 0),
 .lt (.v 31) (.k 2),
 .ge (.v 31) (.k 0),
 .lt (.v 16) (.k 2),
 .ge (.v 16) (.k 0),
 .lt (.v 23) (.k 2),
 .ge (.v 23) (.k 0),
 .lt (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.mul 9 (.v 2)) (.mul 27 (.v 1))) (.mul 0 (.v 0))) (.mul 6 (.v 5))) (.mul 37 (.v 4))) (.mul 24 (.sub (.v 4) (.v 20)))) (.mul 30 (.v 8))) (.k 0)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 11 (.v 21)) (.k 0)),
 .eq (.k 0) (.v 22),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 2),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .ge (.v 8) (.neg (.k 1)),
 .ge (.v 7) (.k 0),
 .ge (.v 4) (.k 0),
 .ge (.v 2) (.k 0),
 .ge (.v 1) (.k 0),
 .ge (.v 0) (.k 0)]
private def qp14:List P:=[.either (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.gt (.v 4) (.k 0)))) (.both (.atom (.eq (.v 5) (.k 0))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.neg (.k 4))))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 3)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 5)))))),
 .either (.atom (.eq (.v 4) (.k 0))) (.atom (.ge (.mul 2 (.v 8)) (.sub (.sub (.neg (.v 6)) (.v 7)) (.k 2)))),
 .either (.atom (.lt (.v 23) (.k 0))) (.either (.atom (.gt (.v 23) (.k 0))) (.either (.atom (.lt (.v 16) (.k 0))) (.either (.atom (.gt (.v 16) (.k 0))) (.atom (.ge (.v 8) (.k 0)))))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.ge (.add (.v 6) (.v 7)) (.k 0))) (.atom (.eq (.v 31) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.lt (.v 6) (.neg (.k 8)))) (.either (.atom (.gt (.v 6) (.neg (.k 8)))) (.either (.atom (.lt (.v 7) (.k 2))) (.either (.atom (.gt (.v 7) (.k 2))) (.atom (.ge (.v 8) (.k 4))))))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.ge (.v 6) (.k 0))) (.atom (.eq (.v 23) (.k 0)))),
 .either (.atom (.gt (.v 4) (.k 0))) (.atom (.le (.v 0) (.v 2)))]
private theorem qf14:verify 48 (sub 2) qr14 qp14 (cutTable 18 0x1fc1bf988037046604940838333040e00c3fa07f11001e009c0997f3900660094003) 0x2480094020958136831e4143209e1040034814246c6000d980424602095816a809e415c208a503c0383660b0998182cdc6003d180d80606361868f06160c1854c06121618443d61042078551000206012201a1069083084150108205841c989af90010802b40209581368306413c2082d03cc38034286c6000d98047460209980c25605aa02790570822b410ea878070590000b005019c00000501050c0144010d18098807440408185daa1e0e14300001840c0b4414a2063506818ac000030088cdc000008089d28007db019940a0831b417f209e103d681c0181294001ad80cca041b30bf904f081e940e00c20409dc18018060155d812086057b1854cf61a01802052c0612101840c060d0a371800b0601c201048c0c3c303920c2f341c301859082412703001b8c0c13b038f0c104230c41074c06174209e10302608010401a20100f21030149e6000f180c27604181818a56077a04848c32029340d093635344818009c6012c180c3c6062418582161b0d185488225e304849480010080681d78c0078300a80c0580301cd014786067118590822503070b0c1214703001b8c0a13b030f0c0e4230bc1070c061642096102c2608010401a20100ea102c14a06000f180b0060509d81c78608211863c83a841316182c24d8d4d0b060009d8147860621185b68366030ae104d08222030484880c014401a283b107406c14cc01c0000894dc60009d81078605c20e410688461530185058612420804a08c00a8300e00c041e3020f0c0b341a0c1854586124208150c181464620222230079006880422301924c081bb0b044c18b4130a58542800080400d080800a21003c42c10000402018060120000448604226d30008cc047db02590246d6100c1850846160f186268381544000a18044e602111810926050d981c376170a585968280241400040202006012000044c565e40020a036034085c5a02e4400690c026c301846c33e030b448c2980309040c1f72307088c101470300438c081b302860e0e16b0d9e0c306030aa104458609098200210060804c404428380d831600010080701803800011315c10020803440201942038290000301151494001800011080100001111000=true:=by decide +kernel
theorem row0_2 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=0))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=0))
 (h4:(u>=0))
 (h5:(u % 2=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H + -4)\/(a+16*u+3*H<=D+3)\/(3*a+32*u<=D+5))
 (h13:(p>=-1))
 (h14:(u=0)\/(2*p>=-z-t-2))
 (h15:(z % 2 < 0)\/(z % 2 > 0)\/(t % 2 < 0)\/(t % 2 > 0)\/(p>=0))
 (h16:(u=0)\/(z+t>=0)\/((z+t) % 2=0))
 (h17:(u=0)\/(z < -8)\/(z > -8)\/(t < 2)\/(t > 2)\/(p>=4))
 (h18:(u=0)\/(z>=0)\/(z % 2=0))
 (h19:(u > 0)\/(a<=D))
 (h20:(a<=D+H+14))
 (h21:(y>=0))
 (h22:(y<=1))
 : 9*D+27*H+0*a+6*y-37*u+24*(u-u%4)+30*p+0+0*i+0*m>=11*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 4)<=2):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 4)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_dg:(0=(D% 4)):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 2 qf14 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),bad,extra_dg,extra_za,extra_f0,extra_ur,h22,h21,h13,h8,h4,h3,h1,h0,trivial⟩
  ⟨h11,h12,h14,h15,h16,h17,h18,h19,trivial⟩
private def qr15:List R:=[.ge (.v 20) (.k 0),
 .lt (.v 23) (.k 2),
 .ge (.v 23) (.k 0),
 .lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.mul 9 (.v 2)) (.mul 27 (.v 1))) (.mul 0 (.v 0))) (.mul 6 (.v 5))) (.mul 37 (.v 4))) (.mul 24 (.sub (.v 4) (.v 20)))) (.mul 30 (.v 8))) (.k 112)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 11 (.v 21)) (.k 0)),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 2),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .ge (.v 8) (.neg (.k 1)),
 .eq (.v 0) (.k 1),
 .ge (.v 4) (.k 0),
 .ge (.v 2) (.k 16),
 .ge (.v 1) (.k 0)]
private def qp15:List P:=[.either (.atom (.eq (.v 4) (.k 0))) (.atom (.ge (.mul 2 (.v 8)) (.sub (.sub (.neg (.v 6)) (.v 7)) (.k 2)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.ge (.v 6) (.k 0))) (.atom (.eq (.v 23) (.k 0))))]
private theorem qf15:verify 48 (sub 2) qr15 qp15 (cutTable 8 0x7c39024e00441038033020e009c003) 0x1101cb06000f180c2c6080d18284260b1b983821610139844248209e6003ed808c0603f20209ec0f64091c183083c276120a08580042601b018096b603f20284ec26373881c0c19640a2090a0002010070320020100300700e110062129284203960c0132300e00c04103018b0c10b83070cac206430884a901f0c60002de200a1c6037b98106e608bb982ec060e0fd840249c98b06004d1804880594100ddc36c81832b04ad01c0182608014401010420702168c006d300ed0483d70ff207190370814b40900809a200008a1041081e08444a48465a3000dac03b40f0f5c33c816640ac203ad01801426880001c840d420602111000=true:=by decide +kernel
theorem row0_3 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=0))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=16))
 (h4:(u>=0))
 (h5:(u % 2=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(a=1))
 (h13:(p>=-1))
 (h14:(u=0)\/(2*p>=-z-t-2))
 (h15:(u=0)\/(z>=0)\/(z % 2=0))
 (h16:(a<=D+H+14))
 (h17:(y>=0))
 (h18:(y<=1))
 : 9*D+27*H+0*a+6*y-37*u+24*(u-u%4)+30*p-112+0*i+0*m>=11*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 4)<=2):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 4)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 2 qf15 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),bad,extra_za,extra_f0,extra_ur,h18,h17,h13,h12,h4,h3,h1,trivial⟩
  ⟨h14,h15,trivial⟩
private def qr16:List R:=[.lt (.v 21) (.k 2),
 .ge (.v 21) (.k 0),
 .lt (.v 16) (.k 2),
 .ge (.v 16) (.k 0),
 .lt (.v 23) (.k 2),
 .ge (.v 23) (.k 0),
 .lt (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.mul 9 (.v 2)) (.mul 27 (.v 1))) (.mul 0 (.v 0))) (.mul 6 (.v 5))) (.mul 37 (.v 4))) (.mul 24 (.sub (.v 4) (.v 20)))) (.mul 30 (.v 8))) (.k 0)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 11 (.v 21)) (.k 0)),
 .eq (.k 0) (.v 22),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 2),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .ge (.v 8) (.neg (.k 1)),
 .ge (.v 7) (.k 0),
 .ge (.v 4) (.k 0),
 .ge (.v 2) (.k 0),
 .ge (.v 1) (.k 0),
 .ge (.v 0) (.k 0)]
private def qp16:List P:=[.either (.atom (.eq (.v 5) (.k 0))) (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.k 0)))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 0)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 0)))))),
 .either (.atom (.eq (.v 4) (.k 0))) (.atom (.ge (.mul 2 (.v 8)) (.sub (.sub (.neg (.v 6)) (.v 7)) (.k 2)))),
 .either (.atom (.lt (.v 23) (.k 0))) (.either (.atom (.gt (.v 23) (.k 0))) (.either (.atom (.lt (.v 16) (.k 0))) (.either (.atom (.gt (.v 16) (.k 0))) (.atom (.ge (.v 8) (.k 0)))))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.ge (.v 6) (.k 0))) (.atom (.eq (.v 23) (.k 0)))),
 .either (.atom (.gt (.v 4) (.k 0))) (.either (.atom (.le (.v 0) (.add (.v 2) (.mul 3 (.v 5))))) (.atom (.le (.mul 4 (.v 0)) (.add (.v 2) (.mul 4 (.v 1)))))),
 .either (.atom (.lt (.v 4) (.k 2))) (.either (.atom (.gt (.v 4) (.k 2))) (.either (.atom (.lt (.v 0) (.k 2))) (.either (.atom (.gt (.v 0) (.k 2))) (.either (.atom (.lt (.v 1) (.k 2))) (.either (.atom (.gt (.v 1) (.k 2))) (.either (.atom (.lt (.v 3) (.k 0))) (.either (.atom (.gt (.v 3) (.k 0))) (.either (.atom (.lt (.v 5) (.k 0))) (.either (.atom (.gt (.v 5) (.k 0))) (.atom (.ge (.v 8) (.k 1))))))))))))]
private theorem qf16:verify 48 (sub 2) qr16 qp16 (cutTable 24 0x80370419fc1c01c7f11041e00440188025001dfce41128007024a041c11982110665ece401381330065f8e3f98) 0x1b40036180494605c282250580f098c0c1e440c05c0e121230004ac0e6506da0cf90570822940f00e5a0404868c0144016201040c2e1c309b543c18fa8801840208181a8a0a02ec408063d00000502253618002700ed058fb614f20915cc21840e00b01c143bb02851b5f0c00a2300e7cc067f381092c28038449060d109830c814be304051d90008080a80a021aa26c0055300892c0612b0b06cc2a1e308860c1d640c20a1558242b1c6003c180700602541818d86186a0b980c202c307a10358060c0a1218021c601259808876190247e05fc82807844a81c1bb0404890c0003804d2602655867c56170a9850a86113a0709ac10121b300438c02783010b0c10840e1c1844506120c18502d61809da000a8c025030101e032207858c22303096105628321224300176c0203808d26032b9820bd61a2a1848e81e26b04848000008112909e0000008125001f660100f5a08e104bc82cc417aa0d2906c2528006b300904807a504708246415f20b06cc3413b4004618042702138c100785860612220780e0e0b18242400080408857c600961804d86026c181c546088a0c81e161818482c6112207854d000806011618092860405c0a840b8a0e01e1918185488241494000918044a6049202f902e483be419c20a8092d03028000810089420600a2012107006d083484178206839bc1002880203484194205029b1e1480000501048c0013804070112cc1043b0d009cf0304b30b01e122a0786ec12143630004e0101c0433304546c3402ffc0c30cc2c9c3093503c8f6090ada0004e0101c044e304118c3007858606122207858c1213b40009c040380c9c6092318640f0b8c0c2644100b1828246c600305804270100e036a98255f61b61985d386136a0811ec1414000002044a42001e40107c054416a2073d02c18fb60002ffa00410b88020128606de0617022f2059806138208010b901c02a7c05851b0c01a4300dc8c0602e4402c48c1211b0d780c2f80309840c202230585040c01840107c040354416a2073102c1c84d860001c0413810ae608da0d1f6c31e416c2090078eec12146c760000180446740014401f20103e05a20b3d02c18001880244023201e1015080c941620b087618036802138209c60a03c303030a910440708058c16132c300110c0443b0181e12ea1814f060a3e183a8826f030b84ec3a14a230000ab9006be302908c0d7c3049fcc3424b0f00e1b241860c828140000040400001c0400003604000440400620720a01b01007081801080200a840682053106c07c1c00080481c06c0401688000b80c1702002d10181f051106c2061208a200210041702002d10181f056106c1c00081c0400c000810080008240898e4e208000b80400a88060f8101f03e1061081d440d09372a000204022100020400d030002030224439800366017d98082702992c0fe415c20880700e0d24982028d880088020064080300180c6a0b8001f00d1049883002d440a0629343000007c08f419a209d102c1528006b301903806a503f08206413f20a06cc3013e030000b910026c30101801007123045c8c1c10307ac0c2211b0c888c361442300590043060210980c4260b1a0ee10580496818126e3001c0c020781027607211836083c6030c21053081e121630031012880ab408920710a860c33441c320f84c10028803040401f4207829999410028803040201d42068298981a0c000780427604c018148460ada0de104d08220b82c24bc0008180888b80f00160c0213b02108c15b41b3018570826841105c161200040e04440b80288020f80988380354416062d00020600d0300020502242c000203022122001008080195d1000170083e03620c00b510481800080c0280c0008080890a8170003e01620b00a5104288100c5250400020008064e400000b4000005000002000000f000005a05=true:=by decide +kernel
theorem row0_4 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=0))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=0))
 (h4:(u>=0))
 (h5:(u % 2=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=0)\/(y=1/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H+0)\/(a+16*u+3*H<=D+0)\/(3*a+32*u<=D+0))
 (h13:(p>=-1))
 (h14:(u=0)\/(2*p>=-z-t-2))
 (h15:(z % 2 < 0)\/(z % 2 > 0)\/(t % 2 < 0)\/(t % 2 > 0)\/(p>=0))
 (h16:(u=0)\/(z>=0)\/(z % 2=0))
 (h17:(u > 0)\/(a<=D+3*y)\/(4*a<=D+4*H))
 (h18:(u < 2)\/(u > 2)\/(a < 2)\/(a > 2)\/(H < 2)\/(H > 2)\/(r < 0)\/(r > 0)\/(y < 0)\/(y > 0)\/(p>=1))
 (h19:(a<=D+H+14))
 (h20:(y>=0))
 (h21:(y<=1))
 : 9*D+27*H+0*a+6*y-37*u+24*(u-u%4)+30*p+0+0*i+0*m>=11*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 4)<=2):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 4)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_dg:(0=(D% 4)):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 2 qf16 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),bad,extra_dg,extra_za,extra_f0,extra_ur,h21,h20,h13,h8,h4,h3,h1,h0,trivial⟩
  ⟨h11,h12,h14,h15,h16,h17,h18,trivial⟩
private def qr17:List R:=[.ge (.v 20) (.k 0),
 .lt (.v 21) (.k 2),
 .ge (.v 21) (.k 0),
 .lt (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.mul 10 (.v 2)) (.mul 56 (.v 1))) (.mul 0 (.v 0))) (.mul 5 (.v 5))) (.mul 64 (.v 4))) (.mul 92 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 211)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 35 (.v 21)) (.k 0)),
 .eq (.k 0) (.v 22),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 1),
 .le (.v 5) (.k 1),
 .le (.v 0) (.add (.add (.v 2) (.v 1)) (.k 14)),
 .ge (.v 2) (.neg (.k 12)),
 .ge (.v 1) (.neg (.k 1)),
 .ge (.v 0) (.k 0)]
private def qp17:List P:=[.either (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.gt (.v 4) (.k 0)))) (.both (.atom (.eq (.v 5) (.k 0))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.k 16)))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 13)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 20))))))]
private theorem qf17:verify 48 (sub 1) qr17 qp17 (cutTable 4 0x80270049f4dbf83) 0x29002b86010e1838a817e4080062a02200c0610a4005e18045660e2a05a902001b2808303018400329000386012a02850c10203051502e081c10000402006064234300190c0216b07070c1a540a24182423607005082510180004d880178180807a880e2bd82c0c948094d981c23606013260102440600721804a0602011e20385560b01872024726078a034a6c0812e4006200918c04540b42050a8c12340700608d81024406000a18043860e2a058b8c12a40700608d810208630600015b2005a46027018302860b5618298860956dc1d080c1220300950002e61052070b8c16a40a008ca0304210060805440400f4203029012119100=true:=by decide +kernel
theorem row1_0 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=-1))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=-12))
 (h4:(u>=0))
 (h5:(u % 1=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H+16)\/(a+16*u+3*H<=D+13)\/(3*a+32*u<=D+20))
 (h13:(a<=D+H+14))
 (h14:(y>=0))
 (h15:(y<=1))
 : 10*D+56*H+0*a-5*y-64*u+92*(u-u%2)+0*p+211+0*i+0*m>=35*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 2)<=1):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 2)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_dg:(0=(D% 4)):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 1 qf17 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),bad,extra_dg,extra_za,extra_f0,extra_ur,h15,h13,h3,h1,h0,trivial⟩
  ⟨h11,h12,trivial⟩
private def qr18:List R:=[.ge (.v 20) (.k 0),
 .lt (.v 21) (.k 2),
 .lt (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.mul 10 (.v 2)) (.mul 56 (.v 1))) (.mul 0 (.v 0))) (.mul 5 (.v 5))) (.mul 64 (.v 4))) (.mul 92 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 109)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 35 (.v 21)) (.k 0)),
 .eq (.k 0) (.v 22),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 1),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .le (.v 0) (.add (.add (.v 2) (.v 1)) (.k 14)),
 .ge (.v 7) (.k 0),
 .ge (.v 4) (.k 0),
 .ge (.v 2) (.neg (.k 8)),
 .ge (.v 1) (.neg (.k 1)),
 .ge (.v 0) (.k 0)]
private def qp18:List P:=[.either (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.gt (.v 4) (.k 0)))) (.both (.atom (.eq (.v 5) (.k 0))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.k 12)))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 11)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 15)))))),
 .either (.atom (.lt (.v 2) (.neg (.k 8)))) (.either (.atom (.gt (.v 2) (.neg (.k 8)))) (.both (.atom (.gt (.v 4) (.k 0))) (.atom (.ge (.v 1) (.add (.v 0) (.k 1)))))),
 .either (.atom (.lt (.v 2) (.neg (.k 4)))) (.either (.atom (.gt (.v 2) (.neg (.k 4)))) (.either (.atom (.lt (.v 4) (.k 0))) (.either (.atom (.gt (.v 4) (.k 0))) (.either (.atom (.lt (.v 0) (.k 7))) (.either (.atom (.gt (.v 0) (.k 7))) (.atom (.ge (.v 1) (.k 5))))))))]
private theorem qf18:verify 48 (sub 1) qr18 qp18 (cutTable 14 0x2049c003800f004df41c0927f370849f01c0127e07021dfc1bf1b) 0x405c03c40003c0c03820a812a40eaa080402e0007c080b84ca81a20306290240200f03840e0c015e300968c08e030983e0dc618311860a0b58250810126304001e1804049880205c26540d00803c0ef8303040a0c0064300818510053c30981e0d3a041eac0fc830304390008c6012a18098808540d42060d0240200f03848001010030190980e0c0034300990c041eb06120c1784090075a0304120c0219300190c08b414169844070601e0b0090800a32180148063430201e0c2418383d6150c985822880084024280c100c880c841500b0730202f2e5200078c020b851006122a0700e0c0092a0404006190c001eb00920c04183020e0c0cb40b01c1e100b800a8042030183e0901c20a40e00d03c181028300120c065402321818170c00e1000d03c18108400a20091025082c01c0a0000060400002c042030203e0005c32541301c22a40f00e03c1a10440000110f032b00022048070191968c0c02a402a2018acc2c541001c1c017940a08207200118c08c4052a07210345460c1a0500481e080900c3218003d601241808306041c181968160383c201700150084060307c1203841481c01a07830205060024180ca8046430302e1801c2001a0783021080144012204a10580381400000c08000058084060407c000b864a82603845481e01c0783420880000221e0656000440900e03232d001002022021200191804706030818143d60e01c18840a00915582024880040300910c07840512583807061902802463608097200118c08c4052a07210345460c1a0500481e0809101800706011c180c1f0287ac1c0383148140122db04049096410007860305c2af83099503c070680501e090822006100508042230a9503c07069902c02be81212e4000c1808506032a07840c1c1e3068052d024204060007c020b854a81e038354816014078242084056c8008c1805a46027018401f072b0c1ac43062b6e148409092b820051004880884110094203831514c60c015e300e30c060f808b4606701856e060d0b582d0814130400a20291019082601684090628a2004100c880a841442092103c0281c9d0802850082015100c8808841300907202625220000088281920000068111000005000001c000004600002e04=true:=by decide +kernel
theorem row1_1 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=-1))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=-8))
 (h4:(u>=0))
 (h5:(u % 1=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H+12)\/(a+16*u+3*H<=D+11)\/(3*a+32*u<=D+15))
 (h13:(u > 0)\/(a<=D+11))
 (h14:(D < -8)\/(D > -8)\/(u > 0/\H>=a+1))
 (h15:(D < -4)\/(D > -4)\/(u < 0)\/(u > 0)\/(a < 7)\/(a > 7)\/(H>=5))
 (h16:(a<=D+H+14))
 (h17:(y>=0))
 (h18:(y<=1))
 : 10*D+56*H+0*a-5*y-64*u+92*(u-u%2)+0*p+109+0*i+0*m>=35*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 2)<=1):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 2)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_dg:(0=(D% 4)):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 1 qf18 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),bad,extra_dg,extra_za,extra_f0,extra_ur,h18,h17,h16,h8,h4,h3,h1,h0,trivial⟩
  ⟨h11,h12,h14,h15,trivial⟩
private def qr19:List R:=[.lt (.v 21) (.k 2),
 .lt (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.mul 10 (.v 2)) (.mul 56 (.v 1))) (.mul 0 (.v 0))) (.mul 5 (.v 5))) (.mul 64 (.v 4))) (.mul 92 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 0)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 35 (.v 21)) (.k 8)),
 .eq (.k 0) (.v 22),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 1),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .ge (.v 0) (.k 1),
 .ge (.v 4) (.k 0),
 .ge (.v 2) (.k 0),
 .ge (.v 1) (.k 0)]
private def qp19:List P:=[.either (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.gt (.v 4) (.k 0)))) (.both (.atom (.eq (.v 5) (.k 0))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.neg (.k 4))))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 3)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 5)))))),
 .either (.atom (.gt (.v 4) (.k 0))) (.atom (.le (.v 0) (.v 2)))]
private theorem qf19:verify 48 (sub 1) qr19 qp19 (cutTable 6 0x200cc0038125021dfc1c01b) 0x880300290080f0180e062a04790283860d08004241800c860103c0603818a81028305070c1a10501e30001e0152026903d0060d01c1000c07814220800840da201a102c039081e0c4a00a80300a900c0f0200e072a04f902c3860e082024007321800906042a0181e0601c1228306870c201144005202080c0c54050e18480705804e502020706001c1804286031018183d60501c16a40a00916d820249a0800840fa200a103404108220c4a48440000100c1070423000002022200418180548040780c07031502148142b3068410101918c00d401119808b860652038d8c121e306040018a0c00e40103c041e302840c0c5407c2048413803990c0048301150040f0300e091418343861008a20029018406042a01870c240382c027281010383000e0c0214302880c081eb0180e0b52050048b6c10124d04004207d1005081a0208411062524001004022022000008050828211800000811110800004600002e02=true:=by decide +kernel
theorem row1_2 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=0))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=0))
 (h4:(u>=0))
 (h5:(u % 1=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H + -4)\/(a+16*u+3*H<=D+3)\/(3*a+32*u<=D+5))
 (h13:(u > 0)\/(a<=D))
 (h14:(a>=1))
 (h15:(a<=D+H+14))
 (h16:(y>=0))
 (h17:(y<=1))
 : 10*D+56*H+0*a-5*y-64*u+92*(u-u%2)+0*p+0+0*i+0*m>=35*(a%2)+8:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 2)<=1):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 2)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_dg:(0=(D% 4)):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 1 qf19 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_lt_of_pos _ (by decide)),bad,extra_dg,extra_f0,extra_ur,h17,h16,h14,h4,h3,h1,trivial⟩
  ⟨h11,h12,h13,trivial⟩
private def qr20:List R:=[.lt (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.mul 10 (.v 2)) (.mul 56 (.v 1))) (.mul 0 (.v 0))) (.mul 5 (.v 5))) (.mul 64 (.v 4))) (.mul 92 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 0)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 35 (.v 21)) (.k 0)),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 1),
 .le (.v 5) (.k 1),
 .eq (.v 0) (.k 0),
 .ge (.v 2) (.k 0),
 .ge (.v 1) (.k 0),
 .ge (.v 0) (.k 0)]
private def qp20:List P:=[.either (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.gt (.v 4) (.k 0)))) (.both (.atom (.eq (.v 5) (.k 0))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.neg (.k 4))))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 3)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 5))))))]
private theorem qf20:verify 48 (sub 1) qr20 qp20 (cutTable 2 0x2009c003) 0x248014030090ee0e8c304e5019cc6042bd80ca8041064001418046a0e25304950185c60408d80c00820386005200954220814540710181823604003081a1800c86020b5c203860a2a03920c0c11b020018411920c006430085ae0e1c304950185c60408d80c0082084406012a00070c14a40908d8205c60508d81000c2108034402009420402101100=true:=by decide +kernel
theorem row1_2z {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=0))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=0))
 (h4:(u>=0))
 (h5:(u % 1=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H + -4)\/(a+16*u+3*H<=D+3)\/(3*a+32*u<=D+5))
 (h13:(u > 0)\/(a<=D))
 (h14:(a=0))
 (h15:(a<=D+H+14))
 (h16:(y>=0))
 (h17:(y<=1))
 : 10*D+56*H+0*a-5*y-64*u+92*(u-u%2)+0*p+0+0*i+0*m>=35*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 2)<=1):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 2)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 1 qf20 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨bad,extra_za,extra_f0,extra_ur,h17,h14,h3,h1,h0,trivial⟩
  ⟨h11,h12,trivial⟩
private def qr21:List R:=[.lt (.v 21) (.k 2),
 .lt (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.mul 10 (.v 2)) (.mul 56 (.v 1))) (.mul 0 (.v 0))) (.mul 5 (.v 5))) (.mul 64 (.v 4))) (.mul 92 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 96)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 35 (.v 21)) (.k 0)),
 .le (.v 20) (.k 1),
 .le (.v 5) (.k 1),
 .eq (.v 0) (.k 1),
 .ge (.v 4) (.k 0),
 .ge (.v 2) (.k 16),
 .ge (.v 1) (.k 0)]
private def qp21:List P:=[]
private theorem qf21:verify 48 (sub 1) qr21 qp21 (cutTable 2 0x2009c003) 0x1c300070c12a4082a02880c0800611b01038018d0c0064300846c044830215014507060e18242086880000e84064202821000=true:=by decide +kernel
theorem row1_3 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=0))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=16))
 (h4:(u>=0))
 (h5:(u % 1=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=1/\u > 0)\/(y=0/\u=0))
 (h12:(a=1))
 (h13:(a<=D+H+14))
 (h14:(y>=0))
 (h15:(y<=1))
 : 10*D+56*H+0*a-5*y-64*u+92*(u-u%2)+0*p-96+0*i+0*m>=35*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 2)<=1):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 1 qf21 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_lt_of_pos _ (by decide)),bad,extra_ur,h15,h12,h4,h3,h1,trivial⟩
  trivial
private def qr22:List R:=[.lt (.v 21) (.k 2),
 .ge (.v 21) (.k 0),
 .lt (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.mul 10 (.v 2)) (.mul 56 (.v 1))) (.mul 0 (.v 0))) (.mul 5 (.v 5))) (.mul 64 (.v 4))) (.mul 92 (.sub (.v 4) (.v 20)))) (.mul 0 (.v 8))) (.k 0)) (.mul 0 (.v 9))) (.mul 0 (.v 10))) (.add (.mul 35 (.v 21)) (.k 0)),
 .eq (.k 0) (.v 22),
 .le (.v 21) (.v 0),
 .le (.v 20) (.v 4),
 .le (.v 20) (.k 1),
 .le (.v 5) (.k 1),
 .ge (.v 5) (.k 0),
 .ge (.v 4) (.k 0),
 .ge (.v 2) (.k 0),
 .ge (.v 1) (.k 0),
 .ge (.v 0) (.k 0)]
private def qp22:List P:=[.either (.atom (.eq (.v 5) (.k 0))) (.both (.atom (.eq (.v 5) (.k 1))) (.atom (.eq (.v 4) (.k 0)))),
 .either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.le (.mul 4 (.v 0)) (.add (.add (.v 2) (.mul 4 (.v 1))) (.k 0)))) (.either (.atom (.le (.add (.add (.v 0) (.mul 16 (.v 4))) (.mul 3 (.v 1))) (.add (.v 2) (.k 0)))) (.atom (.le (.add (.mul 3 (.v 0)) (.mul 32 (.v 4))) (.add (.v 2) (.k 0)))))),
 .either (.atom (.gt (.v 4) (.k 0))) (.either (.atom (.le (.v 0) (.add (.v 2) (.mul 3 (.v 5))))) (.atom (.le (.mul 4 (.v 0)) (.add (.v 2) (.mul 4 (.v 1)))))),
 .either (.atom (.lt (.v 2) (.k 0))) (.either (.atom (.gt (.v 2) (.k 0))) (.either (.atom (.eq (.v 4) (.k 0))) (.either (.atom (.eq (.v 21) (.k 0))) (.both (.atom (.le (.v 3) (.neg (.k 2)))) (.atom (.le (.mul 8 (.v 4)) (.mul 3 (.v 0))))))))]
private theorem qf22:verify 48 (sub 1) qr22 qp22 (cutTable 8 0x820cfe0e00dc01281070466001c007) 0xb4c0064300920c06b40f0c982c0704846c1000c1040020402001e0848e4008200c100860603aa0680e0b008da0304050c0020303070c24540e01c18a40a00908d81c20346006200d1008206100e1839aa140c5200000a044484006201210110a0601e0a570400a2008072103508080a5054a4000f1804a8061c307a00c1a03824018a8081184002200a1008a8082230800e0a3204003fd014248800002406008211040e210072952000a0c0254038207880c15c4090062a028429000506022a02410404060be205003950182028600101808a80a1c30880e0b5204804046c0c1044000012031a028848038314800000811110d1002080401e840e4202828b6c00383008e0c041eb01a90384060ae20480304080c00383008e0c041eb01a903807048030b6c081046300068c02383019c0c083d302970c18d4092081f981824a0600121804f06031c18103d60501c17240900826d81824948800002210065200001c044650463007100c881a3f3083503cb860b11982481c22880084018201a1035082001e0c4e00c1a300190c02a40208d820070507ac1e193080413140c0063300936c1d240d17982c0704046c0e00a104a484000002e01=true:=by decide +kernel
theorem row1_4 {a H D r u y z t p i m:Int}
 (h0:(a>=0))
 (h1:(H>=0))
 (h2:(D=8*a+20*r-8*u))
 (h3:(D>=0))
 (h4:(u>=0))
 (h5:(u % 1=0))
 (h6:(2*t=a+H+y))
 (h7:(z=a+y+r-2*u))
 (h8:(t>=0))
 (h9:(i>=0))
 (h10:(m>=0))
 (h11:(y=0)\/(y=1/\u=0))
 (h12:(u=0)\/(4*a<=D+4*H+0)\/(a+16*u+3*H<=D+0)\/(3*a+32*u<=D+0))
 (h13:(u > 0)\/(a<=D+3*y)\/(4*a<=D+4*H))
 (h14:(D < 0)\/(D > 0)\/(u=0)\/(a % 2=0)\/(r<=-2/\8*u<=3*a))
 (h15:(a<=D+H+14))
 (h16:(y>=0))
 (h17:(y<=1))
 : 10*D+56*H+0*a-5*y-64*u+92*(u-u%2)+0*p+0+0*i+0*m>=35*(a%2)+0:=by
 apply Int.le_of_not_gt
 intro bad
 have extra_ur:((u% 2)<=1):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_f0:((u% 2)<=u):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_za:((a% 2)<=a):=by clear *- h0 h2 h4 h5 h6 h7;omega
 have extra_dg:(0=(D% 4)):=by clear *- h0 h2 h4 h5 h6 h7;omega
 exact runQ 1 qf22 h2 h7 h6 (Int.dvd_of_emod_eq_zero h5)
  ⟨(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),bad,extra_dg,extra_za,extra_f0,extra_ur,h17,h16,h4,h3,h1,h0,trivial⟩
  ⟨h11,h12,h13,h14,trivial⟩
end
private theorem qSite0 {l:ℕ} {a H r u y t p i m:Int} (s:Site 0 l a H r u y t p i m) :
 (H>=-1)/\(0<=y/\y<=1)/\((y=1/\u > 0)\/(y=0/\u=0))/\0<=t/\((8*a+20*r-8*u)>=-12)/\
 a<=8*a+20*r-8*u+H+14/\((u=0)\/(4*a<=(8*a+20*r-8*u)+4*H+16)\/(a+16*u+3*H<=(8*a+20*r-8*u)+13)\/(3*a+32*u<=(8*a+20*r-8*u)+20)):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 have hh:=s.low (by decide)
 have hy:=s.node (by decide)
 have ys:0<=y/\y<=1:=by clear *- hy hu;split at hy <;> omega
 have yy:(y=1/\u>0)\/(y=0/\u=0):=by clear *- hy hu;split at hy <;> omega
 have ht:0<=t:=by clear *- ha it hh ys;omega
 have lo:=(s.z rfl).1
 have ps:=(s.z rfl).2
 have ct:=s.uv5 (by decide)
 simp [uhx,ufX] at ct
 have amax:a<=8*a+20*r-8*u+H+14:=by clear *- hh lo ps ys;omega
 exact ⟨hh,ys,yy,ht,lo,amax,(by clear *- hu ct;omega)⟩
private theorem qSite1 {l:ℕ} {a H r u y t p i m:Int} (s:Site 1 l a H r u y t p i m) :
 (H>=-1)/\(0<=y/\y<=1)/\((y=1/\u > 0)\/(y=0/\u=0))/\0<=t/\((8*a+20*r-8*u)>=-8)/\
 a<=8*a+20*r-8*u+H+14/\((u=0)\/(4*a<=(8*a+20*r-8*u)+4*H+12)\/(a+16*u+3*H<=(8*a+20*r-8*u)+11)\/(3*a+32*u<=(8*a+20*r-8*u)+15)):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 have hh:=s.low (by decide)
 have hy:=s.node (by decide)
 have ys:0<=y/\y<=1:=by clear *- hy hu;split at hy <;> omega
 have yy:(y=1/\u>0)\/(y=0/\u=0):=by clear *- hy hu;split at hy <;> omega
 have ht:0<=t:=by clear *- ha it hh ys;omega
 have lo:=(s.o rfl).1
 have ps:=(s.o rfl).2.1
 have ct:=s.uv5 (by decide)
 simp [uhx,ufX] at ct
 have amax:a<=8*a+20*r-8*u+H+14:=by clear *- hh lo ps ys;omega
 exact ⟨hh,ys,yy,ht,lo,amax,(by clear *- hu ct;omega)⟩
private theorem qSite2 {l:ℕ} {a H r u y t p i m:Int} (s:Site 2 l a H r u y t p i m) :
 (H>=0)/\(0<=y/\y<=1)/\((y=1/\u > 0)\/(y=0/\u=0))/\0<=t/\((8*a+20*r-8*u)>=0)/\
 a<=8*a+20*r-8*u+H+14/\((u=0)\/(4*a<=(8*a+20*r-8*u)+4*H + -4)\/(a+16*u+3*H<=(8*a+20*r-8*u)+3)\/(3*a+32*u<=(8*a+20*r-8*u)+5)):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 have hh:=s.mid (by decide)
 have hy:=s.node (by decide)
 have ys:0<=y/\y<=1:=by clear *- hy hu;split at hy <;> omega
 have yy:(y=1/\u>0)\/(y=0/\u=0):=by clear *- hy hu;split at hy <;> omega
 have ht:0<=t:=by clear *- ha it hh ys;omega
 have lo:=(s.d rfl).1
 have ps:=(s.d rfl).2.1
 have ct:=s.uv5 (by decide)
 simp [uhx,ufX] at ct
 have amax:a<=8*a+20*r-8*u+H+14:=by clear *- hh lo ps ys;omega
 exact ⟨hh,ys,yy,ht,lo,amax,(by clear *- hu ct;omega)⟩
private theorem qSite3 {l:ℕ} {a H r u y t p i m:Int} (s:Site 3 l a H r u y t p i m) :
 (H>=0)/\(0<=y/\y<=1)/\((y=1/\u > 0)\/(y=0/\u=0))/\0<=t/\((8*a+20*r-8*u)>=16)/\
 a<=8*a+20*r-8*u+H+14/\((a=1)):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 have hh:=s.mid (by decide)
 have hy:=s.node (by decide)
 have ys:0<=y/\y<=1:=by clear *- hy hu;split at hy <;> omega
 have yy:(y=1/\u>0)\/(y=0/\u=0):=by clear *- hy hu;split at hy <;> omega
 have ht:0<=t:=by clear *- ha it hh ys;omega
 have lo:=(s.tri rfl).1
 have ps:=(s.tri rfl).2.1
 have amax:a<=8*a+20*r-8*u+H+14:=by clear *- hh lo ps ys;omega
 exact ⟨hh,ys,yy,ht,lo,amax,ps⟩
private theorem qSite4 {l:ℕ} {a H r u y t p i m:Int} (s:Site 4 l a H r u y t p i m) :
 (H>=0)/\(0<=y/\y<=1)/\((y=0)\/(y=1/\u=0))/\0<=t/\((8*a+20*r-8*u)>=0)/\
 a<=8*a+20*r-8*u+H+14/\((u=0)\/(4*a<=(8*a+20*r-8*u)+4*H+0)\/(a+16*u+3*H<=(8*a+20*r-8*u)+0)\/(3*a+32*u<=(8*a+20*r-8*u)+0)):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 have hh:=s.mid (by decide)
 have ys:=(s.out rfl).1
 have y0:=(s.out rfl).2.1
 have yy:y=0\/(y=1/\u=0):=by omega
 have ht:0<=t:=by clear *- ha it hh ys;omega
 have lo:=(s.out rfl).2.2.1
 have ps:=(s.out rfl).2.2.2.2.1
 have ct:=outsideAux s
 have amax:a<=8*a+20*r-8*u+H+14:=by clear *- hh lo ps ys;omega
 exact ⟨hh,ys,yy,ht,lo,amax,(by simpa using ct)⟩
def Q4mix:Mix:=⟨26,155,5,-4,-160,200,0⟩
def Q4rate:Rate:=⟨557,265,550,95,10,100,37⟩
theorem gQ4_0 {l:Nat} {a H r u y t p i m:Int}
 (s:Site 0 l a H r u y t p i m) (dv:(4:Int) ∣ u)
 (lev:3<=l/\l<=4)
 :
 Q4rate.den*(a%2)+Q4rate.pen 0 a<=
 Q4mix.eval (8*a+20*r-8*u) H a y u (wci 4 u) p+Q4rate.node 0+(Q4rate.i*i+Q4rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite0 s
 have cq:=qc4 hu dv
 have f:=s.fl lev.2
 have t0:=f.sz (by clear *- lev;omega)
 have z0:=f.az (by clear *- lev;omega)
 have rz:=f.rz lev.1
 have par:(a+y+r-2*u+t)%4=0:=by clear *- rz t0 z0;omega
 have paid:=row4_0 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct t0 par
  amax ys.1 ys.2
 simp [Q4mix,Q4rate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem gQ4_1 {l:Nat} {a H r u y t p i m:Int}
 (s:Site 1 l a H r u y t p i m) (dv:(4:Int) ∣ u)
 (lev:3<=l/\l<=4)
 :
 Q4rate.den*(a%2)+Q4rate.pen 1 a<=
 Q4mix.eval (8*a+20*r-8*u) H a y u (wci 4 u) p+Q4rate.node 1+(Q4rate.i*i+Q4rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite1 s
 have cq:=qc4 hu dv
 have f:=s.fl lev.2
 have t0:=f.sz (by clear *- lev;omega)
 have z0:=f.az (by clear *- lev;omega)
 have rz:=f.rz lev.1
 have par:(a+y+r-2*u+t)%4=0:=by clear *- rz t0 z0;omega
 have odd:=oddAux s lev par
 have hit:=s.hit rfl
 have one:=s.one rfl
 have paid:=row4_1 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct t0 par
  (by clear *- one;omega) (by clear *- lev hit;omega) (by clear *- odd;omega) amax ys.1
  ys.2
 simp [Q4mix,Q4rate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem gQ4_2 {l:Nat} {a H r u y t p i m:Int}
 (s:Site 2 l a H r u y t p i m) (dv:(4:Int) ∣ u)
 (lev:3<=l/\l<=4)
 (hp:1<=a)
 :
 Q4rate.den*(a%2)+Q4rate.pen 2 a<=
 Q4mix.eval (8*a+20*r-8*u) H a y u (wci 4 u) p+Q4rate.node 2+(Q4rate.i*i+Q4rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite2 s
 have cq:=qc4 hu dv
 have f:=s.fl lev.2
 have t0:=f.sz (by clear *- lev;omega)
 have z0:=f.az (by clear *- lev;omega)
 have rz:=f.rz lev.1
 have par:(a+y+r-2*u+t)%4=0:=by clear *- rz t0 z0;omega
 have paid:=row4_2 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct t0 par
  hp amax ys.1 ys.2
 simp [Q4mix,Q4rate,Mix.eval,Rate.pen,Rate.node,cq,hp]
 clear *- paid
 omega
theorem gQ4_2z {l:Nat} {a H r u y t p i m:Int}
 (s:Site 2 l a H r u y t p i m) (dv:(4:Int) ∣ u)
 (lev:3<=l/\l<=4)
 (hp : ¬1<=a)
 :
 Q4rate.den*(a%2)+Q4rate.pen 2 a<=
 Q4mix.eval (8*a+20*r-8*u) H a y u (wci 4 u) p+Q4rate.node 2+(Q4rate.i*i+Q4rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite2 s
 have cq:=qc4 hu dv
 have f:=s.fl lev.2
 have t0:=f.sz (by clear *- lev;omega)
 have z0:=f.az (by clear *- lev;omega)
 have rz:=f.rz lev.1
 have par:(a+y+r-2*u+t)%4=0:=by clear *- rz t0 z0;omega
 have paid:=row4_2z (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct t0 par
  (by clear *- ha hp;omega) amax ys.1 ys.2
 simp [Q4mix,Q4rate,Mix.eval,Rate.pen,Rate.node,cq,hp]
 clear *- paid
 omega
theorem gQ4_3 {l:Nat} {a H r u y t p i m:Int}
 (s:Site 3 l a H r u y t p i m) (dv:(4:Int) ∣ u)
 (lev:3<=l/\l<=4)
 :
 Q4rate.den*(a%2)+Q4rate.pen 3 a<=
 Q4mix.eval (8*a+20*r-8*u) H a y u (wci 4 u) p+Q4rate.node 3+(Q4rate.i*i+Q4rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite3 s
 have cq:=qc4 hu dv
 have f:=s.fl lev.2
 have t0:=f.sz (by clear *- lev;omega)
 have z0:=f.az (by clear *- lev;omega)
 have rz:=f.rz lev.1
 have par:(a+y+r-2*u+t)%4=0:=by clear *- rz t0 z0;omega
 have paid:=row4_3 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct t0 par
  amax ys.1 ys.2
 simp [Q4mix,Q4rate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem gQ4_4 {l:Nat} {a H r u y t p i m:Int}
 (s:Site 4 l a H r u y t p i m) (dv:(4:Int) ∣ u)
 (lev:3<=l/\l<=4)
 :
 Q4rate.den*(a%2)+Q4rate.pen 4 a<=
 Q4mix.eval (8*a+20*r-8*u) H a y u (wci 4 u) p+Q4rate.node 4+(Q4rate.i*i+Q4rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite4 s
 have cq:=qc4 hu dv
 have f:=s.fl lev.2
 have t0:=f.sz (by clear *- lev;omega)
 have z0:=f.az (by clear *- lev;omega)
 have rz:=f.rz lev.1
 have par:(a+y+r-2*u+t)%4=0:=by clear *- rz t0 z0;omega
 have paid:=row4_4 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct t0 par
  amax ys.1 ys.2
 simp [Q4mix,Q4rate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem checkQ4 {k:Nat} {l:Nat} {a H r u y t p i m:Int}
 (s:Site k l a H r u y t p i m) (dv:(4:Int) ∣ u)
 (lev:3<=l/\l<=4)
 :
 Q4rate.den*(a%2)+Q4rate.pen k a<=
 Q4mix.eval (8*a+20*r-8*u) H a y u (wci 4 u) p+Q4rate.node k+(Q4rate.i*i+Q4rate.m*m):=by
 have hk:=s.kind
 have cs:k=0\/k=1\/k=2\/k=3\/k=4:=by omega
 rcases cs with h|h|h|h|h <;> subst k
 ·exact gQ4_0 s dv lev
 ·exact gQ4_1 s dv lev
 ·by_cases hp:1<=a
  ·exact gQ4_2 s dv lev hp
  exact gQ4_2z s dv lev hp
 ·exact gQ4_3 s dv lev
 ·exact gQ4_4 s dv lev
def Q2mix:Mix:=⟨10,138,0,-21,-138,193,0⟩
def Q2rate:Rate:=⟨314,157,230,56,0,26,0⟩
theorem gQ2_0 {l j:Nat} {a H r u y t p i m:Int}
 (s:Site 0 l a H r u y t p i m) (dv:(2:Int) ∣ u)
 (lev:2<=j) (info:wdd j a r u y t p)
 :
 Q2rate.den*(a%2)+Q2rate.pen 0 a<=
 Q2mix.eval (8*a+20*r-8*u) H a y u (wci 2 u) p+Q2rate.node 0+(Q2rate.i*i+Q2rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite0 s
 have cq:=qc2 hu dv
 obtain ⟨t0,z0,jet,neg⟩:=deepAux (H:=H) info lev ha ht ys hu (by clear *- lo;omega)
 have paid:=row2_0 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct t0 z0
  (by clear *- neg;omega) amax ys.1 ys.2
 simp [Q2mix,Q2rate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem gQ2_1 {l j:Nat} {a H r u y t p i m:Int}
 (s:Site 1 l a H r u y t p i m) (dv:(2:Int) ∣ u)
 (lev:2<=j) (info:wdd j a r u y t p)
 :
 Q2rate.den*(a%2)+Q2rate.pen 1 a<=
 Q2mix.eval (8*a+20*r-8*u) H a y u (wci 2 u) p+Q2rate.node 1+(Q2rate.i*i+Q2rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite1 s
 have ps:=(s.o rfl).2.1
 have cq:=qc2 hu dv
 obtain ⟨t0,z0,jet,neg⟩:=deepAux (H:=H) info lev ha ht ys hu (by clear *- lo;omega)
 have paid:=row2_1 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct t0 z0
  (by clear *- jet;apply Classical.byContradiction;intro contra;apply jet <;> omega) (by clear *- neg;omega) (by clear *- hu ps;omega) amax ys.1
  ys.2
 simp [Q2mix,Q2rate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem gQ2_2 {l j:Nat} {a H r u y t p i m:Int}
 (s:Site 2 l a H r u y t p i m) (dv:(2:Int) ∣ u)
 (lev:2<=j) (info:wdd j a r u y t p)
 (hp:1<=a)
 :
 Q2rate.den*(a%2)+Q2rate.pen 2 a<=
 Q2mix.eval (8*a+20*r-8*u) H a y u (wci 2 u) p+Q2rate.node 2+(Q2rate.i*i+Q2rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite2 s
 have ps:=(s.d rfl).2.1
 have cq:=qc2 hu dv
 obtain ⟨t0,z0,jet,neg⟩:=deepAux (H:=H) info lev ha ht ys hu (by clear *- lo;omega)
 have paid:=row2_2 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct t0 z0
  (by clear *- hu ps;omega) hp amax ys.1 ys.2
 simp [Q2mix,Q2rate,Mix.eval,Rate.pen,Rate.node,cq,hp]
 clear *- paid
 omega
theorem gQ2_2z {l j:Nat} {a H r u y t p i m:Int}
 (s:Site 2 l a H r u y t p i m) (dv:(2:Int) ∣ u)
 (lev:2<=j) (info:wdd j a r u y t p)
 (hp : ¬1<=a)
 :
 Q2rate.den*(a%2)+Q2rate.pen 2 a<=
 Q2mix.eval (8*a+20*r-8*u) H a y u (wci 2 u) p+Q2rate.node 2+(Q2rate.i*i+Q2rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite2 s
 have ps:=(s.d rfl).2.1
 have cq:=qc2 hu dv
 obtain ⟨t0,z0,jet,neg⟩:=deepAux (H:=H) info lev ha ht ys hu (by clear *- lo;omega)
 have paid:=row2_2z (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct t0 z0
  (by clear *- hu ps;omega) (by clear *- ha hp;omega) amax ys.1 ys.2
 simp [Q2mix,Q2rate,Mix.eval,Rate.pen,Rate.node,cq,hp]
 clear *- paid
 omega
theorem gQ2_3 {l j:Nat} {a H r u y t p i m:Int}
 (s:Site 3 l a H r u y t p i m) (dv:(2:Int) ∣ u)
 (lev:2<=j) (info:wdd j a r u y t p)
 :
 Q2rate.den*(a%2)+Q2rate.pen 3 a<=
 Q2mix.eval (8*a+20*r-8*u) H a y u (wci 2 u) p+Q2rate.node 3+(Q2rate.i*i+Q2rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite3 s
 have cq:=qc2 hu dv
 obtain ⟨t0,z0,jet,neg⟩:=deepAux (H:=H) info lev ha ht ys hu (by clear *- lo;omega)
 have paid:=row2_3 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct t0 z0
  amax ys.1 ys.2
 simp [Q2mix,Q2rate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem gQ2_4 {l j:Nat} {a H r u y t p i m:Int}
 (s:Site 4 l a H r u y t p i m) (dv:(2:Int) ∣ u)
 (lev:2<=j) (info:wdd j a r u y t p)
 :
 Q2rate.den*(a%2)+Q2rate.pen 4 a<=
 Q2mix.eval (8*a+20*r-8*u) H a y u (wci 2 u) p+Q2rate.node 4+(Q2rate.i*i+Q2rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite4 s
 have ps:=(s.out rfl).2.2.2.2.1
 have cq:=qc2 hu dv
 obtain ⟨t0,z0,jet,neg⟩:=deepAux (H:=H) info lev ha ht ys hu (by clear *- lo;omega)
 have paid:=row2_4 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct t0 z0
  (by clear *- jet;apply Classical.byContradiction;intro contra;apply jet <;> omega) (by clear *- neg;omega) (by clear *- hu ps;omega) amax ys.1
  ys.2
 simp [Q2mix,Q2rate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem checkQ2 {k:Nat} {l j:Nat} {a H r u y t p i m:Int}
 (s:Site k l a H r u y t p i m) (dv:(2:Int) ∣ u)
 (lev:2<=j) (info:wdd j a r u y t p)
 :
 Q2rate.den*(a%2)+Q2rate.pen k a<=
 Q2mix.eval (8*a+20*r-8*u) H a y u (wci 2 u) p+Q2rate.node k+(Q2rate.i*i+Q2rate.m*m):=by
 have hk:=s.kind
 have cs:k=0\/k=1\/k=2\/k=3\/k=4:=by omega
 rcases cs with h|h|h|h|h <;> subst k
 ·exact gQ2_0 s dv lev info
 ·exact gQ2_1 s dv lev info
 ·by_cases hp:1<=a
  ·exact gQ2_2 s dv lev info hp
  exact gQ2_2z s dv lev info hp
 ·exact gQ2_3 s dv lev info
 ·exact gQ2_4 s dv lev info
def QEmix:Mix:=⟨9,27,0,6,-37,24,30⟩
def QErate:Rate:=⟨226,113,112,11,0,0,0⟩
theorem gQE_0 {l j:Nat} {a H r u y t p i m:Int}
 (s:Site 0 l a H r u y t p i m) (dv:(2:Int) ∣ u)
 (lev:j<=1) (info:wdd j a r u y t p)
 :
 QErate.den*(a%2)+QErate.pen 0 a<=
 QEmix.eval (8*a+20*r-8*u) H a y u (wci 2 u) p+QErate.node 0+(QErate.i*i+QErate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite0 s
 have cq:=qc2 hu dv
 obtain ⟨fee0,fee1,fee2,fee3,fee4,fee5,fee6⟩:=feeAux info lev ha ht ys hu (by clear *- lo;omega) it
 have paid:=row0_0 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct fee0 fee1
  amax ys.1 ys.2
 simp [QEmix,QErate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem gQE_1 {l j:Nat} {a H r u y t p i m:Int}
 (s:Site 1 l a H r u y t p i m) (dv:(2:Int) ∣ u)
 (lev:j<=1) (info:wdd j a r u y t p)
 :
 QErate.den*(a%2)+QErate.pen 1 a<=
 QEmix.eval (8*a+20*r-8*u) H a y u (wci 2 u) p+QErate.node 1+(QErate.i*i+QErate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite1 s
 have om:=(s.o rfl).2.2.1
 have oo:=(s.o rfl).2.2.2.2
 have cq:=qc2 hu dv
 obtain ⟨fee0,fee1,fee2,fee3,fee4,fee5,fee6⟩:=feeAux info lev ha ht ys hu (by clear *- lo;omega) it
 have paid:=row0_1 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct fee0 fee1
  (by clear *- fee2;omega) (by clear *- om;omega) (by clear *- oo;omega) amax ys.1
  ys.2
 simp [QEmix,QErate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem gQE_2 {l j:Nat} {a H r u y t p i m:Int}
 (s:Site 2 l a H r u y t p i m) (dv:(2:Int) ∣ u)
 (lev:j<=1) (info:wdd j a r u y t p)
 :
 QErate.den*(a%2)+QErate.pen 2 a<=
 QEmix.eval (8*a+20*r-8*u) H a y u (wci 2 u) p+QErate.node 2+(QErate.i*i+QErate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite2 s
 have ps:=(s.d rfl).2.1
 have cq:=qc2 hu dv
 obtain ⟨fee0,fee1,fee2,fee3,fee4,fee5,fee6⟩:=feeAux info lev ha ht ys hu (by clear *- lo;omega) it
 have paid:=row0_2 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct fee0 fee1
  (by clear *- fee2;omega) (by clear *- fee4;omega) (by clear *- fee5;omega) (by clear *- fee3;omega) (by clear *- hu ps;omega)
  amax ys.1 ys.2
 simp [QEmix,QErate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem gQE_3 {l j:Nat} {a H r u y t p i m:Int}
 (s:Site 3 l a H r u y t p i m) (dv:(2:Int) ∣ u)
 (lev:j<=1) (info:wdd j a r u y t p)
 :
 QErate.den*(a%2)+QErate.pen 3 a<=
 QEmix.eval (8*a+20*r-8*u) H a y u (wci 2 u) p+QErate.node 3+(QErate.i*i+QErate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite3 s
 have cq:=qc2 hu dv
 obtain ⟨fee0,fee1,fee2,fee3,fee4,fee5,fee6⟩:=feeAux info lev ha ht ys hu (by clear *- lo;omega) it
 have paid:=row0_3 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct fee0 fee1
  (by clear *- fee3;omega) amax ys.1 ys.2
 simp [QEmix,QErate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem gQE_4 {l j:Nat} {a H r u y t p i m:Int}
 (s:Site 4 l a H r u y t p i m) (dv:(2:Int) ∣ u)
 (lev:j<=1) (info:wdd j a r u y t p)
 :
 QErate.den*(a%2)+QErate.pen 4 a<=
 QEmix.eval (8*a+20*r-8*u) H a y u (wci 2 u) p+QErate.node 4+(QErate.i*i+QErate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite4 s
 have ps:=(s.out rfl).2.2.2.2.1
 have cq:=qc2 hu dv
 obtain ⟨fee0,fee1,fee2,fee3,fee4,fee5,fee6⟩:=feeAux info lev ha ht ys hu (by clear *- lo;omega) it
 have paid:=row0_4 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct fee0 fee1
  (by clear *- fee2;omega) (by clear *- fee3;omega) (by clear *- hu ps;omega) (by clear *- fee6;omega) amax
  ys.1 ys.2
 simp [QEmix,QErate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem checkQE {k:Nat} {l j:Nat} {a H r u y t p i m:Int}
 (s:Site k l a H r u y t p i m) (dv:(2:Int) ∣ u)
 (lev:j<=1) (info:wdd j a r u y t p)
 :
 QErate.den*(a%2)+QErate.pen k a<=
 QEmix.eval (8*a+20*r-8*u) H a y u (wci 2 u) p+QErate.node k+(QErate.i*i+QErate.m*m):=by
 have hk:=s.kind
 have cs:k=0\/k=1\/k=2\/k=3\/k=4:=by omega
 rcases cs with h|h|h|h|h <;> subst k
 ·exact gQE_0 s dv lev info
 ·exact gQE_1 s dv lev info
 ·exact gQE_2 s dv lev info
 ·exact gQE_3 s dv lev info
 ·exact gQE_4 s dv lev info
def Q1mix:Mix:=⟨10,56,0,-5,-64,92,0⟩
def Q1rate:Rate:=⟨211,109,96,35,0,8,0⟩
theorem gQ1_0 {l:Nat} {a H r u y t p i m:Int}
 (s:Site 0 l a H r u y t p i m) (dv:(1:Int) ∣ u)
 :
 Q1rate.den*(a%2)+Q1rate.pen 0 a<=
 Q1mix.eval (8*a+20*r-8*u) H a y u (wci 1 u) p+Q1rate.node 0+(Q1rate.i*i+Q1rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite0 s
 have cq:=qc1 hu
 have paid:=row1_0 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct amax ys.1
  ys.2
 simp [Q1mix,Q1rate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem gQ1_1 {l:Nat} {a H r u y t p i m:Int}
 (s:Site 1 l a H r u y t p i m) (dv:(1:Int) ∣ u)
 :
 Q1rate.den*(a%2)+Q1rate.pen 1 a<=
 Q1mix.eval (8*a+20*r-8*u) H a y u (wci 1 u) p+Q1rate.node 1+(Q1rate.i*i+Q1rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite1 s
 have ps:=(s.o rfl).2.1
 have om:=(s.o rfl).2.2.1
 have on:=(s.o rfl).2.2.2.1
 have cq:=qc1 hu
 have paid:=row1_1 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct (by clear *- hu ps;omega) (by clear *- om;omega)
  (by clear *- on;omega) amax ys.1 ys.2
 simp [Q1mix,Q1rate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem gQ1_2 {l:Nat} {a H r u y t p i m:Int}
 (s:Site 2 l a H r u y t p i m) (dv:(1:Int) ∣ u)
 (hp:1<=a)
 :
 Q1rate.den*(a%2)+Q1rate.pen 2 a<=
 Q1mix.eval (8*a+20*r-8*u) H a y u (wci 1 u) p+Q1rate.node 2+(Q1rate.i*i+Q1rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite2 s
 have ps:=(s.d rfl).2.1
 have cq:=qc1 hu
 have paid:=row1_2 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct (by clear *- hu ps;omega) hp
  amax ys.1 ys.2
 simp [Q1mix,Q1rate,Mix.eval,Rate.pen,Rate.node,cq,hp]
 clear *- paid
 omega
theorem gQ1_2z {l:Nat} {a H r u y t p i m:Int}
 (s:Site 2 l a H r u y t p i m) (dv:(1:Int) ∣ u)
 (hp : ¬1<=a)
 :
 Q1rate.den*(a%2)+Q1rate.pen 2 a<=
 Q1mix.eval (8*a+20*r-8*u) H a y u (wci 1 u) p+Q1rate.node 2+(Q1rate.i*i+Q1rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite2 s
 have ps:=(s.d rfl).2.1
 have cq:=qc1 hu
 have paid:=row1_2z (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct (by clear *- hu ps;omega) (by clear *- ha hp;omega)
  amax ys.1 ys.2
 simp [Q1mix,Q1rate,Mix.eval,Rate.pen,Rate.node,cq,hp]
 clear *- paid
 omega
theorem gQ1_3 {l:Nat} {a H r u y t p i m:Int}
 (s:Site 3 l a H r u y t p i m) (dv:(1:Int) ∣ u)
 :
 Q1rate.den*(a%2)+Q1rate.pen 3 a<=
 Q1mix.eval (8*a+20*r-8*u) H a y u (wci 1 u) p+Q1rate.node 3+(Q1rate.i*i+Q1rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite3 s
 have cq:=qc1 hu
 have paid:=row1_3 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct amax ys.1
  ys.2
 simp [Q1mix,Q1rate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem gQ1_4 {l:Nat} {a H r u y t p i m:Int}
 (s:Site 4 l a H r u y t p i m) (dv:(1:Int) ∣ u)
 :
 Q1rate.den*(a%2)+Q1rate.pen 4 a<=
 Q1mix.eval (8*a+20*r-8*u) H a y u (wci 1 u) p+Q1rate.node 4+(Q1rate.i*i+Q1rate.m*m):=by
 have ha:=s.ha
 have hu:=s.ht
 have it:=s.intt
 obtain ⟨hh,ys,yy,ht,lo,amax,ct⟩:=qSite4 s
 have ps:=(s.out rfl).2.2.2.2.1
 have op:=(s.out rfl).2.2.2.2.2.1
 have cq:=qc1 hu
 have paid:=row1_4 (a:=a) (H:=H) (D:=8*a+20*r-8*u) (r:=r) (u:=u) (y:=y) (z:=a+y+r-2*u) (t:=t) (p:=p) (i:=i) (m:=m)
  ha hh rfl lo hu
  (Int.emod_eq_zero_of_dvd dv) it rfl ht s.nn
  s.mn yy ct (by clear *- hu ps;omega) (by clear *- hu op;omega)
  amax ys.1 ys.2
 simp [Q1mix,Q1rate,Mix.eval,Rate.pen,Rate.node,cq]
 clear *- paid
 omega
theorem checkQ1 {k:Nat} {l:Nat} {a H r u y t p i m:Int}
 (s:Site k l a H r u y t p i m) (dv:(1:Int) ∣ u)
 :
 Q1rate.den*(a%2)+Q1rate.pen k a<=
 Q1mix.eval (8*a+20*r-8*u) H a y u (wci 1 u) p+Q1rate.node k+(Q1rate.i*i+Q1rate.m*m):=by
 have hk:=s.kind
 have cs:k=0\/k=1\/k=2\/k=3\/k=4:=by omega
 rcases cs with h|h|h|h|h <;> subst k
 ·exact gQ1_0 s dv
 ·exact gQ1_1 s dv
 ·by_cases hp:1<=a
  ·exact gQ1_2 s dv hp
  exact gQ1_2z s dv hp
 ·exact gQ1_3 s dv
 ·exact gQ1_4 s dv
private theorem feeChoice {x t b p:Int} (hp:wfi x t b<=p) :
 (if (min b (t+min x 0)+1)/2-1>=0 then 0 else (min b (t+min x 0)+1)/2-1)-x<=p:=by
 unfold wfi at hp
 rw [min_def 0] at hp
 exact hp
private theorem priceFloor {x t b p:Int} (hb:0<=b) (ht:0<=t) (hw : -1<=p)
 (hp:wfi x t b<=p):2*p>=-x-t-2:=by
 unfold wfi at hp
 omega
private theorem atLevel {l j:ℕ} {u:Int} {P:Prop}
 (f:8<=u->l=j->P):(8>u\/(j:ℤ)>l\/(j:ℤ)<l)\/P:=by
 rcases lt_or_ge u 8 with h|h
 ·exact Or.inl (Or.inl h)
 rcases lt_trichotomy l j with x|x|x
 ·exact Or.inl (Or.inr (Or.inl (Int.ofNat_lt.mpr x)))
 ·exact Or.inr (f h x)
 ·exact Or.inl (Or.inr (Or.inr (Int.ofNat_lt.mpr x)))
private theorem slopeChoice {k:ℕ} {a H D r u y:Int}
 (sl:wmb k a H r u y) (hd:D=8*a+20*r-8*u) :
 (8>u\/a>=4*(2*u-r-y)\/a-H-y>=2*(2*u-r-y)\/D+12*y>=4*a)\/
 (let j:=min a (-a-4*r-2+(if k=4 then 0 else ufX k))-1
  4*j<=D+12*y/\(1>j\/D+12*y>=8)):=by
 subst D
 rcases lt_or_ge u 8 with h|h
 ·exact Or.inl (Or.inl h)
 rcases lt_or_ge a (4*(2*u-r-y)) with g|g
 ·rcases lt_or_ge (a-H-y) (2*(2*u-r-y)) with e|e
  ·rcases lt_or_ge (8*a+20*r-8*u+12*y) (4*a) with v|v
   ·obtain ⟨c,d⟩:=sl h g e v
    exact Or.inr ⟨c,or_iff_not_imp_left.mpr (fun n => d (le_of_not_gt n))⟩
   ·exact Or.inl (Or.inr (Or.inr (Or.inr v)))
  ·exact Or.inl (Or.inr (Or.inr (Or.inl e)))
 ·exact Or.inl (Or.inr (Or.inl g))
private theorem hardChoice {u D d:Int} {L X0 Z0:Prop}
 (p:8<=u->D=d->(L\/X0)\/Z0) :
 (L\/(8>u\/d>D\/d<D)\/X0)\/Z0:=by
 rcases lt_or_ge u 8 with h|h
 ·exact Or.inl (Or.inr (Or.inl (Or.inl h)))
 rcases lt_trichotomy D d with e|e|e
 ·exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl e))))
 ·rcases p h e with (g|g)|g
  ·exact Or.inl (Or.inl g)
  ·exact Or.inl (Or.inr (Or.inr g))
  ·exact Or.inr g
 ·exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr e))))
private structure TapeFacts (l a H D r u y z t p i m b R T:ℤ):Prop where
 haz:((1>l)\/(0=(z%2)))
 hb01:(((0>=u)\/(1<l))\/((2*p)>=(((-z)-t)-2)))
 hb2:(((8>u)\/((2>l)\/(2<l)))\/((4*p)>=(((-z)-(3*t))-4)))
 hb3:(((8>u)\/((3>l)\/(3<l)))\/((8*p)>=(((-z)-(7*t))-8)))
 hbound:((0>=u)\/(b>=0))
 hda:(0=(D%4))
 hes:(((0>=u)\/(2>l)\/(0<=(z+t)))\/(0=((z+t)%4)))
 het:(((0>=u)\/(0<=(z+t)))\/(0=((z+t)%2)))
 hez:(((0>=u)\/(0<=z))\/(0=(z%2)))
 hfs:(((0>=u)\/((1>l)\/(1<l))\/(0<=z))\/((((min (b-1) t)-z)-t)<=p))
 hfs0:(((0>=u)\/((1>l)\/(1<l))\/(0<=z))\/(p>=(((-z)-t)-1)))
 hft:(((8>u)\/((2>l)\/(2<l)))\/(((if (((((min b (t+(min R 0)))+1)/2)-1)>=0) then 0 else ((((min b (t+(min R 0)))+1)/2)-1))-R)<=p))
 hfu:(((8>u)\/((3>l)\/(3<l)))\/(((if (((((min b (t+(min T 0)))+1)/2)-1)>=0) then 0 else ((((min b (t+(min T 0)))+1)/2)-1))-T)<=p))
 hfz:(((0>=u)\/((0>l)\/(0<l)))\/(((if (((((min b (t+(min z 0)))+1)/2)-1)>=0) then 0 else ((((min b (t+(min z 0)))+1)/2)-1))-z)<=p))
 hfz0:(((0>=u)\/((0>l)\/(0<l)))\/((p>=(-z))\/((2*p)>=(((-z)-t)-2))\/((2*p)>=((-2*z)-2))))
 hlc:(((2>l)\/((8>u)\/(a>=(4*(((2*u)-r)-y)))\/(((a-H)-y)>=(2*(((2*u)-r)-y)))\/((D+(12*y))>=(4*a))))\/((4*((b-1)-t))<=(D+(12*y))))
 hpa:((((0>l)\/(0<l))\/((0>(z%2))\/(0<(z%2))))\/(p>=0))
 hparA:(((0>(D%8))\/(0<(D%8)))\/((0>(z%2))\/(0<(z%2)))\/((a%2)=y))
 hparC:(((0>(D%8))\/(0<(D%8)))\/(0=l)\/((a%2)=y))
 hparE:(((4>(D%8))\/(4<(D%8)))\/(0=l)\/(((a%2)<y)\/((a%2)>y)))
 hpe:(((4>l)\/(4<l))\/(0=p))
 hpf:((((0>(z%2))\/(0<(z%2)))\/((0>(t%2))\/(0<(t%2)))\/((0>((z+t)%4))\/(0<((z+t)%4)))\/(2<l))\/(p>=0))
 hps:((((1>l)\/(1<l))\/((0>(t%2))\/(0<(t%2))))\/(p>=0))
 hpu:((((3>l)\/(3<l))\/((0>((z+(3*t))%8))\/(0<((z+(3*t))%8))))\/(p>=0))
 hrz:((3>l)\/(0=((z+t)%4)))
 hst3:((3>l)\/((8>u)\/(a>=(4*(((2*u)-r)-y)))\/(((a-H)-y)>=(2*(((2*u)-r)-y)))\/((D+(12*y))>=(4*a)))\/(8<=(D+(12*y)))\/(3>b)\/(3>t)\/(3>(t+R)))
 hst4:((4>l)\/((8>u)\/(a>=(4*(((2*u)-r)-y)))\/(((a-H)-y)>=(2*(((2*u)-r)-y)))\/((D+(12*y))>=(4*a)))\/(8<=(D+(12*y)))\/(3>b)\/(3>t)\/(3>(t+T)))
 hsz:((2>l)\/(0=(t%2)))
 htt:(t>=0)
 huz:((4>l)\/(0=((z+(3*t))%8)))
 hweak:(p>=-1)
 hyy:((y>=0)/\(y<=1))
private theorem tapeFacts {k:ℕ} {l:ℕ} {a H D r u y z t p i m b R T:ℤ}
 (s:Site k l a H r u y t p i m) (info:wdd l a r u y t p) (cap:l<=4)
 (hd:D=8*a+20*r-8*u) (hz:z=a+y+r-2*u) (hb:b=ufA a r u y t)
 (hr:R=wd1 z t) (hT:T=wpj z t)
 (lo:-12<=D) (hy:0<=y/\y<=1) (hm:-1<=H):
 TapeFacts l a H D r u y z t p i m b R T:=by
 have ha:=s.ha
 have ht:=s.ht
 have eq:=s.intt
 have ht0:0<=t:=by clear *- ha hm eq hy;omega
 have tu (hu:0<u):uiu a r u y t:=readyAux (H:=H) ha ht0 hy hu hd lo
 have bn (hu:0<u):0<=b:=hb.symm ▸ (tu hu).2.2.1
 have fl:wtr l z t p:=hz.symm ▸ s.fl cap
 obtain ⟨_,fa,az,fs,sz,fr,rz,fu,uz,pe⟩:=fl
 have weak:-1<=p:=by clear *- fa fs fr fu pe cap;omega
 have law (hu:0<u):zSX l z t b p:=by
  rw[hz,hb]
  exact info.law (tu hu)
 have deep (hu:8<=u):jlZ l a H r u y t p:=s.wj0 cap hu
 have zfee (hu:0<u) (hl:l=0):wfi z t b<=p:=(law hu).first hl
 have sfee (hu:0<u) (hl:l=1) (hn:z<0):min (b-1) t-z-t<=p:=(law hu).second hl hn
 have tfee (hu:8<=u) (hl:l=2):wfi R t b<=p:=by
  rw[hr,hz,hb]
  exact (deep hu).two hl
 have ufee (hu:8<=u) (hl:l=3):wfi T t b<=p:=by
  rw[hT,hz,hb]
  exact (deep hu).three hl
 unfold wpj at hT
 unfold wd1 at hT hr
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear *- az;omega
 ·by_cases hl:l<=1
  ·have h:=(feeAux info hl ha ht0 hy ht (by omega) eq).2.1
   clear *- h hz;omega
  omega
 ·apply atLevel (j:=2)
  intro hu hl
  have p:=priceFloor (bn (by omega)) ht0 weak (tfee hu hl)
  clear *- p hr hT
  omega
 ·apply atLevel (j:=3)
  intro hu hl
  have p:=priceFloor (bn (by omega)) ht0 weak (ufee hu hl)
  clear *- p hr hT
  omega
 ·clear *- bn;omega
 ·clear *- hd;omega
 ·by_cases hu:0<u
  ·by_cases hl:2<=l
   ·have h:=((law hu).shifted hl).1;have par:=(law hu).parity.2;unfold wd1 at h;clear *- h par;omega
   omega
  omega
 ·by_cases hu:0<u
  ·have h:=(law hu).parity.2;clear *- h;omega
  omega
 ·by_cases hu:0<u
  ·have h:=(law hu).parity.1;clear *- h;omega
  omega
 ·clear *- sfee;omega
 ·clear *- sfee bn ht0;omega
 ·exact atLevel (j:=2) (fun hu hl => feeChoice (tfee hu hl))
 ·exact atLevel (j:=3) (fun hu hl => feeChoice (ufee hu hl))
 ·by_cases hu:0<u
  ·rcases Nat.eq_zero_or_pos l with h|h
   ·exact Or.inr (feeChoice (zfee hu h))
   ·exact Or.inl (Or.inr (Or.inr (Int.ofNat_lt.mpr h)))
  exact Or.inl (Or.inl (le_of_not_gt hu))
 ·by_cases hu:0<u
  ·by_cases hl:l=0
   ·have h:=zfee hu hl
    have ge:=bn (by omega)
    unfold wfi at h
    clear *- h ge ht0 weak hl hr hT
    omega
   omega
  omega
 ·by_cases hu:8<=u
  ·have h:=(deep hu).cap
   clear *- h hd hz hb hr hT;omega
  omega
 ·clear *- fa;omega
 ·clear *- hd hz hy;omega
 ·clear *- hd hz hy az;omega
 ·clear *- hd hz hy az;omega
 ·clear *- pe;omega
 ·clear *- fa fs fr;omega
 ·clear *- fs;omega
 ·clear *- fu az sz rz;omega
 ·clear *- az sz rz;omega
 ·by_cases hu:8<=u
  ·have h:=(deep hu).stop3
   unfold wd1 at h
   clear *- h hd hz hb hr hT;by_contra hneg;apply h <;>omega
  omega
 ·by_cases hu:8<=u
  ·have h:=(deep hu).stop
   unfold wpj wd1 at h
   clear *- h hd hz hb hr hT;by_contra hneg;apply h <;>omega
  omega
 ·clear *- sz;omega
 ·exact ht0
 ·clear *- az sz rz uz;omega
 ·exact weak
 ·exact hy
private structure Rows0 (l a H D r u y z t p i m b R T:ℤ):Prop where
 hlo:(D>=-12)
 hmh:(H>=-1)
 hpol:(((0=u)/\(a<=(D+13)))\/((u>0)/\((a<=D)\/((4*a)<=((D+(4*H))+16)))))
 hsimp:(a<=((D+H)+14))
 hslope:(((8>u)\/(a>=(4*(((2*u)-r)-y)))\/(((a-H)-y)>=(2*(((2*u)-r)-y)))\/((D+(12*y))>=(4*a)))\/(((4*((min a ((((-a)-(4*r))-2)+0))-1))<=(D+(12*y)))/\((1>((min a ((((-a)-(4*r))-2)+0))-1))\/((D+(12*y))>=8))))
private theorem siteRows0 {l:ℕ} {a H D r u y z t p i m b R T:ℤ}
 (s:Site 0 l a H r u y t p i m) (cap:l<=4) (sl:wmb 0 a H r u y)
 (hd:D=8*a+20*r-8*u) (hz:z=a+y+r-2*u) (hb:b=ufA a r u y t)
 (hr:R=wd1 z t) (hT:T=wpj z t):
 Rows0 l a H D r u y z t p i m b R T:=by
 have ha:=s.ha
 have ht:=s.ht
 have mh:=s.low (by decide)
 obtain ⟨lo,pol⟩:=s.z rfl
 refine ⟨?_,?_,?_,?_,?_⟩
 ·clear *- hd lo;omega
 ·exact mh
 ·clear *- hd pol;omega
 ·clear *- hd mh lo pol;omega
 ·simpa [ufX] using slopeChoice sl hd
private structure Rows1 (l a H D r u y z t p i m b R T:ℤ):Prop where
 hct:(((4*a)<=((D+(4*H))+12))\/(((a+(16*u))+(3*H))<=(D+11))\/(((3*a)+(32*u))<=(D+15)))
 hfr:(((-4>D)\/(-4<D))\/(((((0>u)\/(0<u))\/((7>a)\/(7<a)))\/(H>=5))/\((((4>u)\/(4<u))\/((1>a)\/(1<a)))\/(H>=1))))
 hhmore:(((4>l)\/((8>u)\/((-8>D)\/(-8<D)))\/(0<=(t+T)))\/(0=((t+T)%4)))
 hhodd:(((3>l)\/((8>u)\/((-8>D)\/(-8<D)))\/(0<=(t+R)))\/(0=((t+R)%4)))
 hhstand:(((1>l)\/((8>u)\/((-8>D)\/(-8<D)))\/(2>a)\/(3>t)\/(3>(t+z)))\/((a<=1)\/(True/\(m>=1))))
 hhthird:((((3>l)\/(3<l))\/((8>u)\/((-8>D)\/(-8<D)))\/(-2<T)\/(2>t))\/((if ((t+T)>=0) then (-T) else (((t-T)/2)-1))<=p))
 hhtip:(((2>l)\/((8>u)\/((-8>D)\/(-8<D)))\/(5>a)\/((3*a)<((2*t)+3))\/(-5<z))\/((a<=1)\/(True/\(m>=1))))
 hlo:(D>=-8)
 hmh:(H>=-1)
 hoff1:((u>0)\/(((a+3)+(4*r))>=1)\/((a+(3*H))<=(D+8)))
 hpay:(((2>a)\/(1>H)\/(4>u))\/(i>=1))
 hpol:(((0=u)/\(a<=(D+11)))\/((u>0)/\((a<=D)\/((4*a)<=((D+(4*H))+12)))))
 hpos:(((-8>D)\/(-8<D))\/((u>0)/\((a+1)<=H)))
 hslope:(((8>u)\/(a>=(4*(((2*u)-r)-y)))\/(((a-H)-y)>=(2*(((2*u)-r)-y)))\/((D+(12*y))>=(4*a)))\/(((4*((min a ((((-a)-(4*r))-2)+1))-1))<=(D+(12*y)))/\((1>((min a ((((-a)-(4*r))-2)+1))-1))\/((D+(12*y))>=8))))
private theorem siteRows1 {l:ℕ} {a H D r u y z t p i m b R T:ℤ}
 (s:Site 1 l a H r u y t p i m) (cap:l<=4) (sl:wmb 1 a H r u y)
 (hd:D=8*a+20*r-8*u) (hz:z=a+y+r-2*u) (hb:b=ufA a r u y t)
 (hr:R=wd1 z t) (hT:T=wpj z t):
 Rows1 l a H D r u y z t p i m b R T:=by
 have ha:=s.ha
 have ht:=s.ht
 have mh:=s.low (by decide)
 obtain ⟨lo,pol,pos,fr,_⟩:=s.o rfl
 have hard (hu:8<=u) (d:D=-8):Hard l a z t p (a<=1\/(1=1/\1<=m)):=by
  rw[hz]
  exact s.hard cap hu (Or.inl ⟨rfl,hd.symm.trans d⟩)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·obtain ⟨θ,γ,w,B⟩:=s.node63 (by decide)
  have hy:=s.node (by decide)
  have hy1:y<=1:=by split at hy<;>omega
  have wr:=B.middle_wronskian_contact
  have eq:=B.wronskian_order
  have ct:=B.unique_minimum_contact (a+3+y+4*r-8*u)
  simp [u91,ufX,uhx] at wr ct
  by_cases h:a-4*w<=a+3+y+4*r-8*u
  ·left;omega
  by_cases g:1+H-2*w<=a+3+y+4*r-8*u
  ·right;left;omega
  have hct:=(B.unique_minimum_contact (a+3+y+4*r-8*u)
   (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  simp [ufX] at hct
  right;right;omega
 ·clear *- hd fr;omega
 ·apply hardChoice
  intro hu d
  have h:=(hard hu d).more
  unfold wpj wd1 at h
  clear *- h hr hT;unfold wpj wd1 at hT;unfold wd1 at hr;omega
 ·apply hardChoice
  intro hu d
  have h:=(hard hu d).odd
  unfold wd1 at h
  clear *- h hr hT;unfold wpj wd1 at hT;unfold wd1 at hr;omega
 ·apply hardChoice
  intro hu d
  have h:=(hard hu d).stand
  simp only[true_and,eq_self] at h ⊢
  clear *- h hr hT;unfold wpj wd1 at hT;unfold wd1 at hr;omega
 ·apply hardChoice
  intro hu d
  have h:=(hard hu d).third
  unfold wpj wd1 at h
  clear *- h hr hT;unfold wpj wd1 at hT;unfold wd1 at hr;omega
 ·apply hardChoice
  intro hu d
  have h:=(hard hu d).tip
  simp only[true_and,eq_self] at h ⊢
  clear *- h hr hT;unfold wpj wd1 at hT;unfold wd1 at hr;omega
 ·clear *- hd lo;omega
 ·exact mh
 ·by_cases hu:0<u
  ·exact Or.inl hu
  obtain ⟨θ,γ,w,B⟩:=s.node63 (by decide)
  have hy:=s.node (by decide)
  rw[if_neg hu] at hy
  have wr:=B.middle_wronskian_contact
  have eq:=B.wronskian_order
  simp [uhx] at wr
  by_cases g:1+H-2*w<=a+3+y+4*r-8*u
  ·right;right;omega
  by_cases h:a-4*w<a+3+y+4*r-8*u
  ·have c:=(B.unique_minimum_contact (a-4*w) (Or.inl ⟨rfl,by omega,h⟩)).1
   simp [ufX] at c
   omega
  have c:=(B.unique_minimum_contact (a+3+y+4*r-8*u)
   (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  simp [ufX] at c
  omega
 ·have h:=s.one rfl;clear *- h;omega
 ·clear *- hd pol;omega
 ·clear *- hd pos;omega
 ·simpa [ufX] using slopeChoice sl hd
private structure Rows2 (l a H D r u y z t p i m b R T:ℤ):Prop where
 hct:((0>=u)\/(((4*a)<=((D+(4*H))+-4))\/(((a+(16*u))+(3*H))<=(D+3))\/(((3*a)+(32*u))<=(D+5))))
 hhhigher:(((4>l)\/((8>u)\/((0>D)\/(0<D)))\/(2>a)\/(3>t)\/(3>(t+T)))\/((a<=1)\/(False/\(m>=1))))
 hhodd:(((3>l)\/((8>u)\/((0>D)\/(0<D)))\/(0<=(t+R)))\/(0=((t+R)%4)))
 hhplus:(((3>l)\/((8>u)\/((0>D)\/(0<D)))\/(2>a)\/(3>t)\/(3>(t+R)))\/((a<=1)\/(False/\(m>=1))))
 hhsec:((((2>l)\/(2<l))\/((8>u)\/((0>D)\/(0<D)))\/(-2<R)\/(2>t))\/(((-R)/2)<=p))
 hhstand:(((1>l)\/((8>u)\/((0>D)\/(0<D)))\/(2>a)\/(3>t)\/(3>(t+z)))\/((a<=1)\/(False/\(m>=1))))
 hhthird:((((3>l)\/(3<l))\/((8>u)\/((0>D)\/(0<D)))\/(-2<T)\/(2>t))\/((if ((t+T)>=0) then (-T) else (((t-T)/2)-1))<=p))
 hhtip:(((2>l)\/((8>u)\/((0>D)\/(0<D)))\/(5>a)\/((3*a)<((2*t)+3))\/(-5<z))\/((a<=1)\/(False/\(m>=1))))
 hlo:(D>=0)
 hmh:(H>=0)
 hpay:(((1>a)\/(1>H)\/(8>u))\/(i>=1))
 hpol:(((0=u)/\(a<=(D+0)))\/((u>0)/\((a<=D)\/((4*a)<=((D+(4*H))+-4)))))
 hslope:(((8>u)\/(a>=(4*(((2*u)-r)-y)))\/(((a-H)-y)>=(2*(((2*u)-r)-y)))\/((D+(12*y))>=(4*a)))\/(((4*((min a ((((-a)-(4*r))-2)+3))-1))<=(D+(12*y)))/\((1>((min a ((((-a)-(4*r))-2)+3))-1))\/((D+(12*y))>=8))))
private theorem siteRows2 {l:ℕ} {a H D r u y z t p i m b R T:ℤ}
 (s:Site 2 l a H r u y t p i m) (cap:l<=4) (sl:wmb 2 a H r u y)
 (hd:D=8*a+20*r-8*u) (hz:z=a+y+r-2*u) (hb:b=ufA a r u y t)
 (hr:R=wd1 z t) (hT:T=wpj z t):
 Rows2 l a H D r u y z t p i m b R T:=by
 have ha:=s.ha
 have ht:=s.ht
 have mh:=s.mid (by decide)
 obtain ⟨lo,pol,pos,_⟩:=s.d rfl
 have hard (hu:8<=u) (d:D=0):Hard l a z t p (a<=1\/(2=1/\1<=m)):=by
  rw[hz]
  exact s.hard cap hu (Or.inr ⟨rfl,hd.symm.trans d⟩)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·have h:=s.uv5 (by decide);simp only[uhx,ufX] at h;clear *- h hd;omega
 ·apply hardChoice
  intro hu d
  have h:=(hard hu d).higher
  unfold wpj wd1 at h
  simp only[show ¬(2:ℕ)=1 by decide,false_and,or_false] at h ⊢
  clear *- h hr hT;unfold wpj wd1 at hT;unfold wd1 at hr;omega
 ·apply hardChoice
  intro hu d
  have h:=(hard hu d).odd
  unfold wd1 at h
  clear *- h hr hT;unfold wpj wd1 at hT;unfold wd1 at hr;omega
 ·apply hardChoice
  intro hu d
  have h:=(hard hu d).plus
  unfold wd1 at h
  simp only[show ¬(2:ℕ)=1 by decide,false_and,or_false] at h ⊢
  clear *- h hr hT;unfold wpj wd1 at hT;unfold wd1 at hr;omega
 ·apply hardChoice
  intro hu d
  have h:=(hard hu d).second
  unfold wd1 at h
  clear *- h hr hT;unfold wpj wd1 at hT;unfold wd1 at hr;omega
 ·apply hardChoice
  intro hu d
  have h:=(hard hu d).stand
  simp only[show ¬(2:ℕ)=1 by decide,false_and,or_false] at h ⊢
  clear *- h hr hT;unfold wpj wd1 at hT;unfold wd1 at hr;omega
 ·apply hardChoice
  intro hu d
  have h:=(hard hu d).third
  unfold wpj wd1 at h
  clear *- h hr hT;unfold wpj wd1 at hT;unfold wd1 at hr;omega
 ·apply hardChoice
  intro hu d
  have h:=(hard hu d).tip
  simp only[show ¬(2:ℕ)=1 by decide,false_and,or_false] at h ⊢
  clear *- h hr hT;unfold wpj wd1 at hT;unfold wd1 at hr;omega
 ·clear *- hd lo;omega
 ·exact mh
 ·have h:=s.two rfl;clear *- h;omega
 ·clear *- hd pol;omega
 ·simpa [ufX] using slopeChoice sl hd
private structure Rows3 (l a H D r u y z t p i m b R T:ℤ):Prop where
 heq:(1=a)
 hfr:((((4>u)\/(4<u))\/((16>D)\/(16<D)))\/((0>H)\/(0<H)))
 hlo:(D>=16)
 hmh:(H>=0)
private theorem siteRows3 {l:ℕ} {a H D r u y z t p i m b R T:ℤ}
 (s:Site 3 l a H r u y t p i m) (cap:l<=4) (sl:wmb 3 a H r u y)
 (hd:D=8*a+20*r-8*u) (hz:z=a+y+r-2*u) (hb:b=ufA a r u y t)
 (hr:R=wd1 z t) (hT:T=wpj z t):
 Rows3 l a H D r u y z t p i m b R T:=by
 have ha:=s.ha
 have ht:=s.ht
 have mh:=s.mid (by decide)
 obtain ⟨lo,eq,fr⟩:=s.tri rfl
 refine ⟨?_,?_,?_,?_⟩
 ·clear *- hd eq;omega
 ·clear *- hd fr;omega
 ·clear *- hd lo;omega
 ·exact mh
private structure Rows4 (l a H D r u y z t p i m b R T:ℤ):Prop where
 hboost:((((4>u)\/(4<u))\/((4>a)\/(4<a))\/((0>r)\/(0<r))\/((4>H)\/(4<H))\/(2<l))\/((p>=3)/\((2>l)\/(2<l))))
 hct:(((4*a)<=((D+(4*H))-(4*y)))\/(((a+(16*u))+(3*H))<=(D+(3*y)))\/(((3*a)+(32*u))<=(D+(5*y))))
 hext:(((0>D)\/(0<D))\/((a<H)\/(a>H))\/(8>u)\/(3>a)\/(2>l))
 hext2:(((0>D)\/(0<D))\/((a<H)\/(a>H))\/((32>u)\/(32<u))\/((2>a)\/(2<a))\/(3>l))
 hfr2:((((4>u)\/(4<u))\/((4>a)\/(4<a))\/((0>r)\/(0<r)))\/((6>H)\/(6<H)))
 hlo:(D>=0)
 hmh:(H>=0)
 hoff:((((0>u)\/(0<u))\/(0<=r))\/(((-3*r)<=a)\/((0=y)/\((-20*r)<=((7*a)-(3*H))))\/((1=y)/\((-11*r)<=(4*a)))))
 hpn:((((0>u)\/(0<u))\/((1>(a%2))\/(1<(a%2))))\/(D>=1))
 hpol:((a<=(D+(3*y)))\/((4*a)<=(D+(4*H))))
 hpos:(((0>=u)\/((0>D)\/(0<D)))\/((a<=H)/\(((1>(a%2))\/(1<(a%2)))\/((r<=-2)/\((8*u)<=(3*a))))))
 hslope:(((8>u)\/(a>=(4*(((2*u)-r)-y)))\/(((a-H)-y)>=(2*(((2*u)-r)-y)))\/((D+(12*y))>=(4*a)))\/(((4*((min a ((((-a)-(4*r))-2)+0))-1))<=(D+(12*y)))/\((1>((min a ((((-a)-(4*r))-2)+0))-1))\/((D+(12*y))>=8))))
 hy0:(y>=0)
 hy1:(y<=1)
 hhy:((0>=u)\/(0=y))
private theorem siteRows4 {l:ℕ} {a H D r u y z t p i m b R T:ℤ}
 (s:Site 4 l a H r u y t p i m) (cap:l<=4) (sl:wmb 4 a H r u y)
 (hd:D=8*a+20*r-8*u) (hz:z=a+y+r-2*u) (hb:b=ufA a r u y t)
 (hr:R=wd1 z t) (hT:T=wpj z t):
 Rows4 l a H D r u y z t p i m b R T:=by
 have ha:=s.ha
 have ht:=s.ht
 have mh:=s.mid (by decide)
 obtain ⟨⟨y0,y1⟩,hy,lo,pn,pol,pos,_,_,fr2⟩:=s.out rfl
 obtain ⟨_,_,_,ext,ext2,_⟩:=s.extra rfl
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·have h:=s.boost rfl;clear *- h;omega
 ·have h:=s.uuO;clear *- h hd;omega
 ·clear *- ext hd cap;by_contra hneg;apply ext <;>omega
 ·clear *- ext2 hd cap;by_contra hneg;apply ext2 <;>omega
 ·clear *- hd fr2;omega
 ·clear *- hd lo;omega
 ·exact mh
 ·have h:=(s.ext62 rfl).2;unfold BetaExteriorPoleClass at h;clear *- h;omega
 ·clear *- hd pn;omega
 ·clear *- hd pol;omega
 ·clear *- hd pos;omega
 ·simpa [ufX] using slopeChoice sl hd
 ·exact y0
 ·exact y1
 ·clear *- hd hy;omega
private theorem qc8 {u:Int} (hu:0<=u) (dv:(8:Int)∣u):wci 8 u=u-u%16:=by
 unfold wci ucQ
 repeat (first | split | omega)
private theorem qc16 {u:Int} (hu:0<=u) (dv:(16:Int)∣u):wci 16 u=u-u%32:=by
 unfold wci ucQ
 repeat (first | split | omega)
section
open ProximityPrize.SubmissionBinaryLower.ReceiptTree
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000
private theorem remBound {h u:Int} (hh:0 < h) (dv:h ∣ u):u % (2*h)<=h:=by
 obtain ⟨q,rfl⟩:=dv
 rw [mul_comm 2,Int.mul_emod_mul_of_pos _ _ hh]
 exact (Int.mul_le_mul_of_nonneg_left (show q%2<=1 by omega) hh.le).trans (mul_one h).le
private theorem mulFloor {h u:Int} (hh:0 < h) (hu:0<=u):u % (2*h)<=u:=by
 have hp:0<=2*h:=by omega
 have g:=mul_nonneg hp (Int.ediv_nonneg hu hp)
 rw [Int.emod_def]
 omega
private theorem lowerMul {h u:Int} (hh:0 < h) (hu:0<=u) (dv:h ∣ u):0=u\/u>=h:=by
 obtain ⟨q,rfl⟩:=dv
 rcases eq_or_lt_of_le hu with z|p
 ·exact Or.inl z
 have q1:1<=q:=by
  by_contra g
  exact (not_le_of_gt p) (mul_nonpos_of_nonneg_of_nonpos hh.le (by omega))
 exact Or.inr ((mul_one h).symm.le.trans (Int.mul_le_mul_of_nonneg_left q1 hh.le))
private theorem penBound {a e:Int} (ha:0<=a):(if 1<=a then e else 0)<=max 0 e*a:=by
 split
 ·exact (le_max_right 0 e).trans ((mul_one _).symm.le.trans
   (Int.mul_le_mul_of_nonneg_left ‹1<=a› (le_max_left 0 e)))
 ·exact mul_nonneg (le_max_left 0 e) ha
private theorem capPrice {l a H D r u y z t p i m b R T:Int}
 (L:TapeFacts l a H D r u y z t p i m b R T) (hl:l<=2) :
 u<=7\/4*p>=-z-3*t-4:=by
 have h:=L.hb01
 have g:=L.hb2
 have w:=L.hweak
 have f:=L.htt
 clear *- h g w f hl
 omega
private theorem feeBound {l a H D r u y z t p i m b R T h:Int}
 (L:TapeFacts l a H D r u y z t p i m b R T)
 (ha:a>=0) (hd:D=8*a+20*r-8*u) (hz:z=a+y+r-2*u)
 (low : -12<=D) (ru:0=u\/u>=h) (hh:8<=h) :
 (l<=2->4*p>=-z-3*t-4)/\(l<=3->8*p>=-z-7*t-8):=by
 have h3:=L.hb3
 have ht:=L.htt
 have hy:=L.hyy.1
 have hw:=L.hweak
 have h4:l<=2->4*p>=-z-3*t-4:=by
  intro hl
  have g:=capPrice L hl
  clear *- ha hd hz low ru hh ht hy hw g
  omega
 refine ⟨h4,?_⟩
 intro hl
 by_cases g:l<=2
 ·have g4:=h4 g
  clear *- ht g4 hw
  omega
 clear *- ha hd hz low ru hh ht hy hw h3 g hl
 omega
private theorem weakBound {l a H D r u y z t p i m b R T:Int}
 (L:TapeFacts l a H D r u y z t p i m b R T)
 (ha:a>=0) (hd:D=8*a+20*r-8*u) (hz:z=a+y+r-2*u)
 (low : -12<=D) (dv:4∣u) (hl:l<=2):4*p>=-z-3*t-4-10:=by
 have ht:=L.htt
 have hy:=L.hyy.1
 have hw:=L.hweak
 have g:=capPrice L hl
 clear *- ha hd hz low dv ht hy hw g
 omega
private theorem pay0 (M:Mix) (w:Rate) (h ν lo hi:Int) (ok:Accepted0 M w h ν lo hi)
 {l a H D r u y z t p i m b R T:Int}
 (L:TapeFacts l a H D r u y z t p i m b R T) (F:Rows0 l a H D r u y z t p i m b R T)
 (hd:D=8*a+20*r-8*u) (hz:z=a+y+r-2*u) (he:2*t=a+H+y)
 (dv:h∣u) (hb:b=(min (((3*a)+1)/ 2) (min (((((4*a)+(3*y))+(4*r))+1)/ 2) (((t+(4*u))- y)- (max 0 (-z)))))) (hr:R=(z+t)/2) (hs:T=(R+t)/2)
 (ha:a>=0) (hu:u>=0) (hn:i>=0) (hm:m>=0) (hh:0<h)
 (klo:l>=lo) (hup:l<=hi) (r0:0=u\/u>=h) (rem:u%(2*h)<=h)
 (hY:(0=u/\0=y)\/(u>=h/\1=y))
 : w.den*(a%2)+w.pen 0 a<=
  M.eval D H a y u (u-u%(2*h)) p+w.node 0+(w.i*i+w.m*m)+(if 0<=3 then ν*y else 0):=by
 apply Int.le_of_not_gt
 intro bad
 have pen:w.pen 0 a=0:=by simp [Rate.pen]
 rw [pen] at bad
 have low : -12<=D:=by have l0:=F.hlo;clear *- l0;omega
 have extra_yu:((h*y)<=u):=by
  rcases hY with ⟨_,g⟩|⟨v,g⟩ <;> rw [<- g];· rw [mul_zero];exact hu
  rw [mul_one];exact v
 have extra_weak4:(hi<=2/\h=4)->((4*p)>=((((-z)- (3*t))- 4)- 10)):=by
  rintro ⟨g,rfl⟩;exact weakBound L ha hd hz low dv (hup.trans g)
 have extra_za:((a% 2)<=a):=by
  clear *- ha;omega
 have extra_lift:((4*a)<=(((4*D)+(4*H))+56)):=by
  have b0:=F.hpol;have b1:=F.hmh;have b2:=F.hlo;clear *- b0 b1 b2;omega
 have extra_T4:(3<=lo)->((2*T)=(R+t)):=by
  have g:=L.hrz;have j:=L.hsz;clear *- g j klo hr hs;omega
 have extra_T2:(3<=lo)->((2*R)=(z+t)):=by
  have g:=L.hrz;clear *- g klo hr;omega
 have extra_d8:((D% 8)<=4):=by
  have g:=L.hda;clear *- g;omega
 have extra_rz:(3<=lo)->(0=((z+t)% 4)):=by
  have g:=L.hrz;clear *- g klo;omega
 have extra_sz:(2<=lo)->(0=(t% 2)):=by
  have g:=L.hsz;clear *- g klo;omega
 have extra_az:(1<=lo)->(0=(z% 2)):=by
  have g:=L.haz;clear *- g klo;omega
 have extra_fee4:(hi<=2/\8<=h)->((4*p)>=(((-z)- (3*t))- 4)):=by
  intro g;exact (feeBound L ha hd hz low r0 g.2).1 (hup.trans g.1)
 have extra_fee8:(hi<=3/\8<=h)->((8*p)>=(((-z)- (7*t))- 8)):=by
  intro g;exact (feeBound L ha hd hz low r0 g.2).2 (hup.trans g.1)
 have extra_price:(hi<=2)->((u<=7)\/((4*p)>=(((-z)- (3*t))- 4))):=by
  intro g;exact capPrice L (hup.trans g)
 obtain ⟨cs,x,ok⟩:=ok
 exact ProximityPrize.SubmissionBinaryLower.ReceiptTree.close _ _ 48 _ _ _ _ ok rfl _
  (subEq (l:=l) (e:=w.e) (i:=i) (m:=m) (p:=p) hd hz he dv hb hr hs)
  ⟨(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),
   (Int.emod_nonneg _ (by decide)),(Int.emod_nonneg _ (Int.ne_of_gt (show 0<2*h by omega))),bad,extra_yu,(guardROk extra_weak4),
   extra_za,(mulFloor hh hu),L.hyy.2,L.hyy.1,L.hweak,
   L.htt,L.hda,F.hsimp,F.hmh,F.hlo,
   rem,hm,hn,ha,(Int.emod_lt_of_pos _ (by decide)),
   (Int.emod_nonneg _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.ediv_nonneg ha (by decide)),
   (Int.emod_lt_of_pos _ (by decide)),extra_lift,hup,hu,klo,
   (min_le_left _ _),(min_le_right _ _),(min_le_left _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),
   (min_le_left _ _),(min_le_right _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(guardROk extra_T4),
   (guardROk extra_T2),(le_max_right _ _),(le_max_left _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),
   (min_le_left _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(min_le_left _ _),extra_d8,
   (guardROk extra_rz),(guardROk extra_sz),(guardROk extra_az),(min_le_right _ _),(min_le_left _ _),
   (min_le_right _ _),(min_le_left _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(min_le_right _ _),
   (min_le_left _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(guardROk extra_fee4),(min_le_right _ _),
   (min_le_right _ _),(guardROk extra_fee8),(min_le_right _ _),trivial⟩
  ⟨hY,F.hpol,L.haz,L.hb01,L.hes,
   (guardPOk extra_price),L.hparE,L.hsz,L.hez,L.hpe,
   L.hpf,L.hpu,L.hpa,L.hps,L.hb3,
   L.hfu,L.hlc,L.hparC,L.huz,(min_choice _ _),
   (min_choice _ _),(max_choice _ _),(testLo _ _ _),(min_choice _ _),(min_choice _ _),
   (testLo _ _ _),(min_choice _ _),(min_choice _ _),L.hfs,L.hft,
   L.hfz,(min_choice _ _),(testLo _ _ _),(min_choice _ _),(min_choice _ _),
   F.hslope,(min_choice _ _),trivial⟩
private theorem pay1 (M:Mix) (w:Rate) (h ν lo hi:Int) (ok:Accepted1 M w h ν lo hi)
 {l a H D r u y z t p i m b R T:Int}
 (L:TapeFacts l a H D r u y z t p i m b R T) (F:Rows1 l a H D r u y z t p i m b R T)
 (hd:D=8*a+20*r-8*u) (hz:z=a+y+r-2*u) (he:2*t=a+H+y)
 (dv:h∣u) (hb:b=(min (((3*a)+1)/ 2) (min (((((4*a)+(3*y))+(4*r))+1)/ 2) (((t+(4*u))- y)- (max 0 (-z)))))) (hr:R=(z+t)/2) (hs:T=(R+t)/2)
 (ha:a>=0) (hu:u>=0) (hn:i>=0) (hm:m>=0) (hh:0<h)
 (klo:l>=lo) (hup:l<=hi) (r0:0=u\/u>=h) (rem:u%(2*h)<=h)
 (hY:(0=u/\0=y)\/(u>=h/\1=y))
 : w.den*(a%2)+w.pen 1 a<=
  M.eval D H a y u (u-u%(2*h)) p+w.node 1+(w.i*i+w.m*m)+(if 1<=3 then ν*y else 0):=by
 apply Int.le_of_not_gt
 intro bad
 have pen:w.pen 1 a=0:=by simp [Rate.pen]
 rw [pen] at bad
 have low : -12<=D:=by have l0:=F.hlo;clear *- l0;omega
 have extra_lift:((4*a)<=(((4*D)+(4*H))+48)):=by
  have b0:=F.hpol;have b1:=F.hmh;have b2:=F.hlo;clear *- b0 b1 b2;omega
 have extra_yu:((h*y)<=u):=by
  rcases hY with ⟨_,g⟩|⟨v,g⟩ <;> rw [<- g];· rw [mul_zero];exact hu
  rw [mul_one];exact v
 have extra_za:((a% 2)<=a):=by
  clear *- ha;omega
 have extra_T4:(3<=lo)->((2*T)=(R+t)):=by
  have g:=L.hrz;have j:=L.hsz;clear *- g j klo hr hs;omega
 have extra_T2:(3<=lo)->((2*R)=(z+t)):=by
  have g:=L.hrz;clear *- g klo hr;omega
 have extra_pt:(a<=((D+H)+12)):=by
  have b0:=F.hpol;have b1:=F.hmh;have b2:=F.hlo;have b3:=L.hyy;clear *- b0 b1 b2 b3;omega
 have extra_d8:((D% 8)<=4):=by
  have g:=L.hda;clear *- g;omega
 have extra_rz:(3<=lo)->(0=((z+t)% 4)):=by
  have g:=L.hrz;clear *- g klo;omega
 have extra_sz:(2<=lo)->(0=(t% 2)):=by
  have g:=L.hsz;clear *- g klo;omega
 have extra_az:(1<=lo)->(0=(z% 2)):=by
  have g:=L.haz;clear *- g klo;omega
 have extra_fee4:(hi<=2/\8<=h)->((4*p)>=(((-z)- (3*t))- 4)):=by
  intro g;exact (feeBound L ha hd hz low r0 g.2).1 (hup.trans g.1)
 have extra_uz:(4<=lo)->(0=((z+(3*t))% 8)):=by
  have g:=L.huz;clear *- g klo;omega
 have extra_fee8:(hi<=3/\8<=h)->((8*p)>=(((-z)- (7*t))- 8)):=by
  intro g;exact (feeBound L ha hd hz low r0 g.2).2 (hup.trans g.1)
 have extra_price:(hi<=2)->((u<=7)\/((4*p)>=(((-z)- (3*t))- 4))):=by
  intro g;exact capPrice L (hup.trans g)
 obtain ⟨cs,x,ok⟩:=ok
 exact ProximityPrize.SubmissionBinaryLower.ReceiptTree.close _ _ 48 _ _ _ _ ok rfl _
  (subEq (l:=l) (e:=w.e) (i:=i) (m:=m) (p:=p) hd hz he dv hb hr hs)
  ⟨(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(min_le_left _ _),
   (min_le_right _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),
   (Int.emod_nonneg _ (by decide)),(Int.emod_nonneg _ (Int.ne_of_gt (show 0<2*h by omega))),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),bad,
   extra_lift,extra_yu,extra_za,(mulFloor hh hu),L.hyy.2,
   L.hyy.1,L.hweak,L.htt,L.hda,F.hmh,
   F.hlo,rem,hup,hm,hn,
   ha,(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),
   (Int.emod_nonneg _ (by decide)),(min_le_left _ _),(min_le_right _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),
   (min_le_right _ _),(min_le_left _ _),(min_le_right _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),
   (min_le_right _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_nonneg _ (by decide)),
   (Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(le_max_right _ _),(le_max_left _ _),(Int.emod_lt_of_pos _ (by decide)),
   (Int.emod_nonneg _ (by decide)),(min_le_right _ _),(min_le_left _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),
   (min_le_left _ _),(Int.ediv_nonneg ha (by decide)),klo,hu,(Int.emod_lt_of_pos _ (by decide)),
   (Int.emod_nonneg _ (by decide)),(guardROk extra_T4),(guardROk extra_T2),extra_pt,extra_d8,
   (guardROk extra_rz),(guardROk extra_sz),(guardROk extra_az),(min_le_right _ _),(min_le_left _ _),
   (min_le_right _ _),(min_le_left _ _),(guardROk extra_fee4),rem,(min_le_right _ _),
   (min_le_right _ _),(Int.emod_lt_of_pos _ (by decide)),(guardROk extra_uz),(guardROk extra_fee8),trivial⟩
  ⟨hY,F.hct,F.hpay,F.hpos,L.haz,
   L.hb01,L.hbound,L.hes,L.het,L.hez,
   L.hft,L.hpf,(guardPOk extra_price),(testLo _ _ _),(min_choice _ _),
   (min_choice _ _),L.hsz,F.hfr,F.hhmore,F.hhstand,
   F.hhthird,F.hhtip,F.hpol,L.hb2,L.hb3,
   L.hfs,L.hfu,L.hfz,L.hlc,L.hparE,
   L.hpe,L.huz,(min_choice _ _),(min_choice _ _),(max_choice _ _),
   (testLo _ _ _),(min_choice _ _),(testLo _ _ _),(min_choice _ _),(min_choice _ _),
   (testLo _ _ _),(min_choice _ _),(min_choice _ _),F.hoff1,F.hhodd,
   L.hst3,L.hfs0,L.hfz0,F.hslope,(min_choice _ _),
   L.hst4,trivial⟩
private theorem pay2 (M:Mix) (w:Rate) (h ν lo hi:Int) (ok:Accepted2 M w h ν lo hi)
 {l a H D r u y z t p i m b R T:Int}
 (L:TapeFacts l a H D r u y z t p i m b R T) (F:Rows2 l a H D r u y z t p i m b R T)
 (hd:D=8*a+20*r-8*u) (hz:z=a+y+r-2*u) (he:2*t=a+H+y)
 (dv:h∣u) (hb:b=(min (((3*a)+1)/ 2) (min (((((4*a)+(3*y))+(4*r))+1)/ 2) (((t+(4*u))- y)- (max 0 (-z)))))) (hr:R=(z+t)/2) (hs:T=(R+t)/2)
 (ha:a>=0) (hu:u>=0) (hn:i>=0) (hm:m>=0) (hh:0<h)
 (klo:l>=lo) (hup:l<=hi) (r0:0=u\/u>=h) (rem:u%(2*h)<=h)
 (hY:(0=u/\0=y)\/(u>=h/\1=y))
 : w.den*(a%2)+w.pen 2 a<=
  M.eval D H a y u (u-u%(2*h)) p+w.node 2+(w.i*i+w.m*m)+(if 2<=3 then ν*y else 0):=by
 apply Int.le_of_not_gt
 intro bad
 have pen:w.pen 2 a=(if 1<=a then w.e else 0):=by simp [Rate.pen]
 rw [pen] at bad
 have low : -12<=D:=by have l0:=F.hlo;clear *- l0;omega
 have extra_lift:((4*a)<=(((4*D)+(4*H))+0)):=by
  have b0:=F.hpol;have b1:=F.hmh;have b2:=F.hlo;clear *- b0 b1 b2;omega
 have extra_yu:((h*y)<=u):=by
  rcases hY with ⟨_,g⟩|⟨v,g⟩ <;> rw [<- g];· rw [mul_zero];exact hu
  rw [mul_one];exact v
 have extra_weak4:(hi<=2/\h=4)->((4*p)>=((((-z)- (3*t))- 4)- 10)):=by
  rintro ⟨g,rfl⟩;exact weakBound L ha hd hz low dv (hup.trans g)
 have extra_p1:((if (1<=a) then w.e else 0)<=(max 0 w.e)):=by
  split <;> omega
 have extra_za:((a% 2)<=a):=by
  clear *- ha;omega
 have extra_pt:(a<=(D+H)):=by
  have b0:=F.hpol;have b1:=F.hmh;have b2:=F.hlo;have b3:=L.hyy;clear *- b0 b1 b2 b3;omega
 have extra_T4:(3<=lo)->((2*T)=(R+t)):=by
  have g:=L.hrz;have j:=L.hsz;clear *- g j klo hr hs;omega
 have extra_T2:(3<=lo)->((2*R)=(z+t)):=by
  have g:=L.hrz;clear *- g klo hr;omega
 have extra_d8:((D% 8)<=4):=by
  have g:=L.hda;clear *- g;omega
 have extra_rz:(3<=lo)->(0=((z+t)% 4)):=by
  have g:=L.hrz;clear *- g klo;omega
 have extra_sz:(2<=lo)->(0=(t% 2)):=by
  have g:=L.hsz;clear *- g klo;omega
 have extra_az:(1<=lo)->(0=(z% 2)):=by
  have g:=L.haz;clear *- g klo;omega
 have extra_fee4:(hi<=2/\8<=h)->((4*p)>=(((-z)- (3*t))- 4)):=by
  intro g;exact (feeBound L ha hd hz low r0 g.2).1 (hup.trans g.1)
 have extra_uz:(4<=lo)->(0=((z+(3*t))% 8)):=by
  have g:=L.huz;clear *- g klo;omega
 have extra_fee8:(hi<=3/\8<=h)->((8*p)>=(((-z)- (7*t))- 8)):=by
  intro g;exact (feeBound L ha hd hz low r0 g.2).2 (hup.trans g.1)
 have extra_price:(hi<=2)->((u<=7)\/((4*p)>=(((-z)- (3*t))- 4))):=by
  intro g;exact capPrice L (hup.trans g)
 obtain ⟨cs,x,ok⟩:=ok
 exact ProximityPrize.SubmissionBinaryLower.ReceiptTree.close _ _ 48 _ _ _ _ ok rfl _
  (subEq (l:=l) (e:=w.e) (i:=i) (m:=m) (p:=p) hd hz he dv hb hr hs)
  ⟨(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),
   (Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(min_le_left _ _),(min_le_right _ _),
   (Int.emod_lt_of_pos _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),
   (Int.emod_nonneg _ (Int.ne_of_gt (show 0<2*h by omega))),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),bad,extra_lift,
   extra_yu,(guardROk extra_weak4),extra_p1,extra_za,(mulFloor hh hu),
   L.hyy.2,L.hyy.1,L.hweak,L.htt,L.hda,
   F.hmh,F.hlo,rem,hup,hm,
   hn,hu,ha,(min_le_left _ _),(Int.emod_nonneg _ (by decide)),
   (le_max_right _ _),(le_max_left _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(min_le_left _ _),
   (Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(min_le_left _ _),extra_pt,(min_le_left _ _),
   (min_le_right _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(min_le_left _ _),(min_le_right _ _),
   (Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),
   (penBound ha),klo,(min_le_right _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),
   (guardROk extra_T4),(guardROk extra_T2),extra_d8,(guardROk extra_rz),(guardROk extra_sz),
   (guardROk extra_az),(min_le_right _ _),(min_le_left _ _),(min_le_right _ _),(min_le_right _ _),
   (guardROk extra_fee4),rem,(min_le_right _ _),(min_le_right _ _),(Int.emod_lt_of_pos _ (by decide)),
   (Int.emod_nonneg _ (by decide)),(Int.ediv_nonneg ha (by decide)),(guardROk extra_uz),(min_le_left _ _),(Int.emod_lt_of_pos _ (by decide)),
   (Int.emod_nonneg _ (by decide)),(guardROk extra_fee8),trivial⟩
  ⟨hY,F.hct,F.hpol,L.hb01,L.hbound,
   L.hes,L.het,L.hez,L.hft,L.hpf,
   L.hsz,(guardPOk extra_price),(testLo _ _ _),(min_choice _ _),(min_choice _ _),
   (testOne _ _),(min_choice _ _),(min_choice _ _),(max_choice _ _),F.hhplus,
   F.hhsec,F.hhstand,F.hhtip,F.hpay,L.hb2,
   L.hb3,L.hfs0,L.hfu,L.hfz,L.hparC,
   L.hpe,L.hpu,(testLo _ _ _),(testLo _ _ _),(min_choice _ _),
   (min_choice _ _),(testLo _ _ _),(min_choice _ _),(min_choice _ _),F.hhodd,
   L.hlc,L.huz,L.hfs,L.hps,(min_choice _ _),
   L.haz,F.hslope,L.hparE,(min_choice _ _),F.hhhigher,
   F.hhthird,trivial⟩
private theorem pay3 (M:Mix) (w:Rate) (h ν lo hi:Int) (ok:Accepted3 M w h ν lo hi)
 {l a H D r u y z t p i m b R T:Int}
 (L:TapeFacts l a H D r u y z t p i m b R T) (F:Rows3 l a H D r u y z t p i m b R T)
 (hd:D=8*a+20*r-8*u) (hz:z=a+y+r-2*u) (he:2*t=a+H+y)
 (dv:h∣u) (hb:b=(min (((3*a)+1)/ 2) (min (((((4*a)+(3*y))+(4*r))+1)/ 2) (((t+(4*u))- y)- (max 0 (-z)))))) (hr:R=(z+t)/2) (hs:T=(R+t)/2)
 (ha:a>=0) (hu:u>=0) (hn:i>=0) (hm:m>=0) (hh:0<h)
 (klo:l>=lo) (hup:l<=hi) (r0:0=u\/u>=h) (rem:u%(2*h)<=h)
 (hY:(0=u/\0=y)\/(u>=h/\1=y))
 : w.den*(a%2)+w.pen 3 a<=
  M.eval D H a y u (u-u%(2*h)) p+w.node 3+(w.i*i+w.m*m)+(if 3<=3 then ν*y else 0):=by
 apply Int.le_of_not_gt
 intro bad
 have pen:w.pen 3 a=0:=by simp [Rate.pen]
 rw [pen] at bad
 have low : -12<=D:=by have l0:=F.hlo;clear *- l0;omega
 have extra_yu:((h*y)<=u):=by
  rcases hY with ⟨_,g⟩|⟨v,g⟩ <;> rw [<- g];· rw [mul_zero];exact hu
  rw [mul_one];exact v
 have extra_rz:(3<=lo)->(0=((z+t)% 4)):=by
  have g:=L.hrz;clear *- g klo;omega
 have extra_sz:(2<=lo)->(0=(t% 2)):=by
  have g:=L.hsz;clear *- g klo;omega
 have extra_fee4:(hi<=2/\8<=h)->((4*p)>=(((-z)- (3*t))- 4)):=by
  intro g;exact (feeBound L ha hd hz low r0 g.2).1 (hup.trans g.1)
 have extra_fee8:(hi<=3/\8<=h)->((8*p)>=(((-z)- (7*t))- 8)):=by
  intro g;exact (feeBound L ha hd hz low r0 g.2).2 (hup.trans g.1)
 have extra_price:(hi<=2)->((u<=7)\/((4*p)>=(((-z)- (3*t))- 4))):=by
  intro g;exact capPrice L (hup.trans g)
 obtain ⟨cs,x,ok⟩:=ok
 exact ProximityPrize.SubmissionBinaryLower.ReceiptTree.close _ _ 48 _ _ _ _ ok rfl _
  (subEq (l:=l) (e:=w.e) (i:=i) (m:=m) (p:=p) hd hz he dv hb hr hs)
  ⟨(Int.emod_lt_of_pos _ (by decide)),(min_le_right _ _),(min_le_left _ _),(min_le_right _ _),(Int.emod_lt_of_pos _ (by decide)),
   (Int.emod_nonneg _ (by decide)),(min_le_left _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_nonneg _ (Int.ne_of_gt (show 0<2*h by omega))),
   (le_max_right _ _),(le_max_left _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(min_le_left _ _),
   (Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(min_le_left _ _),bad,extra_yu,
   (mulFloor hh hu),L.hyy.2,L.hyy.1,L.hweak,L.hda,
   F.hmh,F.hlo,F.heq,rem,klo,
   hm,hn,(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),
   (Int.emod_nonneg _ (by decide)),(min_le_right _ _),(min_le_left _ _),(min_le_right _ _),(Int.emod_lt_of_pos _ (by decide)),
   (Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),
   (Int.ediv_nonneg ha (by decide)),hup,hu,(guardROk extra_rz),(guardROk extra_sz),
   (guardROk extra_fee4),(guardROk extra_fee8),trivial⟩
  ⟨hY,F.hfr,L.hbound,L.hes,L.hfs,
   L.hfs0,L.hfz,L.hfz0,(guardPOk extra_price),(min_choice _ _),
   (min_choice _ _),(max_choice _ _),(min_choice _ _),(testLo _ _ _),(min_choice _ _),
   (min_choice _ _),L.hb01,L.het,L.hft,L.hsz,
   (testLo _ _ _),(min_choice _ _),(min_choice _ _),trivial⟩
private theorem pay4 (M:Mix) (w:Rate) (h ν lo hi:Int) (ok:Accepted4 M w h ν lo hi)
 {l a H D r u y z t p i m b R T:Int}
 (L:TapeFacts l a H D r u y z t p i m b R T) (F:Rows4 l a H D r u y z t p i m b R T)
 (hd:D=8*a+20*r-8*u) (hz:z=a+y+r-2*u) (he:2*t=a+H+y)
 (dv:h∣u) (hb:b=(min (((3*a)+1)/ 2) (min (((((4*a)+(3*y))+(4*r))+1)/ 2) (((t+(4*u))- y)- (max 0 (-z)))))) (hr:R=(z+t)/2) (hs:T=(R+t)/2)
 (ha:a>=0) (hu:u>=0) (hn:i>=0) (hm:m>=0) (hh:0<h)
 (klo:l>=lo) (hup:l<=hi) (r0:0=u\/u>=h) (rem:u%(2*h)<=h)
 : w.den*(a%2)+w.pen 4 a<=
  M.eval D H a y u (u-u%(2*h)) p+w.node 4+(w.i*i+w.m*m)+(if 4<=3 then ν*y else 0):=by
 apply Int.le_of_not_gt
 intro bad
 have pen:w.pen 4 a=0:=by simp [Rate.pen]
 rw [pen] at bad
 have low : -12<=D:=by have l0:=F.hlo;clear *- l0;omega
 have extra_pt:(a<=((D+H)+(3*y))):=by
  have b0:=F.hpol;have b1:=F.hmh;have b2:=F.hlo;have b3:=L.hyy;clear *- b0 b1 b2 b3;omega
 have extra_za:((a% 2)<=a):=by
  clear *- ha;omega
 have extra_T4:(3<=lo)->((2*T)=(R+t)):=by
  have g:=L.hrz;have j:=L.hsz;clear *- g j klo hr hs;omega
 have extra_T2:(3<=lo)->((2*R)=(z+t)):=by
  have g:=L.hrz;clear *- g klo hr;omega
 have extra_d8:((D% 8)<=4):=by
  have g:=L.hda;clear *- g;omega
 have extra_rz:(3<=lo)->(0=((z+t)% 4)):=by
  have g:=L.hrz;clear *- g klo;omega
 have extra_sz:(2<=lo)->(0=(t% 2)):=by
  have g:=L.hsz;clear *- g klo;omega
 have extra_az:(1<=lo)->(0=(z% 2)):=by
  have g:=L.haz;clear *- g klo;omega
 have extra_uz:(4<=lo)->(0=((z+(3*t))% 8)):=by
  have g:=L.huz;clear *- g klo;omega
 have extra_fee8:(hi<=3/\8<=h)->((8*p)>=(((-z)- (7*t))- 8)):=by
  intro g;exact (feeBound L ha hd hz low r0 g.2).2 (hup.trans g.1)
 have extra_price:(hi<=2)->((u<=7)\/((4*p)>=(((-z)- (3*t))- 4))):=by
  intro g;exact capPrice L (hup.trans g)
 obtain ⟨cs,x,ok⟩:=ok
 exact ProximityPrize.SubmissionBinaryLower.ReceiptTree.close _ _ 48 _ _ _ _ ok rfl _
  (subEq (l:=l) (e:=w.e) (i:=i) (m:=m) (p:=p) hd hz he dv hb hr hs)
  ⟨(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),
   (Int.emod_nonneg _ (by decide)),(min_le_right _ _),(min_le_left _ _),(min_le_right _ _),(min_le_left _ _),
   (Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(min_le_left _ _),(min_le_right _ _),(min_le_left _ _),
   (Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(min_le_right _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),
   (Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_nonneg _ (Int.ne_of_gt (show 0<2*h by omega))),
   (Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(le_max_right _ _),
   (le_max_left _ _),(Int.emod_lt_of_pos _ (by decide)),(Int.emod_nonneg _ (by decide)),(min_le_left _ _),(Int.emod_lt_of_pos _ (by decide)),
   (Int.emod_nonneg _ (by decide)),(min_le_right _ _),(min_le_left _ _),bad,extra_pt,
   extra_za,(mulFloor hh hu),L.hweak,L.htt,L.hda,
   F.hy1,F.hy0,F.hmh,F.hlo,rem,
   hup,klo,hm,hn,hu,
   ha,(min_le_right _ _),(min_le_left _ _),(min_le_right _ _),(guardROk extra_T4),
   (guardROk extra_T2),extra_d8,(guardROk extra_rz),(guardROk extra_sz),(guardROk extra_az),
   rem,(min_le_right _ _),(guardROk extra_uz),(min_le_right _ _),(min_le_left _ _),
   (Int.emod_lt_of_pos _ (by decide)),(guardROk extra_fee8),trivial⟩
  ⟨F.hboost,F.hct,F.hfr2,F.hoff,F.hhy,
   L.haz,L.hb01,L.hes,L.hez,L.hfs,
   L.hfs0,L.hft,L.hfz,L.hparA,L.hpf,
   L.hsz,(guardPOk extra_price),(min_choice _ _),(min_choice _ _),(max_choice _ _),
   (min_choice _ _),(testLo _ _ _),(min_choice _ _),(min_choice _ _),(testLo _ _ _),
   (min_choice _ _),(min_choice _ _),F.hext,F.hpn,F.hpol,
   F.hpos,L.hfz0,L.hpe,L.hpu,L.hb3,
   L.hlc,L.hparC,L.hparE,L.hst3,L.huz,
   r0,F.hslope,(min_choice _ _),L.hfu,(testLo _ _ _),
   (min_choice _ _),(min_choice _ _),F.hext2,trivial⟩
private theorem ofReceipt {M:Mix} {w:Rate} {h ν lo hi:Int}
 (ok:Valid M w h ν lo hi) (hh:0<h) {l:ℕ}
 (hl:lo<=(l:Int)) (hu:(l:Int)<=hi) (cap:l<=4)
 {order:Int} (dh:h∣order)
 (charge:M.e=0\/∀ u:Int,0≤u->h∣u->wci order u=u-u%(2*h)) :
 qkv M w order ν l l:=by
 intro k a H r u y t p i m s divU _ info sl
 have pos:=s.ht
 have eq:=s.intt
 have dv:h∣u:=dvd_trans dh divU
 have ru:=lowerMul hh pos dv
 have low:-12<=8*a+20*r-8*u:=by
  have K:=s.kind
  rcases (show k=0\/k=1\/k=2\/k=3\/k=4 by omega) with e|e|e|e|e
  ·exact (s.z e).1
  ·have h:=(s.o e).1;omega
  ·have h:=(s.d e).1;omega
  ·have h:=(s.tri e).1;omega
  ·have h:=(s.out e).2.2.1;omega
 have ym:0<=y/\y<=1:=by
  by_cases f:k<=3
  ·have h:=s.node f;split at h <;>omega
  exact (s.out (by have:=s.kind;omega)).1
 have mh:-1<=H:=by
  by_cases f:k<=1
  ·exact s.low f
  have h:=s.mid (by omega);omega
 have L:=tapeFacts s info cap rfl rfl rfl rfl rfl low ym mh
 have rem:=remBound hh dv
 have changeFee:M.eval (8*a+20*r-8*u) H a y u (wci order u) p=
  M.eval (8*a+20*r-8*u) H a y u (u-u%(2*h)) p:=by
  rcases charge with h0|g
  ·simp only [Mix.eval,h0,zero_mul]
  ·rw [g u pos dv]
 rw [changeFee]
 obtain ⟨v0,v1,v2,v3,v4⟩:=ok
 have K:=s.kind
 rcases (show k=0\/k=1\/k=2\/k=3\/k=4 by omega) with e|e|e|e|e <;> subst k
 ·have F:=siteRows0 s cap sl rfl rfl rfl rfl rfl
  have node:=s.node (by decide)
  exact pay0 M w h ν lo hi v0 L F rfl rfl eq dv rfl rfl rfl s.ha pos s.nn s.mn hh hl hu ru rem
   (by clear *- node ru hh;split at node <;> omega)
 ·have F:=siteRows1 s cap sl rfl rfl rfl rfl rfl
  have node:=s.node (by decide)
  exact pay1 M w h ν lo hi v1 L F rfl rfl eq dv rfl rfl rfl s.ha pos s.nn s.mn hh hl hu ru rem
   (by clear *- node ru hh;split at node <;> omega)
 ·have F:=siteRows2 s cap sl rfl rfl rfl rfl rfl
  have node:=s.node (by decide)
  exact pay2 M w h ν lo hi v2 L F rfl rfl eq dv rfl rfl rfl s.ha pos s.nn s.mn hh hl hu ru rem
   (by clear *- node ru hh;split at node <;> omega)
 ·have F:=siteRows3 s cap sl rfl rfl rfl rfl rfl
  have node:=s.node (by decide)
  exact pay3 M w h ν lo hi v3 L F rfl rfl eq dv rfl rfl rfl s.ha pos s.nn s.mn hh hl hu ru rem
   (by clear *- node ru hh;split at node <;> omega)
 ·have F:=siteRows4 s cap sl rfl rfl rfl rfl rfl
  exact pay4 M w h ν lo hi v4 L F rfl rfl eq dv rfl rfl rfl s.ha pos s.nn s.mn hh hl hu ru rem
def O4_012_strong0mix:Mix:=⟨270639,749103,-6022,161893,-996774,853896,910994⟩
def O4_012_strong0rate:Rate:=⟨6000003,3312204,3267301,315383,15177,-15,44976⟩
theorem checkO4_012_strong0 {l:ℕ}
 (hl:0<=l) (hu:l<=2):
 qkv O4_012_strong0mix O4_012_strong0rate 4 0 l l:=by
 exact ofReceipt acceptedO4_012_strong0 (by decide) (by omega) (by omega) (by omega)
  (dvd_refl _) (Or.inr (fun _ pos dv => qc4 pos dv))
def O4_012_strong1mix:Mix:=⟨271355,755521,-4338,182625,-1011781,860805,938145⟩
def O4_012_strong1rate:Rate:=⟨6000003,3327996,3282869,316877,15177,-15,44976⟩
theorem checkO4_012_strong1 {l:ℕ}
 (hl:0<=l) (hu:l<=2):
 qkv O4_012_strong1mix O4_012_strong1rate 4 0 l l:=by
 exact ofReceipt acceptedO4_012_strong1 (by decide) (by omega) (by omega) (by omega)
  (dvd_refl _) (Or.inr (fun _ pos dv => qc4 pos dv))
def D8_01234_strong0mix:Mix:=⟨63912,54742,-35708,46683,-34072,42591,59375⟩
def D8_01234_strong0rate:Rate:=⟨963206,476922,519339,105797,18513,9057,114098⟩
theorem checkD8_01234_strong0 {l:ℕ}
 (hl:0<=l) (hu:l<=4):
 qkv D8_01234_strong0mix D8_01234_strong0rate 8 0 l l:=by
 exact ofReceipt acceptedD8_01234_strong0 (by decide) (by omega) (by omega) (by omega)
  (dvd_refl _) (Or.inr (fun _ pos dv => qc8 pos dv))
def D8_01234_strong1mix:Mix:=⟨62584,48924,-31291,56472,-32588,40737,40322⟩
def D8_01234_strong1rate:Rate:=⟨935731,463186,505798,104498,18513,9057,114098⟩
theorem checkD8_01234_strong1 {l:ℕ}
 (hl:0<=l) (hu:l<=4):
 qkv D8_01234_strong1mix D8_01234_strong1rate 8 0 l l:=by
 exact ofReceipt acceptedD8_01234_strong1 (by decide) (by omega) (by omega) (by omega)
  (dvd_refl _) (Or.inr (fun _ pos dv => qc8 pos dv))
def D16_34_strong0mix:Mix:=⟨63226,43276,-30292,47749,-33013,43021,64383⟩
def D16_34_strong0rate:Rate:=⟨936839,463736,506344,104550,18513,9057,114098⟩
theorem checkD16_34_strong0 {l:ℕ}
 (hl:3<=l) (hu:l<=4):
 qkv D16_34_strong0mix D16_34_strong0rate 16 0 l l:=by
 exact ofReceipt acceptedD16_34_strong0 (by decide) (by omega) (by omega) (by omega)
  (dvd_refl _) (Or.inr (fun _ pos dv => qc16 pos dv))
def D16_34_strong1mix:Mix:=⟨63226,43276,-30292,56527,-33562,43570,64383⟩
def D16_34_strong1rate:Rate:=⟨936838,463740,506344,104550,18513,9057,114098⟩
theorem checkD16_34_strong1 {l:ℕ}
 (hl:3<=l) (hu:l<=4):
 qkv D16_34_strong1mix D16_34_strong1rate 16 0 l l:=by
 exact ofReceipt acceptedD16_34_strong1 (by decide) (by omega) (by omega) (by omega)
  (dvd_refl _) (Or.inr (fun _ pos dv => qc16 pos dv))
def D16_012_zero0mix:Mix:=⟨63660,48038,-32795,52726,-35147,0,96074⟩
def D16_012_zero0rate:Rate:=⟨949930,470285,512796,105169,18510,9057,114098⟩
theorem checkD16_012_zero0 {l:ℕ} {h:ℤ}
 (hl:0<=l) (hu:l<=2) (dh:(16:ℤ)∣h):
 qkv D16_012_zero0mix D16_012_zero0rate h 0 l l:=by
 exact ofReceipt acceptedD16_012_zero0 (by decide) (by omega) (by omega) (by omega)
  dh (Or.inl rfl)
def D16_012_zero1mix:Mix:=⟨63298,46607,-31647,67606,-34473,0,93212⟩
def D16_012_zero1rate:Rate:=⟨942661,466651,509213,104826,18510,9057,114098⟩
theorem checkD16_012_zero1 {l:ℕ} {h:ℤ}
 (hl:0<=l) (hu:l<=2) (dh:(16:ℤ)∣h):
 qkv D16_012_zero1mix D16_012_zero1rate h 0 l l:=by
 exact ofReceipt acceptedD16_012_zero1 (by decide) (by omega) (by omega) (by omega)
  dh (Or.inl rfl)
def X32_34_zero0mix:Mix:=⟨90072,40677,-83724,62161,6383,0,0⟩
def X32_34_zero0rate:Rate:=⟨1320875,657809,695495,115606,19441,4898,117776⟩
theorem checkX32_34_zero0 {l:ℕ} {h:ℤ}
 (hl:3<=l) (hu:l<=4) (dh:(32:ℤ)∣h):
 qkv X32_34_zero0mix X32_34_zero0rate h 0 l l:=by
 exact ofReceipt acceptedX32_34_zero0 (by decide) (by omega) (by omega) (by omega)
  dh (Or.inl rfl)
def X32_4_zero1mix:Mix:=⟨65292,16742,-32644,65152,654,0,0⟩
def X32_4_zero1rate:Rate:=⟨930012,462400,502857,97116,19441,4898,117773⟩
theorem checkX32_4_zero1 {l:ℕ} {h:ℤ}
 (hl:4<=l) (hu:l<=4) (dh:(32:ℤ)∣h):
 qkv X32_4_zero1mix X32_4_zero1rate h 0 l l:=by
 exact ofReceipt acceptedX32_4_zero1 (by decide) (by omega) (by omega) (by omega)
  dh (Or.inl rfl)
def X64_3_zero1mix:Mix:=⟨65275,16795,-32636,65288,-111,0,23709⟩
def X64_3_zero1rate:Rate:=⟨929853,462321,502778,97109,19441,4898,117773⟩
theorem checkX64_3_zero1 {l:ℕ} {h:ℤ}
 (hl:3<=l) (hu:l<=3) (dh:(64:ℤ)∣h):
 qkv X64_3_zero1mix X64_3_zero1rate h 0 l l:=by
 exact ofReceipt acceptedX64_3_zero1 (by decide) (by omega) (by omega) (by omega)
  dh (Or.inl rfl)
def X32_3_node1mix:Mix:=⟨65292,16742,-32644,16917,197,0,2⟩
def X32_3_node1rate:Rate:=⟨930012,462400,502857,97116,19441,4898,117776⟩
theorem checkX32_3_node1 {l:ℕ} {h:ℤ}
 (hl:3<=l) (hu:l<=3) (dh:(32:ℤ)∣h):
 qkv X32_3_node1mix X32_3_node1rate h 144972 l l:=by
 exact ofReceipt acceptedX32_3_node1 (by decide) (by omega) (by omega) (by omega)
  dh (Or.inl rfl)
end
def rowQ4Paid (t n m v E f r z:ℤ):Prop:=
 (96469926<=368*t+557*n+265*m-550*v-100*E+20*f+74*r-95*z)/\
 (f<45000->96469926<=368*t+557*n+265*m-550*v-100*E+10*f+37*r-95*z)
def rowQ1Paid (t n m v E f r z:ℤ):Prop:=
 37749088<=136*t+211*n+109*m-96*v-8*E-35*z
def rowQEPaid (t n m v E f r z:ℤ):Prop:=
 28573966<=99*t+226*n+113*m-112*v-11*z
def rowQ2Paid (t n m v E f r z:ℤ):Prop:=
 57147908<=218*t+314*n+157*m-230*v-26*E-56*z
def rowO4_012_strong0Paid (t n m v E f r z:ℤ):Prop:=
 828877429094<=2908193*t+6000003*n+3312204*m-3267301*v+15*E+30354*f+89952*r-315383*z
def rowO4_012_strong1Paid (t n m v E f r z:ℤ):Prop:=
 834312972658<=2922023*t+6000003*n+3327996*m-3282869*v+15*E+30354*f+89952*r-316877*z
def rowD8_01234_strong0Paid (t n m v E f r z:ℤ):Prop:=
 142966544752<=530330*t+963206*n+476922*m-519339*v-9057*E+18513*f+114098*r-105797*z
def rowD8_01234_strong1Paid (t n m v E f r z:ℤ):Prop:=
 139792258972<=518305*t+935731*n+463186*m-505798*v-9057*E+18513*f+114098*r-104498*z
def rowD16_34_strong0Paid (t n m v E f r z:ℤ):Prop:=
 141250255808<=518792*t+936839*n+463736*m-506344*v-9057*E+18513*f+114098*r-104550*z
def rowD16_34_strong1Paid (t n m v E f r z:ℤ):Prop:=
 141393970912<=518792*t+936838*n+463740*m-506344*v-9057*E+18513*f+114098*r-104550*z
def rowD16_012_zero0Paid (t n m v E f r z:ℤ):Prop:=
 142719851676<=524523*t+949930*n+470285*m-512796*v-9057*E+18510*f+114098*r-105169*z
def rowD16_012_zero1Paid (t n m v E f r z:ℤ):Prop:=
 141783776586<=521344*t+942661*n+466651*m-509213*v-9057*E+18510*f+114098*r-104826*z
def rowX32_34_zero0Paid (t n m v E f r z:ℤ):Prop:=
 187223541238<=677529*t+1320875*n+657809*m-695495*v-4898*E+19441*f+117776*r-115606*z
def rowX32_4_zero1Paid (t n m v E f r z:ℤ):Prop:=
 136757145540<=506434*t+930012*n+462400*m-502857*v-4898*E+19441*f+117773*r-97116*z
def rowX64_3_zero1Paid (t n m v E f r z:ℤ):Prop:=
 136922033878<=506359*t+929853*n+462321*m-502778*v-4898*E+19441*f+117773*r-97109*z
def rowX32_3_node1Paid (t n m v E f r z:ℤ):Prop:=
 136657071144<=506434*t+930012*n+462400*m-502857*v-4898*E+19441*f+117776*r-97116*z
def RouteQ (t n m v E f r z:ℤ):Prop:=
 rowQ4Paid t n m v E f r z\/
 rowQ1Paid t n m v E f r z\/
 rowQEPaid t n m v E f r z\/
 rowQ2Paid t n m v E f r z
def RouteO (t n m v E f r z:ℤ):Prop:=
 rowO4_012_strong0Paid t n m v E f r z\/
 rowO4_012_strong1Paid t n m v E f r z
def RouteD (t n m v E f r z:ℤ):Prop:=
 rowD8_01234_strong0Paid t n m v E f r z\/
 rowD8_01234_strong1Paid t n m v E f r z\/
 rowD16_34_strong0Paid t n m v E f r z\/
 rowD16_34_strong1Paid t n m v E f r z\/
 rowD16_012_zero0Paid t n m v E f r z\/
 rowD16_012_zero1Paid t n m v E f r z
def RouteX (t n m v E f r z:ℤ):Prop:=
 rowX32_34_zero0Paid t n m v E f r z\/
 rowX32_4_zero1Paid t n m v E f r z\/
 rowX64_3_zero1Paid t n m v E f r z\/
 rowX32_3_node1Paid t n m v E f r z
def Routes (t n m v E f r z:ℤ):Prop:=
 RouteQ t n m v E f r z\/RouteO t n m v E f r z\/RouteD t n m v E f r z\/RouteX t n m v E f r z
section
open ProximityPrize.SubmissionBinaryLower.FQ
private def limits:List R:=
 [.le (.v 3) (.sub (.v 0) (.k 2)),
  .le (.sub (.add (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.v 5)) (.mul 8 (.v 6))) (.sub (.mul 8 (.v 0)) (.k 24)),
  .eq (.v 4) (.v 5),
  .le (.mul 8 (.v 6)) (.v 5),
  .le (.mul 8 (.v 7)) (.add (.mul 8 (.v 6)) (.v 5)),
  .le (.k 0) (.v 6),
  .le (.v 8) (.k 0),
  .le (.v 1) (.v 0)]
private def billed (M:Mix) (w:Rate) (ν : Int):R:=
 .le (.add (.mul w.den (.v 13)) (.mul w.e (.v 14))) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul M.d (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.add (.k 262144) (.v 6))))) (.mul M.b (.v 3))) (.mul M.a (.v 1))) (.mul M.y (.v 4))) (.mul M.t (.add (.k 262144) (.v 6)))) (.mul M.e (.v 7))) (.mul M.f (.v 8))) (.sub (.add (.mul w.z (.v 10)) (.mul w.o (.v 11))) (.mul w.v (.v 12)))) (.add (.mul w.i (.v 15)) (.mul w.m (.v 16)))) (.mul ν (.v 9)))
private theorem collect {ρ : List Int} {rs:List R} (ws:List Int)
 (ok:checkB (geoList 18446744073709551616 19 18446744073709551616) 18446744073709551616 rs ws=true)
 (hlen : ρ.length=19) (hr:All ρ rs):False:=
 uAkm ρ _ _ rs ws hr hlen ok
private def aggQ4:List R:=
 .gt (.k 96469926) (.sub (.add (.add (.sub (.sub (.add (.add (.mul 368 (.v 0)) (.mul 557 (.v 10))) (.mul 265 (.v 11))) (.mul 550 (.v 12))) (.mul 100 (.v 14))) (.mul 20 (.v 17))) (.mul 74 (.v 18))) (.mul 95 (.v 13))) ::
 billed Q4mix Q4rate 0 ::
 .le (.v 15) (.mul 2 (.v 17)) :: .le (.v 16) (.mul 2 (.v 18)) :: limits
private def aggQ4One:List R:=
 .gt (.k 96469926) (.sub (.add (.add (.sub (.sub (.add (.add (.mul 368 (.v 0)) (.mul 557 (.v 10))) (.mul 265 (.v 11))) (.mul 550 (.v 12))) (.mul 100 (.v 14))) (.mul 10 (.v 17))) (.mul 37 (.v 18))) (.mul 95 (.v 13))) ::
 billed Q4mix Q4rate 0 ::
 .le (.v 15) (.v 17) :: .le (.v 16) (.v 18) :: limits
private def aggQ1:List R:=
 .gt (.k 37749088) (.sub (.sub (.sub (.add (.add (.mul 136 (.v 0)) (.mul 211 (.v 10))) (.mul 109 (.v 11))) (.mul 96 (.v 12))) (.mul 8 (.v 14))) (.mul 35 (.v 13))) ::
 billed Q1mix Q1rate 0 ::
 .le (.v 15) (.mul 2 (.v 17)) :: .le (.v 16) (.mul 2 (.v 18)) :: limits
private def aggQE:List R:=
 .gt (.k 28573966) (.sub (.sub (.add (.add (.mul 99 (.v 0)) (.mul 226 (.v 10))) (.mul 113 (.v 11))) (.mul 112 (.v 12))) (.mul 11 (.v 13))) ::
 billed QEmix QErate 0 ::
 .le (.v 15) (.mul 2 (.v 17)) :: .le (.v 16) (.mul 2 (.v 18)) :: limits
private def aggQ2:List R:=
 .gt (.k 57147908) (.sub (.sub (.sub (.add (.add (.mul 218 (.v 0)) (.mul 314 (.v 10))) (.mul 157 (.v 11))) (.mul 230 (.v 12))) (.mul 26 (.v 14))) (.mul 56 (.v 13))) ::
 billed Q2mix Q2rate 0 ::
 .le (.v 15) (.mul 2 (.v 17)) :: .le (.v 16) (.mul 2 (.v 18)) :: limits
private def aggO4_012_strong0:List R:=
 .gt (.k 828877429094) (.sub (.add (.add (.add (.sub (.add (.add (.mul 2908193 (.v 0)) (.mul 6000003 (.v 10))) (.mul 3312204 (.v 11))) (.mul 3267301 (.v 12))) (.mul 15 (.v 14))) (.mul 30354 (.v 17))) (.mul 89952 (.v 18))) (.mul 315383 (.v 13))) ::
 billed O4_012_strong0mix O4_012_strong0rate 0 ::
 .le (.v 15) (.mul 2 (.v 17)) :: .le (.v 16) (.mul 2 (.v 18)) :: .le (.add (.v 1) (.mul 4 (.v 2))) (.sub (.v 0) (.k 4)) :: limits
private def aggO4_012_strong1:List R:=
 .gt (.k 834312972658) (.sub (.add (.add (.add (.sub (.add (.add (.mul 2922023 (.v 0)) (.mul 6000003 (.v 10))) (.mul 3327996 (.v 11))) (.mul 3282869 (.v 12))) (.mul 15 (.v 14))) (.mul 30354 (.v 17))) (.mul 89952 (.v 18))) (.mul 316877 (.v 13))) ::
 billed O4_012_strong1mix O4_012_strong1rate 0 ::
 .le (.v 15) (.mul 2 (.v 17)) :: .le (.v 16) (.mul 2 (.v 18)) :: .le (.sub (.add (.add (.mul 3 (.v 1)) (.mul 8 (.v 2))) (.v 5)) (.mul 8 (.v 6))) (.sub (.mul 3 (.v 0)) (.k 8)) :: limits
private def aggD8_01234_strong0:List R:=
 .gt (.k 142966544752) (.sub (.add (.add (.sub (.sub (.add (.add (.mul 530330 (.v 0)) (.mul 963206 (.v 10))) (.mul 476922 (.v 11))) (.mul 519339 (.v 12))) (.mul 9057 (.v 14))) (.mul 18513 (.v 17))) (.mul 114098 (.v 18))) (.mul 105797 (.v 13))) ::
 billed D8_01234_strong0mix D8_01234_strong0rate 0 ::
 .le (.v 15) (.v 17) :: .le (.v 16) (.v 18) :: .le (.add (.v 1) (.mul 4 (.v 2))) (.sub (.v 0) (.k 4)) :: limits
private def aggD8_01234_strong1:List R:=
 .gt (.k 139792258972) (.sub (.add (.add (.sub (.sub (.add (.add (.mul 518305 (.v 0)) (.mul 935731 (.v 10))) (.mul 463186 (.v 11))) (.mul 505798 (.v 12))) (.mul 9057 (.v 14))) (.mul 18513 (.v 17))) (.mul 114098 (.v 18))) (.mul 104498 (.v 13))) ::
 billed D8_01234_strong1mix D8_01234_strong1rate 0 ::
 .le (.v 15) (.v 17) :: .le (.v 16) (.v 18) :: .le (.sub (.add (.add (.mul 3 (.v 1)) (.mul 8 (.v 2))) (.v 5)) (.mul 8 (.v 6))) (.sub (.mul 3 (.v 0)) (.k 8)) :: limits
private def aggD16_34_strong0:List R:=
 .gt (.k 141250255808) (.sub (.add (.add (.sub (.sub (.add (.add (.mul 518792 (.v 0)) (.mul 936839 (.v 10))) (.mul 463736 (.v 11))) (.mul 506344 (.v 12))) (.mul 9057 (.v 14))) (.mul 18513 (.v 17))) (.mul 114098 (.v 18))) (.mul 104550 (.v 13))) ::
 billed D16_34_strong0mix D16_34_strong0rate 0 ::
 .le (.v 15) (.v 17) :: .le (.v 16) (.v 18) :: .le (.add (.v 1) (.mul 4 (.v 2))) (.sub (.v 0) (.k 4)) :: limits
private def aggD16_34_strong1:List R:=
 .gt (.k 141393970912) (.sub (.add (.add (.sub (.sub (.add (.add (.mul 518792 (.v 0)) (.mul 936838 (.v 10))) (.mul 463740 (.v 11))) (.mul 506344 (.v 12))) (.mul 9057 (.v 14))) (.mul 18513 (.v 17))) (.mul 114098 (.v 18))) (.mul 104550 (.v 13))) ::
 billed D16_34_strong1mix D16_34_strong1rate 0 ::
 .le (.v 15) (.v 17) :: .le (.v 16) (.v 18) :: .le (.sub (.add (.add (.mul 3 (.v 1)) (.mul 8 (.v 2))) (.v 5)) (.mul 8 (.v 6))) (.sub (.mul 3 (.v 0)) (.k 8)) :: limits
private def aggD16_012_zero0:List R:=
 .gt (.k 142719851676) (.sub (.add (.add (.sub (.sub (.add (.add (.mul 524523 (.v 0)) (.mul 949930 (.v 10))) (.mul 470285 (.v 11))) (.mul 512796 (.v 12))) (.mul 9057 (.v 14))) (.mul 18510 (.v 17))) (.mul 114098 (.v 18))) (.mul 105169 (.v 13))) ::
 billed D16_012_zero0mix D16_012_zero0rate 0 ::
 .le (.v 15) (.v 17) :: .le (.v 16) (.v 18) :: .le (.add (.v 1) (.mul 4 (.v 2))) (.sub (.v 0) (.k 4)) :: limits
private def aggD16_012_zero1:List R:=
 .gt (.k 141783776586) (.sub (.add (.add (.sub (.sub (.add (.add (.mul 521344 (.v 0)) (.mul 942661 (.v 10))) (.mul 466651 (.v 11))) (.mul 509213 (.v 12))) (.mul 9057 (.v 14))) (.mul 18510 (.v 17))) (.mul 114098 (.v 18))) (.mul 104826 (.v 13))) ::
 billed D16_012_zero1mix D16_012_zero1rate 0 ::
 .le (.v 15) (.v 17) :: .le (.v 16) (.v 18) :: .le (.sub (.add (.add (.mul 3 (.v 1)) (.mul 8 (.v 2))) (.v 5)) (.mul 8 (.v 6))) (.sub (.mul 3 (.v 0)) (.k 8)) :: limits
private def aggX32_34_zero0:List R:=
 .gt (.k 187223541238) (.sub (.add (.add (.sub (.sub (.add (.add (.mul 677529 (.v 0)) (.mul 1320875 (.v 10))) (.mul 657809 (.v 11))) (.mul 695495 (.v 12))) (.mul 4898 (.v 14))) (.mul 19441 (.v 17))) (.mul 117776 (.v 18))) (.mul 115606 (.v 13))) ::
 billed X32_34_zero0mix X32_34_zero0rate 0 ::
 .le (.v 15) (.v 17) :: .le (.v 16) (.v 18) :: .le (.add (.v 1) (.mul 4 (.v 2))) (.sub (.v 0) (.k 4)) :: limits
private def aggX32_4_zero1:List R:=
 .gt (.k 136757145540) (.sub (.add (.add (.sub (.sub (.add (.add (.mul 506434 (.v 0)) (.mul 930012 (.v 10))) (.mul 462400 (.v 11))) (.mul 502857 (.v 12))) (.mul 4898 (.v 14))) (.mul 19441 (.v 17))) (.mul 117773 (.v 18))) (.mul 97116 (.v 13))) ::
 billed X32_4_zero1mix X32_4_zero1rate 0 ::
 .le (.v 15) (.v 17) :: .le (.v 16) (.v 18) :: .le (.sub (.add (.add (.mul 3 (.v 1)) (.mul 8 (.v 2))) (.v 5)) (.mul 8 (.v 6))) (.sub (.mul 3 (.v 0)) (.k 8)) :: limits
private def aggX64_3_zero1:List R:=
 .gt (.k 136922033878) (.sub (.add (.add (.sub (.sub (.add (.add (.mul 506359 (.v 0)) (.mul 929853 (.v 10))) (.mul 462321 (.v 11))) (.mul 502778 (.v 12))) (.mul 4898 (.v 14))) (.mul 19441 (.v 17))) (.mul 117773 (.v 18))) (.mul 97109 (.v 13))) ::
 billed X64_3_zero1mix X64_3_zero1rate 0 ::
 .le (.v 15) (.v 17) :: .le (.v 16) (.v 18) :: .le (.sub (.add (.add (.mul 3 (.v 1)) (.mul 8 (.v 2))) (.v 5)) (.mul 8 (.v 6))) (.sub (.mul 3 (.v 0)) (.k 8)) :: limits
private def aggX32_3_node1:List R:=
 .gt (.k 136657071144) (.sub (.add (.add (.sub (.sub (.add (.add (.mul 506434 (.v 0)) (.mul 930012 (.v 10))) (.mul 462400 (.v 11))) (.mul 502857 (.v 12))) (.mul 4898 (.v 14))) (.mul 19441 (.v 17))) (.mul 117776 (.v 18))) (.mul 97116 (.v 13))) ::
 billed X32_3_node1mix X32_3_node1rate 144972 ::
 .le (.v 15) (.v 17) :: .le (.v 16) (.v 18) :: .le (.sub (.add (.add (.mul 3 (.v 1)) (.mul 8 (.v 2))) (.v 5)) (.mul 8 (.v 6))) (.sub (.mul 3 (.v 0)) (.k 8)) :: .le (.mul 3 (.v 9)) (.add (.v 5) (.k 4550)) :: limits
private theorem localQ4 {j:ℕ} (lev:3<=j/\j<=4):qkv Q4mix Q4rate 4 0 j j:=by
 intro k a H r u y t p i m s dv _ info _
 simpa only[mul_zero,zero_mul,ite_self,add_zero] using checkQ4 s dv lev
private theorem globalQ4 {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (lev:3<=l/\l<=4)
 (hi:i<=2*f) (hj:j<=2*r) (single:f<45000->i<=f/\j<=r)
 (bill:Invoices 4 l l A R H Y0 U C B Yn n m v z E i j):
 rowQ4Paid t n m v E f r z:=by
 have paid:=bill Q4mix Q4rate 0 (localQ4 lev)
 constructor
 ·apply Int.le_of_not_gt
  intro bad
  exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggQ4) [1,1,10,37,155,26,(-4),5,25,0,0,5]
   (by decide +kernel) rfl ⟨bad,paid,hi,hj,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
 intro h
 obtain ⟨i1,j1⟩:=single h
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggQ4One) [1,1,10,37,155,26,(-4),5,25,0,0,5]
  (by decide +kernel) rfl ⟨bad,paid,i1,j1,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
private theorem localQ1 {j:ℕ}:qkv Q1mix Q1rate 1 0 5 j:=by
 intro k a H r u y t p i m s dv _ info _
 simpa only[mul_zero,zero_mul,ite_self,add_zero] using checkQ1 s dv
private theorem globalQ1 {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (hi:i<=2*f) (hj:j<=2*r)
 (bill:Invoices 1 5 l A R H Y0 U C B Yn n m v z E i j):
 rowQ1Paid t n m v E f r z:=by
 have paid:=bill Q1mix Q1rate 0 (localQ1)
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggQ1) [2,2,0,0,112,20,(-10),7,23,0,0,0]
  (by decide +kernel) rfl ⟨bad,paid,hi,hj,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
private theorem localQE {j:ℕ} (lev:j<=1):qkv QEmix QErate 2 0 5 j:=by
 intro k a H r u y t p i m s dv _ info _
 simpa only[mul_zero,zero_mul,ite_self,add_zero] using checkQE s dv lev info
private theorem globalQE {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (lev:l<=1)
 (hi:i<=2*f) (hj:j<=2*r)
 (bill:Invoices 2 5 l A R H Y0 U C B Yn n m v z E i j):
 rowQEPaid t n m v E f r z:=by
 have paid:=bill QEmix QErate 0 (localQE lev)
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggQE) [1,1,0,0,27,9,6,0,3,13,30,0]
  (by decide +kernel) rfl ⟨bad,paid,hi,hj,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
private theorem localQ2 {j:ℕ} (lev:2<=j):qkv Q2mix Q2rate 2 0 5 j:=by
 intro k a H r u y t p i m s dv _ info _
 simpa only[mul_zero,zero_mul,ite_self,add_zero] using checkQ2 s dv lev info
private theorem globalQ2 {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (lev:2<=l)
 (hi:i<=2*f) (hj:j<=2*r)
 (bill:Invoices 2 5 l A R H Y0 U C B Yn n m v z E i j):
 rowQ2Paid t n m v E f r z:=by
 have paid:=bill Q2mix Q2rate 0 (localQ2 lev)
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggQ2) [8,8,0,0,1104,80,(-168),55,193,0,0,0]
  (by decide +kernel) rfl ⟨bad,paid,hi,hj,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
private theorem globalO4_012_strong0 {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (alt:A+4*R<=t-4)
 (lo:0<=l) (up:l<=2)
 (hi:i<=2*f) (hj:j<=2*r)
 (bill:Invoices 4 l l A R H Y0 U C B Yn n m v z E i j):
 rowO4_012_strong0Paid t n m v E f r z:=by
 have paid:=bill O4_012_strong0mix O4_012_strong0rate 0 (checkO4_012_strong0 lo up)
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggO4_012_strong0) [3,3,45531,134928,30110,2247309,805895,485679,5,320211,476850,2732982,0]
  (by decide +kernel) rfl ⟨bad,paid,hi,hj,alt,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
private theorem globalO4_012_strong1 {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (alt:3*A+8*R+S-8*U<=3*t-8)
 (lo:0<=l) (up:l<=2)
 (hi:i<=2*f) (hj:j<=2*r)
 (bill:Invoices 4 l l A R H Y0 U C B Yn n m v z E i j):
 rowO4_012_strong1Paid t n m v E f r z:=by
 have paid:=bill O4_012_strong1mix O4_012_strong1rate 0 (checkO4_012_strong1 lo up)
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggO4_012_strong1) [24,24,364248,1079424,754825,18132504,6210590,4383000,0,2582415,264,22515480,46853]
  (by decide +kernel) rfl ⟨bad,paid,hi,hj,alt,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
private theorem globalD8_01234_strong0 {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (alt:A+4*R<=t-4)
 (lo:0<=l) (up:l<=4)
 (hi:i<=f) (hj:j<=r)
 (bill:Invoices 8 l l A R H Y0 U C B Yn n m v z E i j):
 rowD8_01234_strong0Paid t n m v E f r z:=by
 have paid:=bill D8_01234_strong0mix D8_01234_strong0rate 0 (checkD8_01234_strong0 lo up)
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggD8_01234_strong0) [24,24,444312,2738352,1428320,1313808,1248224,1120392,59,127773,2081328,1425000,0]
  (by decide +kernel) rfl ⟨bad,paid,hi,hj,alt,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
private theorem globalD8_01234_strong1 {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (alt:3*A+8*R+S-8*U<=3*t-8)
 (lo:0<=l) (up:l<=4)
 (hi:i<=f) (hj:j<=r)
 (bill:Invoices 8 l l A R H Y0 U C B Yn n m v z E i j):
 rowD8_01234_strong1Paid t n m v E f r z:=by
 have paid:=bill D8_01234_strong1mix D8_01234_strong1rate 0 (checkD8_01234_strong1 lo up)
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggD8_01234_strong1) [8,8,148104,912784,1251640,391392,16,451776,759143,40737,80,322576,0]
  (by decide +kernel) rfl ⟨bad,paid,hi,hj,alt,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
private theorem globalD16_34_strong0 {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (alt:A+4*R<=t-4)
 (lo:3<=l) (up:l<=4)
 (hi:i<=f) (hj:j<=r)
 (bill:Invoices 16 l l A R H Y0 U C B Yn n m v z E i j):
 rowD16_34_strong0Paid t n m v E f r z:=by
 have paid:=bill D16_34_strong0mix D16_34_strong0rate 0 (checkD16_34_strong0 lo up)
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggD16_34_strong0) [24,24,444312,2738352,1211680,1038624,1275088,1145976,49,129063,1698888,1545192,0]
  (by decide +kernel) rfl ⟨bad,paid,hi,hj,alt,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
private theorem globalD16_34_strong1 {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (alt:3*A+8*R+S-8*U<=3*t-8)
 (lo:3<=l) (up:l<=4)
 (hi:i<=f) (hj:j<=r)
 (bill:Invoices 16 l l A R H Y0 U C B Yn n m v z E i j):
 rowD16_34_strong1Paid t n m v E f r z:=by
 have paid:=bill D16_34_strong1mix D16_34_strong1rate 0 (checkD16_34_strong1 lo up)
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggD16_34_strong1) [4,4,74052,456392,605840,173104,10568,226108,368515,21785,56,257532,0]
  (by decide +kernel) rfl ⟨bad,paid,hi,hj,alt,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
private theorem globalD16_012_zero0 {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ} {h:ℤ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (alt:A+4*R<=t-4)
 (lo:0<=l) (up:l<=2) (dv:(16:ℤ)∣h)
 (hi:i<=f) (hj:j<=r)
 (bill:Invoices h l l A R H Y0 U C B Yn n m v z E i j):
 rowD16_012_zero0Paid t n m v E f r z:=by
 have paid:=bill D16_012_zero0mix D16_012_zero0rate 0 (checkD16_012_zero0 lo up dv)
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggD16_012_zero0) [3,3,55530,342294,163975,144114,158185,158178,7,0,367857,288222,0]
  (by decide +kernel) rfl ⟨bad,paid,hi,hj,alt,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
private theorem globalD16_012_zero1 {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ} {h:ℤ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (alt:3*A+8*R+S-8*U<=3*t-8)
 (lo:0<=l) (up:l<=2) (dv:(16:ℤ)∣h)
 (hi:i<=f) (hj:j<=r)
 (bill:Invoices h l l A R H Y0 U C B Yn n m v z E i j):
 rowD16_012_zero1Paid t n m v E f r z:=by
 have paid:=bill D16_012_zero1mix D16_012_zero1rate 0 (checkD16_012_zero1 lo up dv)
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggD16_012_zero1) [1,1,18510,114098,158235,46607,4,67606,90633,0,9,93212,0]
  (by decide +kernel) rfl ⟨bad,paid,hi,hj,alt,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
private theorem globalX32_34_zero0 {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ} {h:ℤ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (alt:A+4*R<=t-4)
 (lo:3<=l) (up:l<=4) (dv:(32:ℤ)∣h)
 (hi:i<=f) (hj:j<=r)
 (bill:Invoices h l l A R H Y0 U C B Yn n m v z E i j):
 rowX32_34_zero0Paid t n m v E f r z:=by
 have paid:=bill X32_34_zero0mix X32_34_zero0rate 0 (checkX32_34_zero0 lo up dv)
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggX32_34_zero0) [1,1,19441,117776,139540,40677,62164,62161,3,0,216905,0,0]
  (by decide +kernel) rfl ⟨bad,paid,hi,hj,alt,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
private theorem globalX32_4_zero1 {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ} {h:ℤ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (alt:3*A+8*R+S-8*U<=3*t-8)
 (lo:4<=l) (up:l<=4) (dv:(32:ℤ)∣h)
 (hi:i<=f) (hj:j<=r)
 (bill:Invoices h l l A R H Y0 U C B Yn n m v z E i j):
 rowX32_4_zero1Paid t n m v E f r z:=by
 have paid:=bill X32_4_zero1mix X32_4_zero1rate 0 (checkX32_4_zero1 lo up dv)
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggX32_4_zero1) [1,1,19441,117773,163220,16742,4,65152,98072,0,466,0,0]
  (by decide +kernel) rfl ⟨bad,paid,hi,hj,alt,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
private theorem globalX64_3_zero1 {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ} {h:ℤ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (alt:3*A+8*R+S-8*U<=3*t-8)
 (lo:3<=l) (up:l<=3) (dv:(64:ℤ)∣h)
 (hi:i<=f) (hj:j<=r)
 (bill:Invoices h l l A R H Y0 U C B Yn n m v z E i j):
 rowX64_3_zero1Paid t n m v E f r z:=by
 have paid:=bill X64_3_zero1mix X64_3_zero1rate 0 (checkX64_3_zero1 lo up dv)
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggX64_3_zero1) [1,1,19441,117773,163180,16795,3,65288,97895,0,7,23709,0]
  (by decide +kernel) rfl ⟨bad,paid,hi,hj,alt,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
private theorem globalX32_3_node1 {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {l:ℕ} {h:ℤ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t)
 (alt:3*A+8*R+S-8*U<=3*t-8)
 (nodes:3*Yn<=S+4550)
 (lo:3<=l) (up:l<=3) (dv:(32:ℤ)∣h)
 (hi:i<=f) (hj:j<=r)
 (bill:Invoices h l l A R H Y0 U C B Yn n m v z E i j):
 rowX32_3_node1Paid t n m v E f r z:=by
 have paid:=bill X32_3_node1mix X32_3_node1rate 144972 (checkX32_3_node1 lo up dv)
 apply Int.le_of_not_gt
 intro bad
 exact collect (ρ:=[t,A,R,H,Y0,S,U,C,B,Yn,n,m,v,z,E,i,j,f,r]) (rs:=aggX32_3_node1) [1,1,19441,117776,163220,48324,16742,4,16917,97983,0,211,2,0]
  (by decide +kernel) rfl ⟨bad,paid,hi,hj,alt,nodes,b.hm,b.hu,b.hy,b.he,b.hc,b.hn,b.hb,lead,trivial⟩
end
theorem selectRoute {t A R H Y0 S U C B Yn n m v z E i j f r:ℤ} {k l:ℕ}
 (b:Bounds t A R H Y0 S U C B) (lead:A<=t) (cap:l<=4)
 (nodes:k=5->3*Yn<=S+4550)
 (bill:Invoices ((2:ℕ)^k) (if 2<=k then l else 5) l A R H Y0 U C B Yn n m v z E i j)
 (mi:i<=(if k<=2 then 2 else 1)*f) (mj:j<=(if k<=2 then 2 else 1)*r)
 (single:f<45000->i<=f/\j<=r):Routes t n m v E f r z:=by
 by_cases sm:k<=2
 ·rw[if_pos sm] at mi mj
  have hi:=mi
  have hj:=mj
  rcases (show k=0\/k=1\/k=2 by omega) with e|e|e <;> subst k
  ·exact Or.inl (Or.inr (Or.inl (globalQ1 b lead hi hj bill)))
  ·by_cases sh:l<=1
   ·exact Or.inl (Or.inr (Or.inr (Or.inl (globalQE b lead (by omega) hi hj bill))))
   ·exact Or.inl (Or.inr (Or.inr (Or.inr (globalQ2 b lead (by omega) hi hj bill))))
  ·rw[if_pos (show (2:ℕ)<=2 by decide)] at bill
   by_cases lo:l<=2
   ·rcases b.alt with alt|alt
    ·exact Or.inr (Or.inl (Or.inl (globalO4_012_strong0 b lead alt (by omega) (by omega) hi hj bill)))
    ·exact Or.inr (Or.inl (Or.inr (globalO4_012_strong1 b lead alt (by omega) (by omega) hi hj bill)))
   ·exact Or.inl (Or.inl (globalQ4 b lead ⟨by omega,cap⟩ hi hj single bill))
 rw[if_neg sm,one_mul] at mi mj
 have hi:=mi
 have hj:=mj
 rw[if_pos (show 2<=k by omega)] at bill
 by_cases eight:k=3
 ·subst k
  rcases b.alt with alt|alt
  ·exact Or.inr (Or.inr (Or.inl (Or.inl (globalD8_01234_strong0 b lead alt (by omega) (by omega) hi hj bill))))
  ·exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (globalD8_01234_strong1 b lead alt (by omega) (by omega) hi hj bill)))))
 have dvd16:(16:ℤ)∣((2:ℕ)^k:ℕ):=by
  have h:(16:ℕ)∣2^k:=pow_dvd_pow 2 (show 4<=k by omega)
  exact_mod_cast h
 by_cases lo:l<=2
 ·rcases b.alt with alt|alt
  ·exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (globalD16_012_zero0 b lead alt (by omega) (by omega) dvd16 hi hj bill))))))))
  ·exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (globalD16_012_zero1 b lead alt (by omega) (by omega) dvd16 hi hj bill))))))))
 by_cases sixteen:k=4
 ·subst k
  rcases b.alt with alt|alt
  ·exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (globalD16_34_strong0 b lead alt (by omega) (by omega) hi hj bill))))))
  ·exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (globalD16_34_strong1 b lead alt (by omega) (by omega) hi hj bill)))))))
 have dvd32:(32:ℤ)∣((2:ℕ)^k:ℕ):=by
  have h:(32:ℕ)∣2^k:=pow_dvd_pow 2 (show 5<=k by omega)
  exact_mod_cast h
 rcases b.alt with alt|alt
 ·exact Or.inr (Or.inr (Or.inr (Or.inl (globalX32_34_zero0 b lead alt (by omega) (by omega) dvd32 hi hj bill))))
 by_cases deep:l=4
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (globalX32_4_zero1 b lead alt (by omega) (by omega) dvd32 hi hj bill)))))
 by_cases five:k=5
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (globalX32_3_node1 b lead alt (nodes five) (by omega) (by omega) dvd32 hi hj bill))))))
 have dvd64:(64:ℤ)∣((2:ℕ)^k:ℕ):=by
  have h:(64:ℕ)∣2^k:=pow_dvd_pow 2 (show 6<=k by omega)
  exact_mod_cast h
 exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (globalX64_3_zero1 b lead alt (by omega) (by omega) dvd64 hi hj bill))))))
end ProximityPrize.SubmissionBinaryLower.ufn.J60.Flat6477
