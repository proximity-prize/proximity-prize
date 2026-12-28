import ProximityPrize.SubmissionBinaryLower.BetaReceiptFourTilt76
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76
import ProximityPrize.SubmissionBinaryLower.TailCapture49
import ProximityPrize.SubmissionBinaryLower.BetaLocal9bStep63
import ProximityPrize.SubmissionBinaryLower.BetaTall52
import ProximityPrize.SubmissionBinaryLower.BetaLocal10Step63
import ProximityPrize.SubmissionBinaryLower.BetaSteep69
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430
import ProximityPrize.SubmissionBinaryLower.BetaFifteen62
set_option Elab.async false
set_option linter.all false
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem uDcA:affineMoments 1048575 2200 14363 2201 = ![2423301,3554174800,0,3726817063822600,6150179859573245650,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbl:affineMoments 1048575 2200 14363 14363 = ![29185782,225187664242,0,236126123823427750,2276668297445975667850,0,0,0]:=by
 apply udB 1048575 2200 14363 2201 6081 0 2200 0 2201 0 0 (by decide) _ _ uDcA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbm:affineMoments 1048575 2200 14363 14364 = ![29187982,225219262842,0,236159257323003850,2277144193900387192150,0,0,0]:=by
 rw[show (14364:ℕ)=14363+1 by decide,momentsNext,uDbl]
 decide +kernel
theorem ufc:affineMoments 1048575 2200 14363 16564 = ![31607982,261753599142,1775876300,274468245459442650,2856170915745020804700,28794725240963128150,27460818893200,1953907596300]:=by
 apply udB 1048575 2200 14363 14364 1100 1 2200 2 2198 2 (-2) (by decide) _ _ uDbm
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBev:affineMoments 1048575 2199 14359 2200 = ![2421100,3549332600,0,3721739656378700,6139009563196665650,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeU:affineMoments 1048575 2199 14359 14360 = ![29167020,224992180280,0,235921144261980620,2274209503352159561330,0,0,0]:=by
 apply udB 1048575 2199 14359 2200 6080 0 2199 0 2200 0 0 (by decide) _ _ uBev
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeb:affineMoments 1048575 2199 14359 16558 = ![31584820,261482826780,1773456300,274184320371223320,2852377567349676773780,28747118244901283150,27415417275400,1950358263700]:=by
 apply udB 1048575 2199 14359 14360 1099 1 2198 2 2198 2 (-2) (by decide) _ _ uBeU
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2199 14359 16559 = ![31584820,261482826780,1773456300,274184320371223320,2852377567349676773780,28747118244901283150,27415417275400,1950358263700]:=by
 rw[show (16559:ℕ)=16558+1 by decide,momentsNext,uBeb]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1545,10972762084,145,89,428156,15883433155,(if q=1 then 26854098087 else 45767575590),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4900 23163 24860321599 404862400 q (373670220*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5C:rankKerD 4900 2200=42756063750∧localMoment 4900 2200=173578118333550:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5A:rankKerD 4899 2199=42721273750∧localMoment 4899 2199=173392301788950:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5B:rankKerD 4900 2199=42740409950∧localMoment 4900 2199=173497902642750:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5Z:rankKerD 5300 2200=50766543950∧localMoment 5300 2200=219390562186750:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5Y:rankKerD 5298 2199=50705902549∧localMoment 5298 2199=219042479541752:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA53:rankKerD 5823 2200=62302491976∧localMoment 5823 2200=290637235371998:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA52:rankKerD 5821 2199=62232581969∧localMoment 5821 2199=290205603001070:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6D:rankKerD 6100 2200=68899984350∧localMoment 6100 2200=333971065893150:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6C:rankKerD 6097 2199=68800537547∧localMoment 6097 2199=333327133406358:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2∧exceptional f i
private theorem ue9 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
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
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ud2 (Fin n) 2200 16563 T H (fun _=> 400)):ℤ) -
   Fintype.card (ud7 (Fin n) 2200 16563 T H (fun _=> 400) (fun _=> 2)) ≤
   n*(2080000*((T:ℤ)+1)+18753586200*H):=by
 have single:
   (∑ i:Fin 400,(((ugH 2200 16563 T H i.val).card:ℤ)-(ugN 2200 16563 T H 2 i.val).card)) ≤
    2080000*((T:ℤ)+1)+18753586200*H:=by
  have hsum:(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(16563+5*(i:ℤ)+1)*H)) =
    2080000*((T:ℤ)+1)+18753586200*H:=by
   have hsplit:(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(16563+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)*(2*(i:ℤ)+16563+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤16563+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2200:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2200 16563 T H (fun _=> 400)):ℤ) =
   (n:ℤ)*(∑ i:Fin 400,((ugH 2200 16563 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2200 16563 T H (fun _=> 400) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 400,((ugN 2200 16563 T H 2 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(4900*A+923*(regular f).card+1200*(three f).card+400*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4900+(if i∈regular f then 923 else 0)+(if i∈three f then 1200 else 0)+(if i∈excTwo f then 400 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 923 else 0)+(if i∈excTwo f then 400 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (18344178591:ℤ)-1846*(n₀+n₁)+554*n₃-1046*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2200:ℤ)*(T+1)-q*(localMoment m 2200) -
  ((rankKerD (m-k) 2199:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2199))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=373577820*q
 (W+1)*((T+1)*31607982-q*261753599142-h*1775876300) -
  (T+1)*274468245459442650+q*2856170915745020804700+h*28794725240963128150 -
  tau*((T+1)*1775876300-q*27460818893200-h*1953907596300)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=373577820*q
 (W-WF+2)*((T-H+1)*31584820-q*261482826780-h*1773456300) -
  (T-H+1)*274184320371223320+q*2852377567349676773780+h*28747118244901283150 -
  tau*((T-H+1)*1773456300-q*27415417275400-h*1950358263700)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=373577820*q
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
 1048575*(14363+2200)+2200*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(14363+2200-5)+2199*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294648*1000000)
  (row:294169*1000000≤1000000*t+2418879*n₀+1209322*n₁-1118652*n₃-76475*tau+30003*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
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
   linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugr (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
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
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(4900*1476820+923*nr+1200*n₃+400*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(4900*1476820+923*nr+1200*n₃+400*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*4900 else 0) +
    (if i∈regular f then 2*923 else 0) +
    (if i∈three f then 2*1200 else 0) +
    (if i∈excTwo f then 2*400 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476820:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476820≤a)=>
  (by omega:2*(4900*1476820+923*r+1200*t+400*e)-1 <
   a*(2*4900)+r*(2*923)+t*(2*1200)+e*(2*400)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (4900+r+t+e) k 2200≤l+2*r):
  (2*4900:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2200*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf≤5667430) (h2:ne+3*nt≤282503)
  (h3:w+2*923*nr≤2*(4900*1476820+923*nr+1200*nt+400*ne)-1+2200*(wf-1048574)):
  w≤24860321599:=by
 have hw:wf-1048574≤4618856:=by omega
 have ha:w+2*923*nr+1≤2*(4900*1476820+923*nr+1200*nt+400*ne)+2200*(wf-1048574):=by
  have hn:1≤2*(4900*1476820+923*nr+1200*nt+400*ne):=by
   exact Nat.succ_le_of_lt (Nat.mul_pos (by decide) (by positivity))
  have h:=Nat.add_le_add_right h3 1
  rw[add_right_comm _ (2200*(wf-1048574)) 1,Nat.sub_add_cancel hn] at h
  exact h
 linarith only[hw,ha,h2]
private theorem ufw {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5667430) (charge:(excTwo f).card+3*(three f).card≤282503)
  (wt:ubm Q wY+2*923*(regular f).card≤weight f+2200*(f.WF-(wY-1))):
  ubm Q wY≤24860321599:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476820:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤282503)
  (wt:ubm Q wY+2*923*(regular f).card≤weight f+2200*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2200≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 1846 else 0))
  (gapHi:G_val f.WF f.k Az<81301):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4900:ℤ)*((Az.card:ℤ)-(A:ℤ))≤404862400:=by
 classical
 have site (i:I):
   (9800:ℤ)+(if i∈three f then (2400:ℤ) else 0)+(if i∈excTwo f then (800:ℤ) else 0)+2200*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 923 else 0) (if i∈three f then 1200 else 0)
   (if i∈excTwo f then 400 else 0)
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
 have wI:(ubm Q wY:ℤ)+1846*((regular f).card:ℤ) ≤
   2*(4900*1476820+923*((regular f).card:ℤ)+1200*((three f).card:ℤ)+400*((excTwo f).card:ℤ))-1+2200*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(4900*1476820+923*(regular f).card+1200*(three f).card+400*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(4900*1476820+923*r+1200*t+400*e))) _ _ _
  have hW:(weight f:ℤ)=2*(4900*1476820+923*((regular f).card:ℤ)+1200*((three f).card:ℤ)+400*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476820:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤81300:=by omega
 have hEC:((excTwo f).card:ℤ)≤282503:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(4900:ℤ)*((Az.card:ℤ)-(1476820:ℕ))≤(404862400:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 4900 0 +
   (count f.k 1:ℤ)*localCost q T H 4900 1 +
   (exceptionalCount f:ℤ)*localCost q T H 5300 2 +
   ((regular f).card:ℤ)*localCost q T H 5823 2 +
   (count f.k 3:ℤ)*localCost q T H 6100 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 4900 0 else 0) +
   (if i∈s1 then localCost q T H 4900 1 else 0) +
   (if i∈s2e then localCost q T H 5300 2 else 0) +
   (if i∈s2r then localCost q T H 5823 2 else 0) +
   (if i∈s3 then localCost q T H 6100 3 else 0):=by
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
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=5823∧missDepth f i=923:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=400:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 2 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤9050:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 ∧
  (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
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
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤373577820*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf≤5667430):
  wf≤2*(4900*1476820+923*r+1200*t+400*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(14363+2200)+h*2200≤373577820*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(14363+2200-5)+h*2199≤373577820*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤9050):
  q*(2200+2*pd)≤373577820*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤9050):
  q*(2199+2*(pd-k))≤373577820*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤373577820*q+2200*H):d≤373670220*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n→ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.Tests (a j) s v J T)) =
  n*Fintype.card (ubo.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=373577820*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤282503:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476820:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(14363+2200)+2200*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1476820:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(14363+2200-5)+2199*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(14363+2200)+h*2200≤T+1:=ugw hq height hseed
 have cr:q*(14363+2200-5)+h*2199≤T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2200 q T 14363 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 2200 q T 14363 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2200 q T 14363 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2199 q (T-H) 14359 d.natDegree h):ℤ) ≤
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
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2200 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2199 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2200+2*primaryDepth f i)≤T+1:=ugp hq hd
  have r2:q*(2199+2*(primaryDepth f i-f.k i))≤T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2200 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2199 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2199 q (T-H) 14359 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 5823 2200 923 14363)*((T:ℤ)+2200*H+1) +
    (exceptionalCount f:ℤ)*(2080000*((T:ℤ)+1)+18753586200*H)) <
   rectangleDimension 1048575 (weight f) 2200 q T 14363 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 5823 2200 923 14363 (T+2200*H)):ℤ) =
   (feeRows 5823 2200 923 14363:ℤ)*((T:ℤ)+2200*H+1):=by
  rw[ubo.card_tests 5823 2200 923 14363 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2200 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 5823 2200 923 14363 (T+2200*H)) +
    Fintype.card (ud2 (Fin (excTwo f).card) 2200 16563 T H (fun _=> 400)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2199 q (T-H) 14359 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2200 q T 14363 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2199 q (T-H))) +
    Fintype.card (ud7 (Fin (excTwo f).card) 2200 16563 T H (fun _=> 400) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2200 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2200 923 14363 (T+2200*H))) +
    Fintype.card (ud2 (Fin (excTwo f).card) 2200 16563 T H (fun _=> 400)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2199 q (T-mixed q f.F) 14359 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2200 q T 14363 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2199 q (T-H))) +
    Fintype.card (ud7 (Fin (excTwo f).card) 2200 16563 T H (fun _=> 400) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2200 923 14363 (T+2200*H))) =
    (regular f).card*Fintype.card (ubo.Tests 5823 2200 923 14363 (T+2200*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2199 q (T-mixed q f.F) 14359 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2199 q (T-H) 14359 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(923:ℕ)=923:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧923=missDepth f i)∨(∃ j,e j=i∧400=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uti
  (J:=14363) (JB:=16563) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 923 f.k (primaryDepth f) (missDepth f)
  (fun _=> 923) (fun _=> 400) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤373670220*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤282503:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY≤24860321599:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4900:ℤ)*((Az z).card-(A:ℤ))≤404862400:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 4900 23163 (373670220*q) 24860321599 404862400
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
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
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r}
private theorem nLinear : Ndom=linear (algebraMap BF64 Fld) row21:=by
 have t:=tower_eq (φ:=C) 21 le_rfl (Polynomial.X:Fld[X])
 rw[tower_row,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private theorem nCoeff (j:ℕ) (b:j≤20) : Ndom.coeff (2^j)≠0:=by
 rw[nLinear,uek]
 apply (_root_.map_ne_zero (algebraMap BF64 Fld)).mpr
 interval_cases j <;> decide +kernel
private theorem frobSupport (p:Fld[X]) (j n:ℕ) (nd:¬ 2^j∣n) :
 (p^(2^j)).coeff n=0:=by
 rw[←map_iterateFrobenius_expand 2 p j,coeff_map,coeff_expand (by positivity),if_neg nd,map_zero]
private theorem resPower (j i:ℕ) (h:2^i%(2^(j+3):ℕ)=2^(j+2)) : 2^i=(2:ℕ)^(j+2):=by
 by_cases hi : (j + 3 ≤ i)
 ·have hd:(2:ℕ)^(j+3)∣2^i:=pow_dvd_pow _ hi
  rw[Nat.mod_eq_zero_of_dvd hd] at h
  exact False.elim ((ne_of_gt (by positivity : 0 < (2:ℕ)^(j+2))) h.symm)
 have lt:(2:ℕ)^i<2^(j+3):=Nat.pow_lt_pow_right (by decide) (by omega)
 simpa only [Nat.mod_eq_of_lt lt] using h

theorem source_residue_bound {D:ubN} {S:ubh D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data) :
  8*data.e.natDegree+4*F.order≤data.source.natDegree:=by
 let j : ℕ := F.j
 let k : ℕ := 2^(j+3)
 let b : ℕ := 2^(j+2)
 let m : ℕ := k*F.e0.natDegree
 have hk:0<k:=by dsimp[k];positivity
 have hb:b<k:=by dsimp[b,k];exact Nat.pow_lt_pow_right (by decide) (by omega)
 have hb0:0<b:=by dsimp[b];positivity
 have total:(b+m)%k=b:=by dsimp[m];rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
 have root:(2^j:ℕ)*8=k:=by dsimp[k];rw[pow_add];rfl
 have eq:data.source=Ndom*F.e0^k+F.d0^k:=by
  rw[data.source_form,F.denominator,F.numerator,←pow_mul,←pow_mul]
  change _ = Ndom * F.e0 ^ k + F.d0 ^ k
  rw[root]
 have nZ:(F.d0^k).coeff (b+m)=0:=by
  apply frobSupport
  intro dvd
  have z:=Nat.mod_eq_zero_of_dvd dvd
  change (b+m)%k=0 at z
  omega
 have j20:j+2≤20:=by
  dsimp[j]
  have hj:=F.level_bound
  omega
 have nC:Ndom.coeff b≠0:=by
  change Ndom.coeff (2^(j+2))≠0
  exact nCoeff (j+2) j20
 have eD:(F.e0^k).natDegree=m:=by rw[natDegree_pow]
 have eC:(F.e0^k).coeff m≠0:=by
  rw[←eD]
  exact leadingCoeff_ne_zero.mpr (pow_ne_zero _ F.e_nonzero)
 have ns:Ndom.coeff b*(F.e0^k).coeff m≠0:=mul_ne_zero nC eC
 have nzCoeff:(data.source).coeff (b+m)≠0:=by
  rw[eq,coeff_add,nZ,add_zero,coeff_mul]
  rw[Finset.sum_eq_single (b,m)]
  · exact ns
  · intro x hx ne
    by_contra! nz
    have h₁:Ndom.coeff x.1≠0:=fun h=>nz (by simp[h])
    have h₂:(F.e0^k).coeff x.2≠0:=fun h=>nz (by simp[h])
    have dv:k∣x.2:=by
      by_contra nd
      exact h₂ (frobSupport _ _ _ nd)
    have eqx:x.1+x.2=b+m:=Finset.mem_antidiagonal.mp hx
    have modx:x.1%k=b:=by
      have q:=congrArg (fun z:ℕ=>z%k) eqx
      rw[total] at q
      simpa only [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv, add_zero, Nat.mod_mod] using q
    rw[nLinear] at h₁
    obtain ⟨i,hi⟩:=usv _ _ _ h₁
    have ev:x.1=b:=by rw[hi];exact resPower j i (hi ▸ modx)
    have ev₂:x.2=m:=by omega
    exact ne (Prod.ext ev ev₂)
  · simp[Finset.mem_antidiagonal]
 have eK:data.e.natDegree=(2^j)*F.e0.natDegree:=by rw[F.denominator,natDegree_pow]
 have deg:=le_natDegree_of_ne_zero nzCoeff
 rw[eK]
 change 8*(2^j*F.e0.natDegree)+4*2^j≤data.source.natDegree
 have e:b=4*2^j:=by dsimp[b];rw[pow_add];ring
 rw[show 8*(2^j*F.e0.natDegree)=m from by dsimp only [m];rw[←root];ring,←e,Nat.add_comm]
 exact deg
theorem uCRS (F:NativeRootLevel data) (five:F.j=5) :
    3*(∑ i:I, sourceOrder data (uh4 i)) ≤ (data.source.natDegree:ℤ)+4550:=by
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
   Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,←pow_mul,←pow_mul]
  rfl
 let A:Finset I:=Finset.univ.filter fun i=>0<sourceOrder data (uh4 i)
 let R:=A.map uh4
 have joint:Joint P R:=by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hm:= (Finset.mem_filter.mp hi).2
  unfold sourceOrder at hm
  have hn:data.source.map jK≠0:=by rw[←he];exact f.un
  have hr: (data.source.map jK).eval (uh4 i)=0:=
   (rootMultiplicity_pos hn).mp (by exact_mod_cast hm)
  have hw:(Ndom.map jK).eval (uh4 i)=0:=by
   change (Ndom.map jK).eval (jK (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,show Ndom.eval _=0 from ujw i,map_zero]
  have z:=hr
  rw[←he,src,eval_add,eval_mul,hw,zero_mul,zero_add,eval_pow] at z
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
 have sub:(∑ i:I,sourceOrder data (uh4 i))≤(A.card:ℤ):=by
  have sep:(data.source.map jK).Separable:=
   (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
  calc
   _ ≤ ∑ i:I,if 0<sourceOrder data (uh4 i) then (1:ℤ) else 0:=by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with ht
    ·unfold sourceOrder
     exact_mod_cast rootMultiplicity_le_one_of_separable sep (uh4 i)
    exact le_of_not_gt ht
   _ = _:=by rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaJoint62

section UnitBetaResult60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem pay1 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:3≤l∧l≤4) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid ulU 3997610 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert0 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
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
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r} {g:Fld}
section
def level (F:NativeRootLevel data) (D₁:Lab data g):ℕ:=if 2≤F.j then D₁.j else 5
noncomputable def amount (F:NativeRootLevel data) (D₁:Lab data g) (x:L):ℤ:=
 if level F D₁≤4 ∨ D₁.j≤1 then D₁.fee x else 0
theorem ofSite {F:NativeRootLevel data} {D₁:Lab data g} {x:L}
 {k:ℕ} {a H ρ τ y t i m:ℤ}
 (B:Site k (level F D₁) a H ρ τ y t (D₁.fee x) i m):
 Site k (level F D₁) a H ρ τ y t (amount F D₁ x) i m:=by
 unfold amount
 split_ifs with hh
 ·exact B
 have h : ¬level F D₁≤4 := fun u => hh (Or.inl u)
 exact ⟨B.kind,B.ha,B.ht,B.intt,B.nn,B.mn,B.one,B.two,B.node,B.low,B.mid,B.z,B.o,B.d,
  B.tri,B.out,(fun ek=>by
   obtain ⟨a1,a2,a3,a4,a5,_⟩:=B.extra ek
   exact ⟨a1,a2,a3,a4,a5,fun eq=>False.elim (h (by omega))⟩),
  fun e=>False.elim (h e),B.hit,by omega,by omega,fun e=>False.elim (h e),B.ext62,by omega,B.fresh1,by omega,B.node63,by omega,fun e=>False.elim (h e)⟩
theorem label (F:NativeRootLevel data) (D₁:Lab data g)
 (h:level F D₁≤4):2≤F.j∧level F D₁=D₁.j:=by
 unfold level at *
 split_ifs at *<;>omega
theorem po_node (P:Fld[X]) (i:I):
 po P (uh4 i)=(P.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 unfold po
 rw[show uh4 i=jK (BinaryIRSProfile.domain i) from rfl,
  ←eq_rootMultiplicity_map (jK).injective]
theorem grid (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0) (x:L) (h:level F D₁≤4):
 Floor60 (level F D₁) (zz (leadingOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x))
 (tt (po q x) (tauOrder data x) (sourceOrder data x)) (D₁.fee x):=by
 obtain ⟨hf,e⟩:=label F D₁ h
 rw[e]
 exact lower F hf c qn D₁ x
theorem feeSum (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0):
 (∑ x∈uoo data,amount F D₁ x)≤0:=by
 by_cases h:level F D₁≤4 ∨ D₁.j≤1
 ·simp only[amount,ite_eq_left h]
  apply D₁.sum
  intro x hx
  have miss (f:L[X]) (cover:f.roots.toFinset⊆uoo data):
    f.rootMultiplicity x=0:=by
   rw[←count_roots]
   exact Multiset.count_eq_zero.mpr (fun i=>hx (cover (Multiset.mem_toFinset.mpr i)))
  have empty:tauOrder data x=0:=by
   have no:¬0<tauOrder data x:=fun hp=>hx (by
    have u:=(uAVT data x).mpr hp
    simp only[uoo,Finset.mem_union];tauto)
   have nn:0≤tauOrder data x:=Int.natCast_nonneg _
   omega
  rcases h with h|h
  ·have f:=grid F D₁ c qn x h
   rw[empty] at f
   unfold zz tt po leadingOrder sourceOrder ROrder ord at f
   rw[miss,miss,miss,miss,miss] at f
   ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
    exact f.miss
   all_goals intro y hy;clear * - hy;simp only[uoo,Finset.mem_union];tauto
  have f:=uAuC c qn D₁ x
  rw[empty] at f
  unfold zz tt po leadingOrder sourceOrder ROrder ord at f
  rw[miss,miss,miss,miss,miss] at f
  ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
   rcases (by omega:D₁.j=0∨D₁.j=1) with e|e
   ·simpa using f.first e
   ·simpa using f.second e
  all_goals intro y hy;clear * - hy;simp only[uoo,Finset.mem_union];tauto
 simp[amount,h]
end
section
structure Marks (F:NativeRootLevel data) (J J₄:Finset I):Prop where
 cap:∀ i,D.k i≤3
 prim:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
 hit:∀ i,((D.k i=1∧2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)) ∨
   (D.k i=2∧1≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))) →
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) →
    (if F.j≤2 then 16 else 32)≤ q.rootMultiplicity (BinaryIRSProfile.domain i)→i∈J
 hit₄:∀ i,D.k i=1→2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)→
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)→
    (if F.j≤2 then 16 else 32)≤ q.rootMultiplicity (BinaryIRSProfile.domain i)→
    (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0→i∈J₄
def mark (J:Finset I) (i:I):ℤ:=if i∈J then 1 else 0
def sample (F:NativeRootLevel data) (D₁:Lab data g) (x:L) (k:ℕ) (a b:ℤ):Prop:=
 Site k (level F D₁) (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x)
  (sourceOrder data x) (tt (po q x) (tauOrder data x) (sourceOrder data x)) (amount F D₁ x) a b
theorem atNode (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (i:I):
 sample F D₁ (uh4 i) (D.k i) (mark J i) (mark J₄ i):=by
 obtain ⟨liftY,_,_,_,row,hH3,hpole3,_⟩:=
  uAVe data i ((M.cap i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
 have pos (hk:D.k i=3):nodeLeading D i=1∧0<nodeROrder data i:=
  uCaW data G i hk (M.prim i)
 obtain ⟨hL,h0,h3,_⟩:=uCTf row (M.cap i) pos hH3 hpole3
 have one:=data.uCRh i liftY G.middle row
 have enter (ha:1≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ))
   (hh:1≤ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom))
   (ht:4≤(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)):
   (if F.j≤2 then 16 else 32)≤q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have sy:=row.source_order
  have wr:=row.wronskian_order
  split_ifs with sm
  ·clear * - ha hh ht sy wr;split_ifs at sy<;>omega
  have div:=(uCNu F sm).trans (F.u45 (uh4 i))
  rw[uAGs] at div
  unfold nodeTau at div
  clear * - ha hh ht sy wr div;split_ifs at sy<;>omega
 have check (ht:0<tauOrder data (uh4 i)):
   po Ndom (uh4 i)=sourceOrder data (uh4 i):=by
  rw[po_node,uA96,(uAh6 i).2,Nat.cast_one]
  rw[uAGs] at ht
  exact (row.source_order.trans (ite_eq_left ht)).symm
 have R:=fun h=>ready c G.qNonzero (uh4 i) h (check h)
 have fl:=grid F D₁ c G.qNonzero (uh4 i)
 unfold sample
 apply ofSite
 simp only[uAVl,uAi3,uAGs,uA96,po_node] at R fl ⊢
 rw[uAi2 D G.middle]
 refine makeNode row (M.cap i) hL h0 h3 (fun hk=>(pos hk).1) hH3 one (node64 G i liftY row) D₁
  (fun h=>(label F D₁ h).2) R fl (by unfold mark;split_ifs<;>decide)
  (by unfold mark;split_ifs<;>decide) ?_ ?_ ?_ ?_
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inl ⟨hk,by clear * - ha;omega⟩) (uAVV i G.middle hh)
   (enter (by omega) hh ht)
  simp[mark,v]
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inr ⟨hk,by clear * - ha;omega⟩) (uAVV i G.middle hh)
   (enter ha hh (by omega))
  simp[mark,v]
 ·intro hk ha hh ht hu
  have v:=M.hit₄ i hk (by clear * - ha;omega) (uAVV i G.middle hh)
   (enter (by omega) hh ht) (u0 i hu)
  simp[mark,v]
 ·intro hk ha hh hu
  exact k2top i hk (M.prim i) (by clear * - ha;omega) (uAVV i G.middle hh) (u0 i hu)
theorem outside (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) (x:L) (out:Outside x):
 sample F D₁ x 4 0 0:=by
 obtain ⟨liftY,_,row,hpole⟩:=
  uA9e data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x out
 have hpole':tauOrder data x=0→ROrder data x<0 →
   BetaExteriorPoleClass (leadingOrder D x) (u2P D x) (ROrder data x) (sourceOrder data x):=by
  intro ht hr
  have ht0:(data.d.map jK).rootMultiplicity x=0:=by
   unfold tauOrder at ht;exact_mod_cast ht
  exact hpole ht0 hr
 obtain ⟨hD,ho,he⟩:=uCTd row hpole'
 have check (ht:0<tauOrder data x):po Ndom x=sourceOrder data x:=by
  rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x out),Nat.cast_zero]
  exact (row.source_unit_at_denominator_root ht).symm
 unfold sample
 apply ofSite
 rw[uAeI D G.middle x out]
 exact makeOutside row hpole' (uCZT G x liftY row) hD ho (fun i j k=>(he i j k).1) (uCCC G x liftY row) D₁ (fun h=>(label F D₁ h).2)
  (fun h=>ready c G.qNonzero x h (check h)) (grid F D₁ c G.qNonzero x)
end
section
theorem sum_node (D:ubN) (cap:∀ i,D.k i≤3) (w:Rate):
 (∑ i:I,w.node (D.k i))=w.z*D.n0+w.o*D.n1-w.v*D.n3:=by
 have hterm (i:I):w.node (D.k i) =
   (if D.k i=0 then w.z else 0)+(if D.k i=1 then w.o else 0)-
   (if 3≤D.k i then w.v else 0):=by
  have hi:=cap i
  simp only[Rate.node,show D.k i=3↔3≤D.k i by omega]
 have hc0:(Finset.univ.filter fun i:I=> D.k i=0).card=D.n0:=by
  unfold ubN.n0;congr 1
 have hc1:(Finset.univ.filter fun i:I=> D.k i=1).card=D.n1:=by
  unfold ubN.n1;congr 1
 have hc3:(Finset.univ.filter fun i:I=> 3≤ D.k i).card=D.n3:=by
  unfold ubN.n3;congr 1
 simp_rw[hterm]
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,
  ←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,hc0,hc1,hc3]
 simp only[nsmul_eq_mul]
 ring
theorem sum_pen (D:ubN) (w:Rate):
 (∑ i:I,w.pen (D.k i) (leadingOrder D (uh4 i)))=
  w.e*(ujU D).card:=by
 have pt (i:I):w.pen (D.k i) (leadingOrder D (uh4 i))=
   if D.k i=2∧(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then w.e else 0:=by
  rw[uAVl]
  have mult:=rootMultiplicity_pos (x:=BinaryIRSProfile.domain i) D.ucc
  unfold Rate.pen nodeLeading
  simp only[Polynomial.IsRoot] at mult
  have cond:1≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ) ↔
    (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
   refine Iff.trans ?_ mult
   clear * - mult;omega
  simp only[cond]
 simp only[pt,←Finset.sum_filter,ujU,Finset.sum_const,nsmul_eq_mul]
 ring
theorem sum_mark (J:Finset I):(∑ i:I,mark J i)=(J.card:ℤ):=by
 simp[mark,←Finset.sum_filter]
theorem aggregate (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0):
 Total F.order (level F D₁) (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=uASD data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 refine ⟨(D.gj 2).natDegree,spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,max 0 (tauOrder data x-(F.order:ℤ)),∑ x∈s,amount F D₁ x,
  ⟨uAiR data G M.cap,(uAZ3 data G p0 m21).1,hsy,he,uAtE F,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,uAZ0 data G⟩,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (max 0 (tauOrder data x-(F.order:ℤ))) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (uh4 i)%2)+w.pen (D.k i) (leadingOrder D (uh4 i))≤
   cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
  test (atNode F D₁ c G M i) (F.u45 _)
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)≤cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have h:=test (outside F D₁ c G x hout) (F.u45 x)
  simpa [Rate.pen,Rate.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(ujU D).card≤
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[←hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[←Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact all
theorem data68 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0) (x:L)
 (m:0<tauOrder data x → po Ndom x=sourceOrder data x) :
 EarlyInfo68 D₁.j (leadingOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x)
   (tt (po q x) (tauOrder data x) (sourceOrder data x)) (amount F D₁ x) := by
 have eq (e:D₁.j≤1) : amount F D₁ x=D₁.fee x := by
  exact if_pos (Or.inr e)
 have f:=uAuC c qn D₁ x
 refine ⟨⟨?_,f.firstEven,?_,f.secondEven⟩,?_,?_⟩
 · intro h; rw[eq (by omega)]; exact f.first h
 · intro h; rw[eq (by omega)]; exact f.second h
 · intro level ht
   have hp:0<tauOrder data x:=by omega
   exact (ready c qn x hp (m hp)).jet74 D₁ level ht
 intro hr
 have r:=ready c qn x hr.1 (m hr.1)
 have b:=r.uB7r D₁ (Int.natCast_nonneg _) hr
 refine ⟨b.parity,?_,?_,b.shifted⟩
 · intro h; rw[eq (by omega)]; exact b.first h
 · intro h; rw[eq (by omega)]; exact b.second h

private theorem liftDerivative76 {x:L} {A V e:FractionRing L[X]} {a m:ℤ}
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
private theorem slope_of_pole {x:L} {V:FractionRing L[X]} {k:ℕ} {a H ρ τ y m:ℤ}
  (budget:0≤m→m≤2*(a+2*ρ)+2-(if k=4 then 0 else ufX k))
  (h:Ge x (rationalDerivative V) (min a (a-m)-1)) (g:u9T x V a H ρ τ y):
  SlopeGuard k a H ρ τ y:=by
 intro ht ha hb hc
 have hl:min a (-a-4*ρ-2+(if k=4 then 0 else ufX k))-1≤min a (a-m)-1:=by
  by_cases hm:0≤m
  ·have p:=budget hm
   omega
  ·omega
 exact g ht ha hb hc _ (h.weak hl)

private theorem slopeAtNode (G:PlaceInputs D p q r) (cap:∀ i,D.k i≤3) (i:I):
  SlopeGuard (D.k i) (leadingOrder D (uh4 i)) (middleOrder D (uh4 i))
    (ROrder data (uh4 i)) (tauOrder data (uh4 i)) (sourceOrder data (uh4 i)):=by
 obtain ⟨liftY,_,_,vn,row,_,_,_⟩:=uAVe data i ((cap i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
 let x:=BinaryIRSProfile.domain i
 let m:ℤ:= -ord x (planeValue S+planeMap liftY)
 have ha:Ge (uh4 i) (pol (D.gj 2)) (nodeLeading D i):=by
  right
  rw[pol,extend_algebraMap,ord_algebraMap]
  unfold nodeLeading
  rw[show uh4 i=jK x from rfl,←eq_rootMultiplicity_map (jK).injective]
 have ve:Ge (uh4 i) (extend jK (planeValue S)+pol liftY) (-m):=by
  right
  rw[pol,←map_add,show uh4 i=jK x from rfl,ord_extend jK x _ vn]
  dsimp[m]
  omega
 have hu:Ge (uh4 i) (pol liftY) 0:=by
  right
  rw[pol,extend_algebraMap,ord_algebraMap]
  positivity
 have d:=liftDerivative76 ha ve hu
 have g:=node64 G i liftY row
 rw[uAVl,uAi2 D G.middle,uAi3,uAGs,uA96]
 apply slope_of_pole (m:=m) (V:=zv S) ?_ d g
 intro hn
 have hw:=row.plane_pole hn
 rw[row.determinant_order] at hw
 simpa only[m,x,nodeLeading,nodeROrder,if_neg (show D.k i≠4 by have:=cap i;omega)] using hw

private theorem slopeOutside (G:PlaceInputs D p q r) (x:L) (out:Outside x):
  SlopeGuard 4 (leadingOrder D x) (middleOrder D x) (ROrder data x)
    (tauOrder data x) (sourceOrder data x):=by
 obtain ⟨liftY,_,row,_⟩:=uA9e data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x out
 let e:FractionRing L[X]:=algebraMap L[X] (FractionRing L[X]) liftY
 let m:ℤ:= -ord x (extend jK (planeValue S)+e)
 have ha:Ge x (pol (D.gj 2)) (leadingOrder D x):=(po_at x _ D.ucc).ge
 have ve:Ge x (extend jK (planeValue S)+e) (-m):=Or.inr (by dsimp[m];omega)
 have hu:Ge x e 0:=by
  right
  rw[show e = algebraMap L[X] (FractionRing L[X]) liftY from rfl,ord_algebraMap]
  positivity
 have d:=liftDerivative76 ha ve hu
 have g:=uCCC G x liftY row
 rw[uAeI D G.middle x out]
 apply slope_of_pole (k:=4) (m:=m) (V:=zv S) ?_ d g
 intro hn
 have hw:=row.plane_pole
 rw[row.determinant_order] at hw
 rw[if_pos (show (4:ℕ)=4 by rfl),sub_zero]
 change m≤2*(leadingOrder D x+2*ROrder data x)+2
 have hwb:m≤2*(leadingOrder D x+2*ROrder data x):=by
  simpa only[m,e,leadingOrder,ROrder] using hw
 omega

def uBRA (p:Mix) (r:Rate) (h:ℤ) (l j:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ →
 Pole72 a H ρ τ → EarlyInfo68 j a ρ τ y t φ → SlopeGuard k a H ρ τ y →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ h τ) φ+r.node k+(r.i*i+r.m*m)

def uBSl (h A:ℤ) (l j:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B ∧ 8*U+4*h≤S ∧
  ∀ (p:Mix) (r:Rate),uBRA p r h l j→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m

theorem uBTL (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0):
 uBSl F.order (D.gj 2).natDegree (level F D₁) D₁.j (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=uASD data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 refine ⟨spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,ucQ F.order (tauOrder data x),∑ x∈s,amount F D₁ x,
  ⟨uAiR data G M.cap,(uAZ3 data G p0 m21).1,hsy,he,uBlE F s,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,uAZ0 data G⟩,by exact_mod_cast source_residue_bound F,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (ucQ F.order (tauOrder data x)) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (uh4 i)%2)+w.pen (D.k i) (leadingOrder D (uh4 i))≤
   cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
  test (atNode F D₁ c G M i) (F.u45 _) (by
   obtain ⟨_,_,_,_,_,_,_,h⟩:=uAVe data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[uAVl,uAi3,uAGs,uAi2 D G.middle]
   exact h) (data68 F D₁ c G.qNonzero _ (by
    intro ht
    have site:=atNode F D₁ c G M i
    unfold sample at site
    have hy:=site.node (M.cap i)
    rw[po_node,(uAh6 i).2,Nat.cast_one]
    exact (hy.trans (if_pos ht)).symm)) (slopeAtNode G M.cap i)
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)≤cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain ⟨_,_,_,_,raw72⟩:=uAim data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x hout
  have pole:Pole72 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x):=by
   rw[uAeI D G.middle x hout]
   exact raw72
  have site:=outside F D₁ c G x hout
  have h:=test site (F.u45 x) pole (data68 F D₁ c G.qNonzero x (by
   intro ht
   rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x hout),Nat.cast_zero]
   unfold sample at site
   exact ((site.out rfl).2.1 ht).symm)) (slopeOutside G x hout)
  simpa [Rate.pen,Rate.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(ujU D).card≤
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[←hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[←Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact all
open ucb ucg udD udj ucZ ucV ucK ucu
local notation "K" => BinaryIRSProfile.Field
theorem exceptionalLeadExact76 {D:ubN} {S:ubh D} {p q r:K[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r)
  (p0:S.P0=0) (m21:S.M21≠0):
  2*((ujU D).card:ℤ)≤((D.gj 2).natDegree:ℤ)+(denominator (D.gj 2)).natDegree:=by
 let w : J60.Rate := ⟨0,0,0,0,0,2,0⟩
 have nodes:(Finset.univ:Finset I).map uh4 ⊆ uoo data:=by
  intro x hx
  simp only[uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hn (i:I):
   w.pen (D.k i) (leadingOrder D (uh4 i))≤
     leadingOrder D (uh4 i) + leadingOrder D (uh4 i)%2:=by
  have ha:0≤leadingOrder D (uh4 i):=Int.natCast_nonneg _
  unfold J60.Rate.pen
  dsimp [w]
  split_ifs <;> omega
 have hsum:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hn i)
 have hb:=Finset.sum_le_sum_of_subset_of_nonneg nodes
   (fun x _ _ => show 0≤ leadingOrder D x+leadingOrder D x%2 from by
    have ha:0≤leadingOrder D x:=Int.natCast_nonneg _
    omega)
 rw[Finset.sum_map] at hb
 have hs:=hsum.trans hb
 rw[J60.sum_pen,Finset.sum_add_distrib] at hs
 obtain ⟨ha,_,_,_,ho⟩:=uASD data
 rw[ha,ho] at hs
 change 2*((ujU D).card:ℤ)≤_ at hs
 exact hs
theorem exceptionalLead76 {D:ubN} {S:ubh D} {p q r:K[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r)
  (p0:S.P0=0) (m21:S.M21≠0):
  2*((ujU D).card:ℤ)≤betaWeight D+(denominator (D.gj 2)).natDegree:=by
 have bound:((D.gj 2).natDegree:ℤ)≤betaWeight D:=(uAZ3 data G p0 m21).2
 linarith only[bound,exceptionalLeadExact76 data G p0 m21]
theorem gapCap76 {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap:∀ i,f.k i≤3) (many:ueX.A6430≤Az.card):
  G_val f.WF f.k Az≤(f.WF:ℤ)-5242874+4*count f.k 0+2*count f.k 1-
    2*count f.k 3-236160:=by
 have split (i:I):
    2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
      (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
  have hi:=cap i
  interval_cases f.k i <;> decide
 have forced:=uADf.upI d
 have one (k:ℕ):(Az.filter (fun i=> f.k i=k)).card≤count f.k k:=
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
 have manyZ:(1476820:ℤ)≤Az.card:=by exact_mod_cast many
 have h0:((Az.filter (fun i=>f.k i=0)).card:ℤ)≤count f.k 0:=by exact_mod_cast one 0
 have h1:((Az.filter (fun i=>f.k i=1)).card:ℤ)≤count f.k 1:=by exact_mod_cast one 1
 linarith only[manyZ,h0,h1]
open ubQ.Jet60
private theorem smallGeoSite {k l:ℕ} {a H r τ y t p i m:ℤ}
  (s:Site k l a H r τ y t p i m):
  (if k=2∧1≤a then (1:ℤ) else 0)≤
     8*a+20*r-8*τ+y+(if k=0 then 12 else 0)+(if k=1 then 7 else 0)-(if k=3 then 16 else 0):=by
 have cap:=s.kind
 interval_cases k
 ·have y0:=s.node (by decide)
  simp only [show ¬(0:ℕ)=2 by decide,false_and,if_false,if_true,show ¬(0:ℕ)=1 by decide,
    show ¬(0:ℕ)=3 by decide,add_zero,sub_zero]
  have h:= (s.z rfl).1
  split_ifs at y0 <;> omega
 ·have hy:=s.node (by decide)
  obtain ⟨hd,_,h,_,_⟩:=s.o rfl
  norm_num
  by_cases eq:8*a+20*r-8*τ= -8
  ·have ty:0<τ:=(h eq).1
   rw[if_pos ty] at hy
   omega
  ·split_ifs at hy <;> omega
 ·have hy:=s.node (by decide)
  obtain ⟨hd,h,_,_,_,_⟩:=s.d rfl
  norm_num
  by_cases ha:1≤a
  ·rw[if_pos ha]
   rcases h with ⟨hz,he⟩ | ⟨hp,he⟩
   ·rw[if_neg (by omega)] at hy
    omega
   ·rw[if_pos hp] at hy
    omega
  ·rw[if_neg ha]
   split_ifs at hy <;> omega
 ·have hy:=s.node (by decide)
  have hd:=(s.tri rfl).1
  norm_num
  split_ifs at hy <;> omega
 ·have h:=s.out rfl
  norm_num
  omega
private theorem wideGeoSite {k l:ℕ} {a H r τ y t p i m:ℤ}
  (s:Site k l a H r τ y t p i m):
  (if k=2∧1≤a then (2:ℤ) else 0)≤
     2*(8*a+20*r-8*τ)+2*y+H-a+(if k=0 then 26 else 0)+(if k=1 then 16 else 0)-
       (if k=3 then 31 else 0):=by
 have cap:=s.kind
 interval_cases k
 ·have hy:=s.node (by decide)
  have mid:=s.low (by decide)
  obtain ⟨hd,h⟩:=s.z rfl
  norm_num
  rcases h with ⟨hz,hs⟩ | ⟨hp,hs|hs⟩
  ·rw[if_neg (by omega)] at hy
   omega
  ·rw[if_pos hp] at hy
   omega
  ·rw[if_pos hp] at hy
   omega
 ·have hy:=s.node (by decide)
  have mid:=s.low (by decide)
  obtain ⟨hd,h,zero,_,_⟩:=s.o rfl
  norm_num
  by_cases eq:8*a+20*r-8*τ= -8
  ·obtain ⟨hp,hh⟩:=zero eq
   rw[if_pos hp] at hy
   omega
  ·have above:-4≤8*a+20*r-8*τ:=by omega
   rcases h with ⟨hz,hs⟩ | ⟨hp,hs|hs⟩
   ·rw[if_neg (by omega)] at hy
    omega
   ·rw[if_pos hp] at hy
    omega
   ·rw[if_pos hp] at hy
    omega
 ·have hy:=s.node (by decide)
  have mid:=s.mid (by decide)
  obtain ⟨hd,h,_,_,_,_⟩:=s.d rfl
  norm_num
  by_cases ha:1≤a
  ·rw[if_pos ha]
   rcases h with ⟨hz,hs⟩ | ⟨hp,hs|hs⟩
   ·rw[if_neg (by omega)] at hy
    omega
   ·rw[if_pos hp] at hy
    omega
   ·rw[if_pos hp] at hy
    omega
  ·rw[if_neg ha]
   split_ifs at hy <;> omega
 ·have hy:=s.node (by decide)
  have mid:=s.mid (by decide)
  obtain ⟨hd,ha,_⟩:=s.tri rfl
  norm_num
  split_ifs at hy <;> omega
 ·have mid:=s.mid (by decide)
  obtain ⟨⟨yl,yh⟩,_,hd,_,hs,_,_,_,_⟩:=s.out rfl
  norm_num
  rcases hs with hs|hs
  ·by_cases zero:8*a+20*r-8*τ=0
   ·by_cases hp:0<τ
    ·have hy:=(s.out rfl).2.1 hp
     omega
    ·have ht:=s.ht
     omega
   ·omega
  ·omega
def Geo76 (W n0 n1 v den E:ℤ):Prop:=
  2097176+E+16*v≤8*W+12*n0+7*n1 ∧
  4194354+4*E+31*v≤17*W+26*n0+16*n1+den
theorem invoiceGeo76 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l j:ℕ}
  (bounds:Bounds W A R H Y₀ S U C B) (sites:2*E≤ A+den)
  (invoice:∀ (p:Mix) (r:Rate),uBRA p r h l j→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  Geo76 W n0 n1 v den E:=by
 have h₀:=invoice ⟨1,0,0,1,0,0,0⟩ ⟨12,7,16,0,0,1,0⟩ (by
  intro k a H r τ y t φ i m s _ _ _ _
  have hs:=smallGeoSite s
  simp [Rate.pen,Rate.node,Mix.eval]
  linarith only[hs])
 have h₁:=invoice ⟨2,1,-1,2,0,0,0⟩ ⟨26,16,31,0,0,2,0⟩ (by
  intro k a H r τ y t φ i m s _ _ _ _
  have hs:=wideGeoSite s
  simp [Rate.pen,Rate.node,Mix.eval]
  linarith only[hs])
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=bounds
 simp [Rate.total,Mix.eval] at h₀ h₁
 exact ⟨by linarith only[h₀,hu,hy],by linarith only[h₁,hu,hy,hm,sites]⟩

theorem numeratorCapTight76 {D:ubN} {S:ubh D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (G:PlaceInputs D p q r)
  (cap:∀ i,D.k i≤3):
  4*(data.e.natDegree:ℤ)≤betaWeight D+D.n0+D.n1:=by
 let w:Rate:=⟨1,1,0,0,0,0,0⟩
 let nodes:Finset L:=(Finset.univ:Finset BinaryIRSProfile.Index).map uh4
 let ext:=uoo data \ nodes
 have sub:nodes⊆uoo data:=by
  intro x hx
  simp only[uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have union:nodes∪ext=uoo data:=Finset.union_sdiff_of_subset sub
 have disj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have row (x:L):=
  uCZl data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    (fun i=> (cap i).trans (by decide)) x
 have node (i:BinaryIRSProfile.Index):
    4*tauOrder data (uh4 i)≤((q.map jK).rootMultiplicity (uh4 i):ℤ)+w.node (D.k i):=by
  rcases row (uh4 i) with ⟨j,e,m,_,a,_⟩ | ⟨out,m,a,_⟩
  ·have ij:j=i:=uh4.injective e
   subst j
   have hw:=a.wronskian_order
   have hH:=a.middle_lower
   have ha:=a.leading_nonnegative
   have hy:=a.source_order
   have hk:=cap i
   have hz (h:2≤D.k i):=a.middle_high h
   change 4*((data.d.map jK).rootMultiplicity (uh4 i):ℤ)≤_
   interval_cases hk' : D.k i <;>
    simp [w,Rate.node,hk'] <;> (try have hhh:=hz (by omega)) <;>
    split_ifs at hy <;> omega
  ·exact (out i rfl).elim
 have off (x:L) (hx:x∈ext):
    4*tauOrder data x≤((q.map jK).rootMultiplicity x:ℤ):=by
  rcases row x with ⟨j,e,m,_,a,_⟩ | ⟨out,m,a,_⟩
  ·exact ((Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,e⟩)).elim
  ·have ha:=a.leading_nonnegative
   have hH:=a.middle_nonnegative
   have ht:=a.numerator_nonnegative
   have hwr:=a.wronskian_order
   have hy:=a.source_unit_at_denominator_root
   change 4*((data.d.map jK).rootMultiplicity x:ℤ)≤_
   by_cases hp:(0:ℤ)<((data.d.map jK).rootMultiplicity x:ℤ)
   ·have hy:=hy hp
    linarith only[ha,hH,hwr,hy]
   ·have hq:0≤((q.map jK).rootMultiplicity x:ℤ):=Int.natCast_nonneg _
    omega
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset BinaryIRSProfile.Index)) (fun i _=>node i)
 have he:=Finset.sum_le_sum (s:=ext) (fun x hx=>off x hx)
 rw[Finset.sum_add_distrib,sum_node D cap] at hn
 dsimp [w] at hn
 have full:=add_le_add hn he
 rw[←Finset.sum_map (f:=fun x=>4*tauOrder data x) (e:=uh4),
  ←Finset.sum_map (f:=fun x=>((q.map jK).rootMultiplicity x:ℤ)) (e:=uh4)] at full
 change (∑ x∈nodes,4*tauOrder data x)+(∑ x∈ext,4*tauOrder data x)≤
  ((∑ x∈nodes,(((q.map jK).rootMultiplicity x):ℤ))+(1*(D.n0:ℤ)+1*(D.n1:ℤ)-0*(D.n3:ℤ)))+
    ∑ x∈ext,(((q.map jK).rootMultiplicity x):ℤ) at full
 rw[add_right_comm,←Finset.sum_union disj,←Finset.sum_union disj,union,←Finset.mul_sum,(uASD data).2.2.1] at full
 have hq:=natDegree_derivative_le (D.gj 2*D.gj 1)
 rw[←G.qSquare,natDegree_pow] at hq
 have deg2:=D.uh3 2
 have deg1:=D.uh3 1
 have wf:=D.hWF_lo
 norm_num [wY] at deg1 deg2 wf
 have qcap:(q.natDegree:ℤ)≤1048576+betaWeight D:=by
  unfold betaWeight
  have hq':=(hq.trans (Nat.sub_le _ _)).trans natDegree_mul_le
  omega
 have mulsum:=uj9 (q.map jK) (uoo data)
 rw[natDegree_map_eq_of_injective (jK).injective] at mulsum
 have deg:(∑ x∈uoo data,(((q.map jK).rootMultiplicity x):ℤ))≤q.natDegree:=by exact_mod_cast mulsum
 linarith only[full,qcap,deg]
theorem boostedFourEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1) (sc:S≤2097152+8*U)
 (paid:(⟨6251243,2944490,3936928,1003588,136791,283376,304671⟩:Rate).total
  ((⟨288026,1732940,-37148,-31736,-1695782,2132230,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6251243,2944490,3936928,1003588,136791,283376,304671⟩
   3999926 10584 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc,sc]
theorem boostedFourExceptionalEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1) (sc:S≤2097152+8*U)
 (paid:(⟨6231243,3014490,3936928,1003588,56791,383376,224671⟩:Rate).total
  ((⟨286776,1742940,-37148,-32986,-1705782,2132230,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6231243,3014490,3936928,1003588,56791,383376,224671⟩
   3999926 584 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc,sc]
theorem boostedFourDenEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1) (sc:S≤2097152+8*U)
 (paid:(⟨6241243,3024490,3936928,1013588,56791,383376,224671⟩:Rate).total
  ((⟨286776,1742940,-37148,-32986,-1705782,2132230,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6241243,3024490,3936928,1013588,56791,383376,224671⟩
   3999926 584 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc,sc]
theorem uBYhEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,1003588,56791,279000,224671⟩:Rate).total
  ((⟨315536,1475712,0,-191351,-1477322,2766709,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,3014490,3936928,1003588,56791,279000,224671⟩
   4001610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]

theorem uBYgEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:(⟨6226243,3014490,3936928,1003588,56791,283376,224671⟩:Rate).total
  ((⟨217832,2257344,0,-255312,-2257169,2906816,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6226243,3014490,3936928,1003588,56791,283376,224671⟩
   3999610 500 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
theorem uBYiEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,1003588,56791,274000,224671⟩:Rate).total
  ((⟨316136,1470912,0,315511,-1472734,5000,1562000⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,3014490,3936928,1003588,56791,274000,224671⟩
   4001610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]


theorem uBYhBoostEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,979588,56791,271000,224671⟩:Rate).total
  ((⟨315536,1475712,0,-193351,-1493322,2782709,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
   4017610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]


theorem uBYXEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,1003588,56791,283376,224671⟩:Rate).total
  ((⟨319600,1443200,0,138872,-1444824,1445824,413600⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,3014490,3936928,1003588,56791,283376,224671⟩
   4001610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]

def NativeTest76 (p:Mix) (r:Rate) (h:ℤ) (l j:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ →
 Pole72 a H ρ τ → EarlyInfo68 j a ρ τ y t φ → SlopeGuard k a H ρ τ y →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ76 h τ) φ+r.node k+(r.i*i+r.m*m)

def NativeCharge76 (h:ℤ) (l j:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B ∧ 4*U≤W+n0+n1 ∧ S≤2097152+8*U ∧
  ∀ (p:Mix) (r:Rate),NativeTest76 p r h l j→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m

theorem nativeCharge76 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0):
 NativeCharge76 F.order (level F D₁) D₁.j (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=uASD data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 refine ⟨(D.gj 2).natDegree,spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,ucQ76 F.order (tauOrder data x),∑ x∈s,amount F D₁ x,
  ⟨uAiR data G M.cap,(uAZ3 data G p0 m21).1,hsy,he,uBlE76 F s,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,uAZ0 data G⟩,numeratorCapTight76 (data:=data) G M.cap,?_,?_⟩
 ·have hs:=natDegree_add_le (Ndom*data.e^8) (data.d^8)
  rw[←data.source_form,natDegree_mul (show Ndom≠0 from fun eq=>by
   have hh:=udu
   rw[eq,natDegree_zero] at hh
   omega) (pow_ne_zero _ data.e_ne),natDegree_pow,natDegree_pow,udu,data.degree_d] at hs
  omega
 ·intro b w test
  let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
    (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
    (ucQ76 F.order (tauOrder data x)) (amount F D₁ x)
  let nodes:Finset L:=(Finset.univ:Finset I).map uh4
  let ext:Finset L:=s \ nodes
  have hnodes_sub:nodes ⊆ s:=by
   intro x hx
   simp only[s,uoo,Finset.mem_union]
   exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
  have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
  have hnode (i:I):
    w.den*(leadingOrder D (uh4 i)%2)+w.pen (D.k i) (leadingOrder D (uh4 i))≤
    cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
   test (atNode F D₁ c G M i) (F.u45 _) (by
    obtain ⟨_,_,_,_,_,_,_,h⟩:=uAVe data i ((M.cap i).trans (by decide))
      G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    rw[uAVl,uAi3,uAGs,uAi2 D G.middle]
    exact h) (data68 F D₁ c G.qNonzero _ (by
     intro ht
     have site:=atNode F D₁ c G M i
     unfold sample at site
     have hy:=site.node (M.cap i)
     rw[po_node,(uAh6 i).2,Nat.cast_one]
     exact (hy.trans (if_pos ht)).symm)) (slopeAtNode G M.cap i)
  have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)≤cost x:=by
   have hout:Outside x:=fun i hi=>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
   obtain ⟨_,_,_,_,raw72⟩:=uAim data G.middle G.qNonzero
    G.pSquare G.qSquare G.rSquare x hout
   have pole:Pole72 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x):=by
    rw[uAeI D G.middle x hout]
    exact raw72
   have site:=outside F D₁ c G x hout
   have h:=test site (F.u45 x) pole (data68 F D₁ c G.qNonzero x (by
    intro ht
    rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x hout),Nat.cast_zero]
    unfold sample at site
    exact ((site.out rfl).2.1 ht).symm)) (slopeOutside G x hout)
   simpa [Rate.pen,Rate.node,cost] using h
  have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
  have hx:=Finset.sum_le_sum (s:=ext) hext
  have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
   rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
  have all:
     (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(ujU D).card≤
     (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
   rw[←hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    hp,sum_pen,sum_node D M.cap] at hn
   linarith only[hn,hx]
  unfold s at all
  rw[←Finset.mul_sum,hso] at all
  simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
  rw[hsa,hsr,hsτ] at all
  exact all

structure FourRates76 (W n0 n1 v den E i m:ℤ):Prop where
 exceptional : boostedPaid76 ulU4Exceptional76 3999926 584 W n0 n1 v den E i m
 tilted : boostedPaid76 ulU4Geo76 3999926 10584 W n0 n1 v den E i m
 denominatorRate : boostedPaid76 ulU4Den76 3999926 584 W n0 n1 v den E i m

theorem fourRates76 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0)
 (h:(F.order:ℤ)=4) (jl:3≤level F D₁ ∧ level F D₁≤4):
 FourRates76 (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨A,R,H,Y₀,S₀,U,C,B,bnd,uc,sc,invoice⟩:=nativeCharge76 F D₁ c G M p0 m21
 refine ⟨boostedFourExceptionalEnvelope76 bnd uc sc ?_,
   boostedFourEnvelope76 bnd uc sc ?_,boostedFourDenEnvelope76 bnd uc sc ?_⟩
 ·exact invoice _ _ (fun s dv _ _ _=>cert076 h jl s dv)
 ·exact invoice _ _ (fun s dv _ _ _=>cert76 h jl s dv)
 ·exact invoice _ _ (fun s dv _ _ _=>certDen76 h jl s dv)

end
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaResult60
end ProofsBetaClose62
