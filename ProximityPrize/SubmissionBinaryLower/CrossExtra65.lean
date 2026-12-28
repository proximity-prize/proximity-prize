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
private theorem a9:JrG 1048575 2200 14369 2201 = ![2423301,3554174800,0,0xd3d85373b6508,0x5559d3ff4aa006d2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ab:JrG 1048575 2200 14369 14369 = ![29198985,225377331940,0,0x3479856efa3c874,0x7b92c4c8aa54aa6b4a,0,0,0]:=by
 apply udB 1048575 2200 14369 2201 6084 0 2200 0 2201 0 0 (by decide) _ _ a9
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ai:JrG 1048575 2200 14369 14370 = ![29201185,225408943740,0,0x347b67ca71c8408,0x7b9960eba96442f95e,0,0,0]:=by
 rw[show (14370:ℕ)=14369+1 by decide,JrM,ab]
 decide +kernel
theorem ufc:JrG 1048575 2200 14369 16570 = ![31621185,261957800040,1775876300,0x3cfde27efd2b158,0x9b035e9c541fa2d73c,0x18fc31bae81fa868e,27471474151000,1953907596300]:=by
 apply udB 1048575 2200 14369 14370 1100 1 2200 2 2198 2 (-2) (by decide) _ _ ai
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aj:JrG 1048575 2199 14365 2200 = ![2421100,3549332600,0,0xd38e70a2a394c,0x553224abff102f32,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ak:JrG 1048575 2199 14365 14366 = ![29180217,225181722194,0,0x346ddcab433a87f,0x7b709c8af0e5eae094,0,0,0]:=by
 apply udB 1048575 2199 14365 2200 6083 0 2199 0 2200 0 0 (by decide) _ _ aj
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem al:JrG 1048575 2199 14365 16564 = ![31598017,261686875494,1773456300,0x3cedbc8524e869b,0x9aceadb6c7bd4d4906,0x18f19eb860dc11f46,27426058013200,1950358263700]:=by
 apply udB 1048575 2199 14365 14366 1099 1 2198 2 2198 2 (-2) (by decide) _ _ ak
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:JrG 1048575 2199 14365 16565 = ![31598017,261686875494,1773456300,0x3cedbc8524e869b,0x9aceadb6c7bd4d4906,0x18f19eb860dc11f46,27426058013200,1950358263700]:=by
 rw[show (16565:ℕ)=16564+1 by decide,JrM,al]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1529,10329426851,154,91,428234,15702990347,(if q=1 then 26030320046 else 44210240902),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 4900 23169 24855187599 400330400 q (377965492*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem z3V:Jcl 4900 2200=42756063750/\JQS 4900 2200=0x9dde4e15846e:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem z3W:Jcl 4899 2199=42721273750/\JQS 4899 2199=0x9db30a8e0f16:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem z3X:Jcl 4900 2199=42740409950/\JQS 4900 2199=0x9dcba0db363e:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem z3Y:Jcl 5300 2200=50766543950/\JQS 5300 2200=0xc788d886b5fe:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem z3Z:Jcl 5298 2199=50705902549/\JQS 5298 2199=0xc737cd2f0df8:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem z40:Jcl 5823 2200=62302491976/\JQS 5823 2200=290637235371998:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem z41:Jcl 5821 2199=62232581969/\JQS 5821 2199=290205603001070:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem z42:Jcl 6100 2200=68899984350/\JQS 6100 2200=333971065893150:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem z43:Jcl 6097 2199=68800537547/\JQS 6097 2199=333327133406358:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have aq:(∑ i∈Az,ucU.charge (k i)) =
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
 rw[aq]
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
private theorem ufr:(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1))=1040000:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)*(2*(i:ℤ)+16569+5*i+1))=18759826200:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2200 16569 T H (fun _=> 400)):ℤ) -
   Fintype.card (ud7 (Fin n) 2200 16569 T H (fun _=> 400) (fun _=> 2))<=
   n*(2080000*((T:ℤ)+1)+18759826200*H):=by
 have single:
   (∑ i:Fin 400,(((ugH 2200 16569 T H i.val).card:ℤ)-(ugN 2200 16569 T H 2 i.val).card))<=
    2080000*((T:ℤ)+1)+18759826200*H:=by
  have av:(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(16569+5*(i:ℤ)+1)*H)) =
    2080000*((T:ℤ)+1)+18759826200*H:=by
   have aq:(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(16569+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 400,((2200:ℤ)+2*i+1)*(2*(i:ℤ)+16569+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[aq,ufr,uf7];ring
  rw[← av,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=16569+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2200:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2200 16569 T H (fun _=> 400)):ℤ) =
   (n:ℤ)*(∑ i:Fin 400,((ugH 2200 16569 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2200 16569 T H (fun _=> 400) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 400,((ugN 2200 16569 T H 2 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(4900*A+923*(regular f).card+1200*(three f).card+400*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4900+(if i∈regular f then 923 else 0)+(if i∈three f then 1200 else 0)+(if i∈excTwo f then 400 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 923 else 0)+(if i∈excTwo f then 400 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (18344962591:ℤ)-1846*(n₀+n₁)+554*n₃-1046*E
def localCost (q T H m k:ℕ):ℤ:=
 (Jcl m 2200:ℤ)*(T+1)-q*(JQS m 2200) -
  ((Jcl (m-k) 2199:ℤ)*((T:ℤ)-H+1)-q*(JQS (m-k) 2199))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=377873092*q
 (W+1)*((T+1)*31621185-q*261957800040-h*1775876300) -
  (T+1)*0x3cfde27efd2b158+q*0x9b035e9c541fa2d73c+h*0x18fc31bae81fa868e -
  tau*((T+1)*1775876300-q*27471474151000-h*1953907596300)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=377873092*q
 (W-WF+2)*((T-H+1)*31598017-q*261686875494-h*1773456300) -
  (T-H+1)*0x3cedbc8524e869b+q*0x9aceadb6c7bd4d4906+h*0x18f19eb860dc11f46 -
  tau*((T-H+1)*1773456300-q*27426058013200-h*1950358263700)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=377873092*q
 n₀*localCost q T H 4900 0 +
 n₁*localCost q T H 4900 1 +
 nₑ*localCost q T H 5300 2 +
 nᵣ*localCost q T H 5823 2 +
 n₃*localCost q T H 6100 3 +
 nᵣ*(feeRows 5823 2200 923 14369)*((T:ℤ)+2200*H+1) +
 nₑ*(2080000*((T:ℤ)+1)+18759826200*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(14369+2200)+2200*tau<=affineWeight n₀ n₁ n₃ E/\
 1048575*(14369+2200-5)+2199*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] Jcl JQS in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (aq:0<=n₀) (av:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=525066) (ec:E+3*n₃<=279038)
  (tight42:1000*t+1317*(n₀+n₁)<=320563000+1145*n₃) (upper:t<=423126) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294060*1000000)
  (row:293482*1000000<=1000000*t+2418879*n₀+1209322*n₁-1118652*n₃-76475*tau+30003*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[aq,av,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 ·unfold affineWeight
  linarith only[aq,av,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.JR5,
    z3V.1,z3V.2,
    z3W.1,z3W.2,
    z3X.1,z3X.2,
    z3Y.1,z3Y.2,
    z3Z.1,z3Z.2,
    z40.1,z40.2,
    z41.1,z41.2,
    z42.1,z42.2,
    z43.1,z43.2] <;>
   linarith only[row,aq,av,hv,he,hz,ec,ht,upper,tight42,plane,saved]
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
  ((2*(4900*1476900+923*nr+1200*n₃+400*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(4900*1476900+923*nr+1200*n₃+400*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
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
 unfold weight;have hA:A=1476900:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476900<=a)=>
  (by omega:2*(4900*1476900+923*r+1200*t+400*e)-1 <
   a*(2*4900)+r*(2*923)+t*(2*1200)+e*(2*400)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (4900+r+t+e) k 2200<=l+2*r):
  (2*4900:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2200*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5666000) (h2:ne+3*nt<=279038)
  (h3:w+2*923*nr<=2*(4900*1476900+923*nr+1200*nt+400*ne)-1+2200*(wf-1048574)):
  w<=24855187599:=by
 have hw:wf-1048574<=4617426:=by omega
 have ha:w+2*923*nr+1<=2*(4900*1476900+923*nr+1200*nt+400*ne)+2200*(wf-1048574):=by
  have hn:1<=2*(4900*1476900+923*nr+1200*nt+400*ne):=by
   exact Nat.succ_le_of_lt (Nat.mul_pos (by decide) (by positivity))
  have h:=Nat.add_le_add_right h3 1
  rw[add_right_comm _ (2200*(wf-1048574)) 1,Nat.sub_add_cancel hn] at h
  exact h
 linarith only[hw,ha,h2]
private theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  (hi:f.WF<=5666000) (charge:(excTwo f).card+3*(three f).card<=279038)
  (wt:ubm Q wY+2*923*(regular f).card<=weight f+2200*(f.WF-(wY-1))):
  ubm Q wY<=24855187599:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476900:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (aA:(excTwo f).card<=279038)
  (wt:ubm Q wY+2*923*(regular f).card<=weight f+2200*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2200<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 1846 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4900:ℤ)*((Az.card:ℤ)-(A:ℤ))<=400330400:=by
 classical
 have site (i:I):
   (9800:ℤ)+(if i∈three f then (2400:ℤ) else 0)+(if i∈excTwo f then (800:ℤ) else 0)+2200*(2*(f.k i:ℤ)-1)<=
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
 have wI:(ubm Q wY:ℤ)+1846*((regular f).card:ℤ)<=
   2*(4900*1476900+923*((regular f).card:ℤ)+1200*((three f).card:ℤ)+400*((excTwo f).card:ℤ))-1+2200*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have aw:=f.lower;rw[hw] at h aw
  have av:1<=2*(4900*1476900+923*(regular f).card+1200*(three f).card+400*(excTwo f).card):=
   (fun r t e=> (by omega:1<=2*(4900*1476900+923*r+1200*t+400*e))) _ _ _
  have hW:(weight f:ℤ)=2*(4900*1476900+923*((regular f).card:ℤ)+1200*((three f).card:ℤ)+400*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476900:=rfl;rw[hA];zify [av]
  push_cast [Nat.cast_sub aw] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=80500:=by omega
 have aB:((excTwo f).card:ℤ)<=279038:=by exact_mod_cast aA
 have aq:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(4900:ℤ)*((Az.card:ℤ)-(1476900:ℕ))<=(400330400:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,aB,aq]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 4900 0 +
   (count f.k 1:ℤ)*localCost q T H 4900 1 +
   (exceptionalCount f:ℤ)*localCost q T H 5300 2 +
   ((regular f).card:ℤ)*localCost q T H 5823 2 +
   (count f.k 3:ℤ)*localCost q T H 6100 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let aq:=excTwo f
 let av:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have aw: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 4900 0 else 0) +
   (if i∈s1 then localCost q T H 4900 1 else 0) +
   (if i∈aq then localCost q T H 5300 2 else 0) +
   (if i∈av then localCost q T H 5823 2 else 0) +
   (if i∈s3 then localCost q T H 6100 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,aq,av,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,aq,av,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,aq,av,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,aq,av,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,aq,av,s3,hki,nr,ne,ht,primaryDepth]
 simp only[aw,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,aq,av,s3]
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=5823/\missDepth f i=923:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=400:=by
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
  primaryDepth f i<=9050:=by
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
 have aq:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs aq
private theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=377873092*q:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5666000):
 wf<=2*(4900*1476900+923*r+1200*t+400*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(14369+2200)+h*2200<=377873092*q+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(14369+2200-5)+h*2199<=377873092*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=9050):
  q*(2200+2*pd)<=377873092*q+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=9050):
  q*(2199+2*(pd-k))<=377873092*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=377873092*q+2200*H):d<=377965492*q:=by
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
 let T:=377873092*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have aq:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have aF:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) aq
 have aD:(excTwo f).card<=279038:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 have av:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476900:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(14369+2200)+2200*d.natDegree<=weight f:=by
  have:=pass.1;rw[← av] at this;exact_mod_cast this
 have aw:f.WF<=weight f:=by
  unfold weight;have hA:A=1476900:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(14369+2200-5)+2199*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[← av] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub aw];linarith only[this]
 have sr:q*(14369+2200)+h*2200<=T+1:=ugw hq height aq
 have cr:q*(14369+2200-5)+h*2199<=T-H+1:=ugv hq height aq
 have lowG:JrJ 1048575 (weight f) 2200 q T 14369 d.natDegree h 1<=
   2*(Fintype.card (yR4 wY (weight f) 2200 q T 14369 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2200 q T 14369 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have aC:2*(Fintype.card (yR4 wY (weight f-f.WF) 2199 q (T-H) 14365 d.natDegree h):ℤ)<=
   JrJ 1048575 (weight f-f.WF) 2199 q (T-H) 14365 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2199 q (T-H) 14365 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:JrJ 1048575 (weight f) 2200 q T 14369 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:JrJ 1048575 (weight f-f.WF) 2199 q (T-H) 14365 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub aw,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq aF height aq _ _ _ _ _ _ pass
 have aG:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (YMB (primaryDepth f i) 2200 q T):ℤ) -
    Fintype.card (YMB (primaryDepth f i-f.k i) 2199 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2200+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(2199+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2200 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2199 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:JrJ 1048575 (weight f-f.WF) 2199 q (T-H) 14365 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 5823 2200 923 14369)*((T:ℤ)+2200*H+1) +
    (exceptionalCount f:ℤ)*(2080000*((T:ℤ)+1)+18759826200*H)) <
   JrJ 1048575 (weight f) 2200 q T 14369 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← av,← aG] at pos
  have aB:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[aB] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 5823 2200 923 14369 (T+2200*H)):ℤ) =
   (feeRows 5823 2200 923 14369:ℤ)*((T:ℤ)+2200*H+1):=by
  rw[ubo.card_tests 5823 2200 923 14369 _ (by decide) (by decide)]
  norm_num[uf4.JR5,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 2200 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 5823 2200 923 14369 (T+2200*H)) +
    Fintype.card (ud2 (Fin (excTwo f).card) 2200 16569 T H (fun _=> 400)) +
    Fintype.card (yR4 wY (weight f-f.WF) 2199 q (T-H) 14365 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 2200 q T 14369 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 2199 q (T-H))) +
    Fintype.card (ud7 (Fin (excTwo f).card) 2200 16569 T H (fun _=> 400) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,aC,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 2200 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2200 923 14369 (T+2200*H))) +
    Fintype.card (ud2 (Fin (excTwo f).card) 2200 16569 T H (fun _=> 400)) +
    Fintype.card (yR4 wY (weight f-wdeg wY f.F) 2199 q (T-mixed q f.F) 14365 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 2200 q T 14369 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 2199 q (T-H))) +
    Fintype.card (ud7 (Fin (excTwo f).card) 2200 16569 T H (fun _=> 400) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2200 923 14369 (T+2200*H))) =
    (regular f).card*Fintype.card (ubo.Tests 5823 2200 923 14369 (T+2200*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (yR4 wY (weight f-wdeg wY f.F) 2199 q (T-mixed q f.F) 14365 d.natDegree h) =
    Fintype.card (yR4 wY (weight f-f.WF) 2199 q (T-H) 14365 d.natDegree h):=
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
  (J:=14369) (JB:=16569) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 923 f.k (primaryDepth f) (missDepth f)
  (fun _=> 923) (fun _=> 400) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=377965492*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=279038:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=24855187599:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have aA:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z aA
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:Jsy (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z aA))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4900:ℤ)*((Az z).card-(A:ℤ))<=400330400:=by
  have aA:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z aA) aD wt ordQ (gap z aA)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 4900 23169 (377965492*q) 24855187599 400330400
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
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
theorem z44 (F:NativeRootLevel data) (five:F.j=5) :
    3*(∑ i:I,YQ2 data (uh4 i))<=(data.source.natDegree:ℤ)+4550:=by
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
 obtain ⟨P,b,f,ju,ev,src⟩:=kPS _ u v (Ndom.map jK) un vn cop sz ujy.uAXS
 have he:P.U=data.source.map jK:=by
  rw[src,data.source_form,F.denominator,F.numerator,five,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,←pow_mul,←pow_mul]
  rfl
 let A:Finset I:=Finset.univ.filter fun i=>0<YQ2 data (uh4 i)
 let R:=A.map uh4
 have joint:kl3 P R:=by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hm:=(Finset.mem_filter.mp hi).2
  unfold YQ2 at hm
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
 have bd:=umz.kPP _ f joint
 rw[he,natDegree_map,show R.card=A.card from Finset.card_map _] at bd
 have sub:(∑ i:I,YQ2 data (uh4 i))<=(A.card:ℤ):=by
  have sep:(data.source.map jK).Separable:=
   (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
  calc
   _<= ∑ i:I,if 0<YQ2 data (uh4 i) then (1:ℤ) else 0:=by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with ht
    ·unfold YQ2
     exact_mod_cast rootMultiplicity_le_one_of_separable sep (uh4 i)
    exact le_of_not_gt ht
   _=_:=by rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaJoint62
section UnitBetaResult60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem z45 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik p r h l→
  r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:3<=l/\l<=4) (infty:3*A+8*R+S-8*U<=3*W-8):
 Rate.paid ulU 3997639 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (kRG level jl)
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
local notation "∂" => xmE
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
def level (F:NativeRootLevel data) (D₁:Lab data g):ℕ:=if 2<=F.j then D₁.j else 5
noncomputable def amount (F:NativeRootLevel data) (D₁:Lab data g) (x:L):ℤ:=
 if level F D₁<=4\/D₁.j<=1 then D₁.fee x else 0
theorem z3K {F:NativeRootLevel data} {D₁:Lab data g} {x:L}
 {k:ℕ} {a H ρ τ y t i m:ℤ}
 (B:Site k (level F D₁) a H ρ τ y t (D₁.fee x) i m):
 Site k (level F D₁) a H ρ τ y t (amount F D₁ x) i m:=by
 unfold amount
 split_ifs with hh
 ·exact B
 have h:¬level F D₁<=4:=fun u => hh (Or.inl u)
 exact ⟨B.kind,B.ha,B.ht,B.intt,B.nn,B.mn,B.one,B.two,B.node,B.low,B.mid,B.z,B.o,B.d,
  B.tri,B.out,(fun ek=>by
   obtain ⟨a1,a2,a3,a4,a5,_⟩:=B.extra ek
   exact ⟨a1,a2,a3,a4,a5,fun eq=>False.elim (h (by omega))⟩),
  fun e=>False.elim (h e),B.hit,by omega,by omega,fun e=>False.elim (h e),B.ext62,by omega,B.fresh1,by omega,B.node63,by omega,fun e=>False.elim (h e)⟩
theorem label (F:NativeRootLevel data) (D₁:Lab data g)
 (h:level F D₁<=4):2<=F.j/\level F D₁=D₁.j:=by
 unfold level at *
 split_ifs at *<;>omega
theorem po_node (P:Fld[X]) (i:I):
 po P (uh4 i)=(P.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 unfold po
 rw[show uh4 i=jK (BinaryIRSProfile.domain i) from rfl,
  ←eq_rootMultiplicity_map (jK).injective]
theorem grid (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0) (x:L) (h:level F D₁<=4):
 Floor60 (level F D₁) (zz (YPE D x) (YQ6 data x) (YPM data x) (YQ2 data x))
 (tt (po q x) (YPM data x) (YQ2 data x)) (D₁.fee x):=by
 obtain ⟨hf,e⟩:=label F D₁ h
 rw[e]
 exact lower F hf c qn D₁ x
theorem _P (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0):
 (∑ x∈uoo data,amount F D₁ x)<=0:=by
 by_cases h:level F D₁<=4\/D₁.j<=1
 ·simp only[amount,ite_eq_left h]
  apply D₁.sum
  intro x hx
  have miss (f:L[X]) (cover:f.roots.toFinset⊆uoo data):
    f.rootMultiplicity x=0:=by
   rw[←count_roots]
   exact Multiset.count_eq_zero.mpr (fun i=>hx (cover (Multiset.mem_toFinset.mpr i)))
  have empty:YPM data x=0:=by
   have no:¬0<YPM data x:=fun hp=>hx (by
    have u:=(YQe data x).mpr hp
    simp only[uoo,Finset.mem_union];tauto)
   have nn:0<=YPM data x:=Int.natCast_nonneg _
   omega
  rcases h with h|h
  ·have f:=grid F D₁ c qn x h
   rw[empty] at f
   unfold zz tt po YPE YQ2 YQ6 ord at f
   rw[miss,miss,miss,miss,miss] at f
   ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
    exact f.miss
   all_goals intro y hy;clear * - hy;simp only[uoo,Finset.mem_union];tauto
  have f:=kRJ c qn D₁ x
  rw[empty] at f
  unfold zz tt po YPE YQ2 YQ6 ord at f
  rw[miss,miss,miss,miss,miss] at f
  ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
   rcases (by omega:D₁.j=0\/D₁.j=1) with e|e
   ·simpa using f.first e
   ·simpa using f.second e
  all_goals intro y hy;clear * - hy;simp only[uoo,Finset.mem_union];tauto
 simp[amount,h]
end
section
structure Marks (F:NativeRootLevel data) (J J₄:Finset I):Prop where
 cap:∀ i,D.k i<=3
 prim:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
 hit:∀ i,((D.k i=1/\2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))\/
   (D.k i=2/\1<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))) →
    2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) →
    (if F.j<=2 then 16 else 32)<=q.rootMultiplicity (BinaryIRSProfile.domain i)->i∈J
 hit₄:∀ i,D.k i=1->2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)→
    2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)→
    (if F.j<=2 then 16 else 32)<=q.rootMultiplicity (BinaryIRSProfile.domain i)→
    (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0->i∈J₄
def mark (J:Finset I) (i:I):ℤ:=if i∈J then 1 else 0
def sample (F:NativeRootLevel data) (D₁:Lab data g) (x:L) (k:ℕ) (a b:ℤ):Prop:=
 Site k (level F D₁) (YPE D x) (YQ4 D x) (YQ6 data x) (YPM data x)
  (YQ2 data x) (tt (po q x) (YPM data x) (YQ2 data x)) (amount F D₁ x) a b
theorem atNode (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (i:I):
 sample F D₁ (uh4 i) (D.k i) (mark J i) (mark J₄ i):=by
 obtain ⟨liftY,_,_,_,row,av,aq,_⟩:=
  kHs data i ((M.cap i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
 have pos (hk:D.k i=3):YQ8 D i=1/\0<YQa data i:=
  YQx data G i hk (M.prim i)
 obtain ⟨hL,h0,h3,_⟩:=kHB row (M.cap i) pos av aq
 have one:=data.uCRh i liftY G.middle row
 have enter (ha:1<=((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ))
   (hh:1<=ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom))
   (ht:4<=(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)):
   (if F.j<=2 then 16 else 32)<=q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have sy:=row.source_order
  have wr:=row.wronskian_order
  split_ifs with sm
  ·clear * - ha hh ht sy wr;split_ifs at sy<;>omega
  have div:=(kHD F sm).trans (F.u45 (uh4 i))
  rw[YQc] at div
  unfold YQb at div
  clear * - ha hh ht sy wr div;split_ifs at sy<;>omega
 have check (ht:0<YPM data (uh4 i)):
   po Ndom (uh4 i)=YQ2 data (uh4 i):=by
  rw[po_node,kHy,(kHx i).2,Nat.cast_one]
  rw[YQc] at ht
  exact (row.source_order.trans (ite_eq_left ht)).symm
 have R:=fun h=>ready c G.qNonzero (uh4 i) h (check h)
 have fl:=grid F D₁ c G.qNonzero (uh4 i)
 unfold sample
 apply z3K
 simp only[YQf,YQg,YQc,kHy,po_node] at R fl ⊢
 rw[YQh D G.middle]
 refine kRF row (M.cap i) hL h0 h3 (fun hk=>(pos hk).1) av one (kRH G i liftY row) D₁
  (fun h=>(label F D₁ h).2) R fl (by unfold mark;split_ifs<;>decide)
  (by unfold mark;split_ifs<;>decide) ?_ ?_ ?_ ?_
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inl ⟨hk,by clear * - ha;omega⟩) (kHu i G.middle hh)
   (enter (by omega) hh ht)
  simp[mark,v]
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inr ⟨hk,by clear * - ha;omega⟩) (kHu i G.middle hh)
   (enter ha hh (by omega))
  simp[mark,v]
 ·intro hk ha hh ht hu
  have v:=M.hit₄ i hk (by clear * - ha;omega) (kHu i G.middle hh)
   (enter (by omega) hh ht) (u0 i hu)
  simp[mark,v]
 ·intro hk ha hh hu
  exact kRK i hk (M.prim i) (by clear * - ha;omega) (kHu i G.middle hh) (u0 i hu)
theorem outside (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) (x:L) (out:Outside x):
 sample F D₁ x 4 0 0:=by
 obtain ⟨liftY,_,row,aq⟩:=
  YKZ data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x out
 have aq':YPM data x=0->YQ6 data x<0 →
   YKP (YPE D x) (u2P D x) (YQ6 data x) (YQ2 data x):=by
  intro ht hr
  have av:(data.d.map jK).rootMultiplicity x=0:=by
   unfold YPM at ht;exact_mod_cast ht
  exact aq av hr
 obtain ⟨hD,ho,he⟩:=kHC row aq'
 have check (ht:0<YPM data x):po Ndom x=YQ2 data x:=by
  rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x out),Nat.cast_zero]
  exact (row.source_unit_at_denominator_root ht).symm
 unfold sample
 apply z3K
 rw[YQi D G.middle x out]
 exact kRC row aq' (kRL G x liftY row) hD ho (fun i j k=>(he i j k).1) (kRM G x liftY row) D₁ (fun h=>(label F D₁ h).2)
  (fun h=>ready c G.qNonzero x h (check h)) (grid F D₁ c G.qNonzero x)
end
section
theorem sum_node (D:ubN) (cap:∀ i,D.k i<=3) (w:Rate):
 (∑ i:I,w.node (D.k i))=w.z*D.n0+w.o*D.n1-w.v*D.n3:=by
 have hterm (i:I):w.node (D.k i) =
   (if D.k i=0 then w.z else 0)+(if D.k i=1 then w.o else 0)-
   (if 3<=D.k i then w.v else 0):=by
  have hi:=cap i
  simp only[Rate.node,show D.k i=3↔3<=D.k i by omega]
 have aq:(Finset.univ.filter fun i:I=> D.k i=0).card=D.n0:=by
  unfold ubN.n0;congr 1
 have aw:(Finset.univ.filter fun i:I=> D.k i=1).card=D.n1:=by
  unfold ubN.n1;congr 1
 have av:(Finset.univ.filter fun i:I=> 3<=D.k i).card=D.n3:=by
  unfold ubN.n3;congr 1
 simp_rw[hterm]
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,
  ←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,aq,aw,av]
 simp only[nsmul_eq_mul]
 ring
theorem sum_pen (D:ubN) (w:Rate):
 (∑ i:I,w.pen (D.k i) (YPE D (uh4 i)))=
  w.e*(ujU D).card:=by
 have pt (i:I):w.pen (D.k i) (YPE D (uh4 i))=
   if D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then w.e else 0:=by
  rw[YQf]
  have mult:=rootMultiplicity_pos (x:=BinaryIRSProfile.domain i) D.ucc
  unfold Rate.pen YQ8
  simp only[Polynomial.IsRoot] at mult
  have cond:1<=((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ) ↔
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
 (M:Marks F J J₄) (p0:S.P0=0) (aB:S.M21≠0):
 klJ F.order (level F D₁) (kHr D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨aC,aG,hsτ,aF,aD⟩:=kHt data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 refine ⟨(D.gj 2).natDegree,xdc data.R,∑ x∈s,YQ4 D x,∑ x∈s,YQ2 data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,max 0 (YPM data x-(F.order:ℤ)),∑ x∈s,amount F D₁ x,
  ⟨kHw data G M.cap,(kHv data G p0 aB).1,aF,he,kHz F,
   Int.natCast_nonneg _,_P F D₁ c G.qNonzero,YQm data G⟩,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*YPE D x+20*YQ6 data x-8*YPM data x)
   (YQ4 D x) (YPE D x) (YQ2 data x) (YPM data x)
   (max 0 (YPM data x-(F.order:ℤ))) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have aq:nodes ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have av:nodes ∪ ext=s:=Finset.union_sdiff_of_subset aq
 have aw:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(YPE D (uh4 i)%2)+w.pen (D.k i) (YPE D (uh4 i))<=
   cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
  test (atNode F D₁ c G M i) (F.u45 _)
 have hext (x:L) (hx:x∈ext):w.den*(YPE D x%2)<=cost x:=by
  have aA:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have h:=test (outside F D₁ c G x aA) (F.u45 x)
  simpa [Rate.pen,Rate.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 have all:
    (∑ x∈s,w.den*(YPE D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[←av,Finset.sum_union aw,Finset.sum_union aw,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[←Finset.mul_sum,aD] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
 rw[aC,aG,hsτ] at all
 exact all
theorem z3U (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0) (x:L)
 (m:0<YPM data x->po Ndom x=YQ2 data x) :
 EarlyInfo68 D₁.j (YPE D x) (YQ6 data x) (YPM data x) (YQ2 data x)
   (tt (po q x) (YPM data x) (YQ2 data x)) (amount F D₁ x):=by
 have eq (e:D₁.j<=1):amount F D₁ x=D₁.fee x:=by
  exact if_pos (Or.inr e)
 have f:=kRJ c qn D₁ x
 refine ⟨⟨?_,f.firstEven,?_,f.secondEven⟩,?_,?_⟩
 · intro h;rw[eq (by omega)];exact f.first h
 · intro h;rw[eq (by omega)];exact f.second h
 · intro level ht
   have hp:0<YPM data x:=by omega
   exact (ready c qn x hp (m hp)).jet74 D₁ level ht
 intro hr
 have r:=ready c qn x hr.1 (m hr.1)
 have b:=r.uB7r D₁ (Int.natCast_nonneg _) hr
 refine ⟨b.parity,?_,?_,b.shifted⟩
 · intro h;rw[eq (by omega)];exact b.first h
 · intro h;rw[eq (by omega)];exact b.second h
def z46 (p:Mix) (r:Rate) (h:ℤ) (l j:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m->h∣τ →
 kGp a H ρ τ ->EarlyInfo68 j a ρ τ y t φ →
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ h τ) φ+r.node k+(r.i*i+r.m*m)
def z47 (h:ℤ) (l j:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B/\
  ∀ (p:Mix) (r:Rate),z46 p r h l j→
   r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m
theorem z48 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (aC:S.M21≠0):
 z47 F.order (level F D₁) D₁.j (kHr D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨aD,aH,hsτ,aG,aF⟩:=kHt data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 refine ⟨(D.gj 2).natDegree,xdc data.R,∑ x∈s,YQ4 D x,∑ x∈s,YQ2 data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,ucQ F.order (YPM data x),∑ x∈s,amount F D₁ x,
  ⟨kHw data G M.cap,(kHv data G p0 aC).1,aG,he,ks5 F s,
   Int.natCast_nonneg _,_P F D₁ c G.qNonzero,YQm data G⟩,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*YPE D x+20*YQ6 data x-8*YPM data x)
   (YQ4 D x) (YPE D x) (YQ2 data x) (YPM data x)
   (ucQ F.order (YPM data x)) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have aq:nodes ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have aw:nodes ∪ ext=s:=Finset.union_sdiff_of_subset aq
 have aA:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(YPE D (uh4 i)%2)+w.pen (D.k i) (YPE D (uh4 i))<=
   cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
  test (atNode F D₁ c G M i) (F.u45 _) (by
   obtain ⟨_,_,_,_,_,_,_,h⟩:=kHs data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[YQf,YQg,YQc,YQh D G.middle]
   exact h) (z3U F D₁ c G.qNonzero _ (by
    intro ht
    have site:=atNode F D₁ c G M i
    unfold sample at site
    have hy:=site.node (M.cap i)
    rw[po_node,(kHx i).2,Nat.cast_one]
    exact (hy.trans (if_pos ht)).symm))
 have hext (x:L) (hx:x∈ext):w.den*(YPE D x%2)<=cost x:=by
  have av:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain ⟨_,_,_,_,aB⟩:=YKX data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x av
  have pole:kGp (YPE D x) (YQ4 D x) (YQ6 data x) (YPM data x):=by
   rw[YQi D G.middle x av]
   exact aB
  have site:=outside F D₁ c G x av
  have h:=test site (F.u45 x) pole (z3U F D₁ c G.qNonzero x (by
   intro ht
   rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x av),Nat.cast_zero]
   unfold sample at site
   exact ((site.out rfl).2.1 ht).symm))
  simpa [Rate.pen,Rate.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 have all:
    (∑ x∈s,w.den*(YPE D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[←aw,Finset.sum_union aA,Finset.sum_union aA,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[←Finset.mul_sum,aF] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
 rw[aD,aH,hsτ] at all
 exact all
theorem z49 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (aD:S.M21≠0) (five:F.j=5) (three:level F D₁=3):
 Rate.paid uka 4100977 (kHr D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨aF,aI,hsτ,aH,aG⟩:=kHt data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 have bnd:Bounds (kHr D) (D.gj 2).natDegree (xdc data.R)
  (∑ x∈s,YQ4 D x) (∑ x∈s,YQ2 data x) data.source.natDegree data.e.natDegree
  (∑ x∈s,max 0 (YPM data x-(F.order:ℤ))) (∑ x∈s,amount F D₁ x):=
  ⟨kHw data G M.cap,(kHv data G p0 aD).1,aH,he,kHz F,
   Int.natCast_nonneg _,_P F D₁ c G.qNonzero,YQm data G⟩
 have levelEq:(F.order:ℤ)=32:=by rw[NativeRootLevel.order,five];rfl
 let b:=mix15
 let w:=uka
 let cost (x:L):ℤ:=b.eval (8*YPE D x+20*YQ6 data x-8*YPM data x)
   (YQ4 D x) (YPE D x) (YQ2 data x) (YPM data x)
   (max 0 (YPM data x-(F.order:ℤ))) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have aq:nodes ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have av:nodes ∪ ext=s:=Finset.union_sdiff_of_subset aq
 have aw:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(YPE D (uh4 i)%2)+w.pen (D.k i) (YPE D (uh4 i))<=
   cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i)+1243302*YQ2 data (uh4 i):=
  K2Q (atNode F D₁ c G M i) (M.cap i) levelEq (F.u45 _) three (by
   obtain ⟨_,_,_,_,_,_,_,h⟩:=kHs data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[YQf,YQg,YQc,YQh D G.middle]
   exact h)
 have hext (x:L) (hx:x∈ext):w.den*(YPE D x%2)<=cost x:=by
  have aA:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain ⟨_,_,_,_,aC⟩:=YKX data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x aA
  have pole:kGp (YPE D x) (YQ4 D x) (YQ6 data x) (YPM data x):=by
   rw[YQi D G.middle x aA]
   exact aC
  exact K2U (outside F D₁ c G x aA) levelEq (F.u45 x) three pole
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 have aB:(∑ i:I,1243302*YQ2 data (uh4 i))=
   1243302*∑ i:I,YQ2 data (uh4 i):=by rw[Finset.mul_sum]
 have all:
    (∑ x∈s,w.den*(YPE D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card)+
     1243302*(∑ i:I,YQ2 data (uh4 i)):=by
  rw[←av,Finset.sum_union aw,Finset.sum_union aw,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   Finset.sum_add_distrib,hp,aB,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[←Finset.mul_sum,aG] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
 rw[aF,aI,hsτ] at all
 exact K2R bnd (z44 F five) all
end
section
section
def other (D:ubN):Prop:=
 283615*1000000<=1000000*kHr D+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
  1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)
private theorem a8 (F:NativeRootLevel data) (h:6<=F.j):(64:ℤ)∣(F.order:ℤ):=by
 have hh:64∣F.order:=by unfold NativeRootLevel.order;exact pow_dvd_pow 2 h
 exact_mod_cast hh
theorem choose (F:NativeRootLevel data) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (av:S.M21≠0) (no:¬other D):
 (F.j<=2/\(Rate.paid ulU 3997639
   (kHr D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card\/
   paid74
   (kHr D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card))\/
 (¬F.j<=2/\(Rate.paid tall 4087036
   (kHr D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card\/
   Rate.paid uka 4100977
   (kHr D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card)):=by
 obtain ⟨g,c,_⟩:=data.rootK_form
 obtain ⟨T⟩:=tower (alpha data) (temp data g)
 obtain ⟨A₁,R₁,H₁,Y₁,s₁,U₁,C₁,B₁,b₁,strong⟩:=z48 F T c G M p0 av
 have invoice₁:∀ (p:Mix) (r:Rate),uik p r F.order (level F T)→
    r.total (p.eval (8*A₁+20*R₁-8*(262144+U₁)) H₁ A₁ Y₁ (262144+U₁) C₁ B₁) D.n0 D.n1 D.n3
     (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=
   fun p r h=>strong p r (fun x dv _ _=>h x dv)
 by_cases sm:F.j<=1
 ·left
  have h:(F.order:ℤ)=1\/(F.order:ℤ)=2:=by
   unfold NativeRootLevel.order
   interval_cases F.j<;>decide
  refine ⟨by omega,?_⟩
  left
  exact K7M b₁ (fun p r g=>strong p r (fun x dv pole i=>g x dv pole.1 i)) h (by simp only[level,ite_eq_right (by omega:¬2<=F.j)])
 have cap:level F T<=4:=by rw[level,ite_eq_left (by omega:2<=F.j)];exact T.cap
 by_cases four:F.j=2
 ·left
  have h:(F.order:ℤ)=4:=by rw[NativeRootLevel.order,four];rfl
  refine ⟨by omega,?_⟩
  by_cases active:level F T<=2
  ·right
   rcases b₁.alt with h0|h1
   ·by_cases ll:level F T=0
    ·exact K5E b₁ invoice₁ h ll h0
    exact K7L b₁ invoice₁ h (by omega) h0
   by_cases ll:level F T=0
   ·exact K5D b₁ invoice₁ h ll h1
   exact K5C b₁ invoice₁ h (by omega) h1
  left
  rcases b₁.alt with h0|h1
  ·exact kRI b₁ invoice₁ h (by omega) h0
  exact z45 b₁ invoice₁ h (by omega) h1
 have notSmall:¬F.j<=2:=by omega
 right
 refine ⟨notSmall,?_⟩
 obtain ⟨A,R,H,Y₀,s,U,C₀,B,b,invoice⟩:=aggregate F T c G M p0 av
 have aq:(8:ℤ)∣(F.order:ℤ):=by
  have dd:8∣F.order:=by unfold NativeRootLevel.order;exact pow_dvd_pow 2 (by omega:3<=F.j)
  exact_mod_cast dd
 by_cases z:level F T=0
 ·left;exact klP b invoice aq z
 by_cases one:level F T=1
 ·left;exact klU b invoice aq one
 by_cases two:level F T=2
 ·left;exact klV b invoice aq two
 by_cases eight:F.j=3
 ·have h:(F.order:ℤ)=8:=by rw[NativeRootLevel.order,eight];rfl
  left;exact km3 b invoice h (by omega)
 by_cases lev:F.j=4
 ·have h:(F.order:ℤ)=16:=by rw[NativeRootLevel.order,lev];rfl
  left;exact km4 b invoice h (by omega)
 by_cases u:level F T=3
 ·by_cases five:F.j=5
  ·right;exact z49 F T c G M p0 av five u
  right;exact K2W b₁ (fun p r h=>strong p r (fun x dv pole _=>h x dv pole)) (a8 F (by omega)) u
 have fourL:level F T=4:=by omega
 by_cases five:F.j=5
 ·have h:(F.order:ℤ)=32:=by rw[NativeRootLevel.order,five];rfl
  left;exact K2V b₁ (fun p r h=>strong p r (fun x dv pole _=>h x dv pole)) h fourL
 right;exact K7N b₁ (fun p r h=>strong p r (fun x dv pole _=>h x dv pole)) (a8 F (by omega)) fourL
end
end
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaResult60
section UnitBetaClose62
section
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ucV ucZ ucK ubY ubQ
open ucb udR uby
open udD (G_val)
open udj (three)
open ucg (count ueQ)
open ucu (exceptionalCount)
open BetaKernel.NativeTypes
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem am {u₀ u₁:I->Fld} {q:ℕ}
  (f:Model u₀ u₁ q) (den:Fld[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den):
  (den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=by
 have part:=ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red
 have w:=part.2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 omega
private theorem uAhy {D:ubN} {p Q r:Fld[X]}
  (G:PlaceInputs D p Q r) (T:Finset I) (wf:D.W_F<=5634299+T.card)
  (ht:∀ i∈T,1<=Q.rootMultiplicity (BinaryIRSProfile.domain i))
  (J:Finset I) (sep:Disjoint J T) (b:ℕ)
  (many:∀ i∈J,b<=Q.rootMultiplicity (BinaryIRSProfile.domain i)):J.card*b<=1440000:=by
 have limits:=uj9 Q ((J∪T).map BinaryIRSProfile.domain)
 rw[Finset.sum_map,Finset.sum_union sep] at limits
 have low:=Finset.sum_le_sum (s:=J) (fun i hi=>many i hi)
 have high:=Finset.sum_le_sum (s:=T) (fun i hi=>ht i hi)
 rw[Finset.sum_const,nsmul_eq_mul] at low high
 have points:=le_trans (Nat.add_le_add low high) limits
 simp only[Nat.cast_id,mul_one] at points
 have qdeg:2*Q.natDegree<=(D.gj 2).natDegree+(D.gj 1).natDegree:=by
  rw[← natDegree_pow,G.qSquare]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have f2:=D.uh3 2
 have f1:=D.uh3 1
 change (D.gj 2).natDegree<=D.W_F+1-5242875 at f2
 change (D.gj 1).natDegree<=D.W_F+1-3145725 at f1
 omega
private def uAW0:J60.Rate:=⟨9094191,4546148,4508471,438750,236354,0,747290⟩
private def a7:J60.Rate:=⟨6285350,3000268,3972008,1001369,113186,281919,442562⟩
private theorem ao {w n₀ n₁ n₃ tau E f r:ℤ}
 (hn:0<=n₀) (hm:0<=n₁) (cap:n₃<=93013) (he:0<=E) (hf:0<=f) (hr:0<=r)
 (paid:J60.Rate.paid J60.tall 4087036 w n₀ n₁ n₃ tau E f r\/
       J60.Rate.paid J60.uka 4100977 w n₀ n₁ n₃ tau E f r):
 (tau<=260000/\J60.Rate.paid J60.tall 4087036 w n₀ n₁ n₃ tau E f r)\/
 J60.Rate.paid J60.uka 4100977 w n₀ n₁ n₃ tau E f r:=by
 rcases paid with h|h
 ·by_cases small:tau<=260000
  ·exact Or.inl ⟨small,h⟩
  right
  simp only[J60.Rate.paid,J60.tall,J60.uka] at h ⊢
  omega
 ·exact Or.inr h
theorem Kdz {u₀ u₁:I->Fld} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF) (wfHi:f.WF<=5666000) (height:mixed q f.F<=42*q)
  (cap: ∀ i,f.k i<=3)
  (aC:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=316179000+1210*count f.k 3)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (av:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (aw:exceptionalCount f+3*(three f).card<=279039)
  (deriv:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<332187001+1053*count f.k 3)
  (aG:count f.k 0+count f.k 1<=262533)
  (aB:exceptionalCount f+(three f).card<=279039)
  (aK:(three f).card<=93013)
  (den:Fld[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  {z:Fld} (d:NativeAt f z (P z) (Az z))
  (s:ubh d.D) (p0:s.P0=0) (aJ:s.M21≠0)
  {p Q r:Fld[X]} (data:NativeFlatBetaData s p Q r) (G:PlaceInputs d.D p Q r)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree) (no:¬J60.other d.D):
  YNB u₀ u₁ q S P Az
   (0x526f1e874dd20000*q-500000000*q-VSY q-YQG q):=by
 have capD: ∀ i,d.D.k i<=3:=fun i=> d.orders.symm ▸ cap i
 have sc:=ueQ d cap
 have aL:kHr d.D=(f.WF:ℤ)-5242874:=by
  unfold kHr;rw[d.weight]
 have aF:(d.D.n0:ℤ)=(count f.k 0:ℤ):=by exact_mod_cast sc.1
 have aD:(d.D.n1:ℤ)=(count f.k 1:ℤ):=by exact_mod_cast sc.2.1
 have aH:(d.D.n3:ℤ)=(count f.k 3:ℤ):=by exact_mod_cast sc.2.2.2
 have aA:(den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=am f den red
 have aq:(three f).card=count f.k 3:=rfl
 obtain ⟨F⟩:=YQq data
 let threshold:=if F.j<=2 then 16 else 32
 let chosen (U:Finset I):Finset I:=U.filter (fun i=>threshold<=Q.rootMultiplicity (BinaryIRSProfile.domain i))
 let J:=chosen (umK f)
 let J₄:=chosen (utI f)
 have threeQ (i:I) (hi:i∈three f):1<=Q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have k:d.D.k i=3:=by rw[d.orders];exact (Finset.mem_filter.mp hi).2
  obtain ⟨_,_,_,_,row,high,_,_⟩:=kHs data i ((capD i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
  have y:=row.source_order
  have h:=high k
  have w:=row.wronskian_order
  clear * - y h w;split_ifs at y<;>omega
 have w:d.D.W_F<=5634299+(three f).card:=by
  rw[d.weight,aq]
  have u:=aK;rw[aq] at u;clear * - deriv u;omega
 have budget (U:Finset I) (subU:U⊆umK f):
   (chosen U).card<=(if F.j<=2 then 2 else 1)*min 45000 U.card:=by
  have sub:(chosen U).card<=U.card:=Finset.card_le_card (Finset.filter_subset _ _)
  have sep:Disjoint (chosen U) (three f):=by
   refine Finset.disjoint_left.mpr ?_
   intro i hi ht
   have k:f.k i=3:=(Finset.mem_filter.mp ht).2
   rcases Finset.mem_union.mp (subU (Finset.mem_filter.mp hi).1) with a|a
   ·exact (by decide:(2:ℕ)≠3) ((ukj.mp a).1.symm.trans k)
   exact (by decide:(1:ℕ)≠3) ((uir.mp a).1.symm.trans k)
  have few:=uAhy G (three f) w threeQ (chosen U) sep threshold (fun i h=>(Finset.mem_filter.mp h).2)
  unfold threshold at few
  clear * - few sub;split_ifs at *<;>omega
 have b1:J.card<=(if F.j<=2 then 2 else 1)*(uhD f).card:=by
  rw[u2x];exact budget _ (Finset.Subset.refl _)
 have b2:J₄.card<=(if F.j<=2 then 2 else 1)*(uh6 f).card:=
  (budget (utI f) (fun _ h=>Finset.mem_union_right _ (Finset.mem_filter.mp h).1)).trans
   (Nat.mul_le_mul_left _ koc)
 have M:J60.Marks F J J₄:=by
  refine ⟨capD,d.primitiveFibre,?_,?_⟩
  ·intro i k b t
   refine Finset.mem_filter.mpr ⟨?_,t⟩
   rcases k with ⟨k,a⟩|⟨k,a⟩
   ·exact Finset.mem_union_right _ (ko7 d i k G.middle a (by clear * - b;omega))
   ·exact Finset.mem_union_left _ (ko8 d i k G.middle a b)
  exact fun i k a b t c=>Finset.mem_filter.mpr ⟨koa d i k G.middle a b c,t⟩
 have raw:=J60.choose F G M p0 aJ no
 have exc:(ujU d.D).card=exceptionalCount f:=by
  rw[urY,ucu.uss d]
  rfl
 rw[aL,aF,aD,aH,stable,exc] at raw
 rcases raw with ⟨sm,raw⟩|⟨sm,raw⟩
 ·rcases raw with raw|raw
  ·have common:J60.Rate.paid a7 3997639 ((f.WF:ℤ)-5242874)
     (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
     (uhD f).card (uh6 f).card:=by
    clear * - raw b1 b2 sm
    simp only[J60.Rate.paid,a7,J60.ulU,ite_eq_left sm] at raw b1 b2 ⊢
    omega
   have hpass:uADf.AffinePassFor f den.natDegree false:=
    uADf.uxc q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
     (by rw[← aq];exact_mod_cast aB) aA (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo av aq aw;omega) (by clear * - wfLo av aq aw;omega) (by simp only[J60.Rate.paid,a7] at common;clear * - common;omega)
   exact uADf.uzB hq f wfLo wfHi height den red cap aw (by clear * - aG;omega) S P Az native gap
    (uADf.uzX hq f wfLo height cap den red hpass)
  ·have common:J60.Rate.paid uAW0 4320667 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (uhD f).card (uh6 f).card:=by
    have sub:J.card<=(umK f).card:=Finset.card_le_card (Finset.filter_subset _ _)
    have sel:=u2x (f:=f)
    simp only[ite_eq_left sm] at b1 b2
    have aux:=raw (uhD f).card (by omega) (by omega)
    simp only[J60.Rate.paid,uAW0,J60.un9] at aux ⊢
    clear * - b2 aux;omega
   have hpass:uADO.AffinePassFor f den.natDegree false:=
    uADO.uxc q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
     (by rw[← aq];exact_mod_cast aB) aA (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo av aq aw;omega) (by clear * - wfLo av aq aw;omega)
     (by clear * - wfLo aC;omega) (by rw[u2x];exact_mod_cast min_le_left (45000:ℕ) (umK f).card) (by simp only[J60.Rate.paid,uAW0] at common;clear * - common;omega)
   exact uADO.uzB hq f wfLo wfHi height den red cap aw (by clear * - aG;omega) S P Az native gap
    (uADO.uzX hq f wfLo height cap den red hpass)
 ·have aI:(count f.k 3:ℤ)<=93013:=by
   clear * - aw aq
   omega
  rcases ao (Int.natCast_nonneg _) (Int.natCast_nonneg _) aI (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) raw with ⟨short72,raw⟩|raw
  ·have common:J60.Rate.paid J60.tall 4087036 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (uhD f).card (uh6 f).card:=by
    clear * - raw b1 b2 sm
    simp only[J60.Rate.paid,J60.tall,ite_eq_right sm] at raw b1 b2 ⊢
    omega
   have hpass:uADd.AffinePassFor f den.natDegree false:=
    uADd.uxc q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
     (by rw[← aq];exact_mod_cast aB) aA (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo av aq aw;omega) (by clear * - wfLo av aq aw;omega)
     (by clear * - wfLo aC;omega) (by rw[u2x];exact_mod_cast min_le_left (45000:ℕ) (umK f).card) short72 common
   exact uADd.uzB hq f wfLo wfHi height den red cap aw (by clear * - aG;omega) S P Az native gap
    (uADd.uzX hq f wfLo height cap den red hpass)
  ·have common:J60.Rate.paid J60.uka 4100977 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (uhD f).card (uh6 f).card:=by
    clear * - raw b1 b2 sm
    simp only[J60.Rate.paid,J60.uka,ite_eq_right sm] at raw b1 b2 ⊢
    omega
   have hpass:uARX.AffinePassFor f den.natDegree false:=
    uARX.uxc q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
     (by rw[← aq];exact_mod_cast aB) aA (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo av aq aw;omega) (by clear * - wfLo av aq aw;omega)
     (by clear * - wfLo aC;omega) (by rw[u2x];exact_mod_cast min_le_left (45000:ℕ) (umK f).card) common
   exact uARX.uzB hq f wfLo wfHi height den red cap aw (by clear * - aG;omega) S P Az native gap
    (uARX.uzX hq f wfLo height cap den red hpass)
end ProximityPrize.SubmissionBinaryLower.ufn
end
end UnitBetaClose62
end ProofsBetaClose62
