import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
/-! An independent interpolation plan for the logarithmic branch with a fourth-power numerator.
At each regular site we keep the exact mixed-height width for every ordinate. -/
namespace ProximityPrize.SubmissionBinaryLower.uAQ4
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
private theorem uwF:affineMoments 1048575 2510 13719 2511 = ![3153816,5277385440,0,5533731799055280,10418633544671328420,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2510 13719 13719 = ![31291500,233600625060,0,244947737477836380,2262004442123222481600,0,0,0]:=by
 apply udB 1048575 2510 13719 2511 5604 0 2510 0 2511 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2510 13719 13720 = ![31294010,233635059750,0,244983844829754335,2262499798884184906245,0,0,0]:=by
 rw[show (13720:ℕ)=13719+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2510 13719 16230 = ![34444060,279487712140,2637116440,293063784538514500,2963515497667451274100,41407005918785664220,39488840457600,3310240017240]:=by
 apply udB 1048575 2510 13719 13720 1255 1 2510 2 2508 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2509 13715 2510 = ![3151305,5271082830,0,5527123042925835,10402045566786421470,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2509 13715 13716 = ![31272762,233406405544,0,244744083786419542,2259622223758989599419,0,0,0]:=by
 apply udB 1048575 2509 13715 2510 5603 0 2509 0 2510 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2509 13715 16224 = ![34420302,279208883034,2633966390,292771411355711052,2959662137796996558264,41345116425173899195,39429817973260,3304968934410]:=by
 apply udB 1048575 2509 13715 13716 1254 1 2508 2 2508 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2509 13715 16225 = ![34420302,279208883034,2633966390,292771411355711052,2959662137796996558264,41345116425173899195,39429817973260,3304968934410]:=by
 rw[show (16225:ℕ)=16224+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1493,10886949401,149,92,428153,15343481084,(if q=1 then 26228333333 else 44786023044),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4593 23759 25346414065 391079986 q (386820022*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uqL:rankKerD 4593 2510=41133755091∧localMoment 4593 2510=163832390029918:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 4593 2509=41121034484∧localMoment 4593 2509=163765151234692:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 4924 2510=47999897945∧localMoment 4924 2510=201480698365725:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAHR:rankKerD 4592 2509=41101131012∧localMoment 4592 2509=163659292075833:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 4922 2509=47941733187∧localMoment 4922 2509=201155176263573:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 5712 2510=66559570143∧localMoment 5712 2510=313583537770277:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 5710 2509=66487091365∧localMoment 5710 2509=313129246744205:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 5447 2510=59970113268∧localMoment 5447 2510=272153336694772:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 5444 2509=59878407150∧localMoment 5444 2509=271596447913185:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQ4
namespace ProximityPrize.SubmissionBinaryLower.uAQ4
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
private theorem ufr:(∑ i∈Finset.range 331,((2510:ℤ)+2*i+1))=940371:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 331,((2510:ℤ)+2*i+1)*(2*(i:ℤ)+16229+5*i+1))=16390658255:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ud2 (Fin n) 2510 16229 T H (fun _=> 331)):ℤ) -
   Fintype.card (ud7 (Fin n) 2510 16229 T H (fun _=> 331) (fun _=> 2)) ≤
   n*(1880742*((T:ℤ)+1)+16390658255*H):=by
 have single:
   (∑ i:Fin 331,(((ugH 2510 16229 T H i.val).card:ℤ)-(ugN 2510 16229 T H 2 i.val).card)) ≤
    1880742*((T:ℤ)+1)+16390658255*H:=by
  have hsum:(∑ i∈Finset.range 331,((2510:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(16229+5*(i:ℤ)+1)*H)) =
    1880742*((T:ℤ)+1)+16390658255*H:=by
   have hsplit:(∑ i∈Finset.range 331,((2510:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(16229+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 331,((2510:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 331,((2510:ℤ)+2*i+1)*(2*(i:ℤ)+16229+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤16229+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2510:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2510 16229 T H (fun _=> 331)):ℤ) =
   (n:ℤ)*(∑ i:Fin 331,((ugH 2510 16229 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2510 16229 T H (fun _=> 331) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 331,((ugN 2510 16229 T H 2 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)

noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(4593*A+1119*(regular f).card+854*(three f).card+331*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4593+(if i∈regular f then 1119 else 0)+(if i∈three f then 854 else 0)+(if i∈excTwo f then 331 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1119 else 0)+(if i∈excTwo f then 331 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (18259494695:ℤ)-2238*(n₀+n₁)+(-530)*n₃-1576*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2510:ℤ)*(T+1)-q*(localMoment m 2510) -
  ((rankKerD (m-k) 2509:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2509))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=386714602*q
 (W+1)*((T+1)*34444060-q*279487712140-h*2637116440) -
  (T+1)*293063784538514500+q*2963515497667451274100+h*41407005918785664220 -
  tau*((T+1)*2637116440-q*39488840457600-h*3310240017240)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=386714602*q
 (W-WF+2)*((T-H+1)*34420302-q*279208883034-h*2633966390) -
  (T-H+1)*292771411355711052+q*2959662137796996558264+h*41345116425173899195 -
  tau*((T-H+1)*2633966390-q*39429817973260-h*3304968934410)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=386714602*q
 n₀*localCost q T H 4593 0 +
 n₁*localCost q T H 4593 1 +
 nₑ*localCost q T H 4924 2 +
 nᵣ*localCost q T H 5712 2 +
 n₃*localCost q T H 5447 3 +
 nᵣ*((feeRows 5712 2510 1119 13719)*((T:ℤ)+2510*H+1)-137632184570*q) +
 nₑ*(1880742*((T:ℤ)+1)+16390658255*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(13719+2510)+2510*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(13719+2510-5)+2509*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (width:0≤1242171020-1*t-2238*n₀-2238*n₁-530*n₃-1576*E-2510*tau)
  (row:1≤-287850341906058+1000000000*t+2312719386*n₀+1156215107*n₁-1097861693*n₃+19751674*E-91522917*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,width]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,width]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    uqL.1,uqL.2,
    uqK.1,uqK.2,
    uqM.1,uqM.2,
    uAHR.1,uAHR.2,uqJ.1,uqJ.2,
    uqQ.1,uqQ.2,
    uqP.1,uqP.2,
    uqO.1,uqO.2,
    uqN.1,uqN.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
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
  ((2*(4593*1476820+1119*nr+854*n₃+331*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(4593*1476820+1119*nr+854*n₃+331*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*4593 else 0) +
    (if i∈regular f then 2*1119 else 0) +
    (if i∈three f then 2*854 else 0) +
    (if i∈excTwo f then 2*331 else 0):=by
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
  (by omega:2*(4593*1476820+1119*r+854*t+331*e)-1 <
   a*(2*4593)+r*(2*1119)+t*(2*854)+e*(2*331)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (4593+r+t+e) k 2510≤l+2*r):
  (2*4593:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2510*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf≤5667430) (h2:ne+3*nt≤282503)
  (h3:w+2*1119*nr≤2*(4593*1476820+1119*nr+854*nt+331*ne)-1+2510*(wf-1048574)):
  w≤25346414065:=by

 have hh:wf-1048574≤4618856:=by clear * - h1;omega
 have aux:∀ (y v z:ℕ),0<z→y≤z-1+v→y+1≤z+v:=by intros;omega
 have step:=aux _ _ (2*(4593*1476820+1119*nr+854*nt+331*ne)) (Nat.mul_pos (by decide) (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _) _)) h3
 linarith only[step,h2,hh,Nat.zero_le nt]
private theorem ufw {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5667430) (charge:(excTwo f).card+3*(three f).card≤282503)
  (wt:ubm Q wY+2*1119*(regular f).card≤weight f+2510*(f.WF-(wY-1))):
  ubm Q wY≤25346414065:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476820:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤282503)
  (wt:ubm Q wY+2*1119*(regular f).card≤weight f+2510*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2510≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2238 else 0))
  (gapHi:G_val f.WF f.k Az<81301):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4593:ℤ)*((Az.card:ℤ)-(A:ℤ))≤391079986:=by
 classical
 have site (i:I):
   (9186:ℤ)+(if i∈three f then (1708:ℤ) else 0)+(if i∈excTwo f then (662:ℤ) else 0)+2510*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1119 else 0) (if i∈three f then 854 else 0)
   (if i∈excTwo f then 331 else 0)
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
 have wI:(ubm Q wY:ℤ)+2238*((regular f).card:ℤ) ≤
   2*(4593*1476820+1119*((regular f).card:ℤ)+854*((three f).card:ℤ)+331*((excTwo f).card:ℤ))-1+2510*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(4593*1476820+1119*(regular f).card+854*(three f).card+331*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(4593*1476820+1119*r+854*t+331*e))) _ _ _
  have hW:(weight f:ℤ)=2*(4593*1476820+1119*((regular f).card:ℤ)+854*((three f).card:ℤ)+331*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476820:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤81300:=by omega
 have hEC:((excTwo f).card:ℤ)≤282503:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(4593:ℤ)*((Az.card:ℤ)-(1476820:ℕ))≤(391079986:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 4593 0 +
   (count f.k 1:ℤ)*localCost q T H 4593 1 +
   (exceptionalCount f:ℤ)*localCost q T H 4924 2 +
   ((regular f).card:ℤ)*localCost q T H 5712 2 +
   (count f.k 3:ℤ)*localCost q T H 5447 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 4593 0 else 0) +
   (if i∈s1 then localCost q T H 4593 1 else 0) +
   (if i∈s2e then localCost q T H 4924 2 else 0) +
   (if i∈s2r then localCost q T H 5712 2 else 0) +
   (if i∈s3 then localCost q T H 5447 3 else 0):=by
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=5712∧missDepth f i=1119:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=331:=by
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
  primaryDepth f i≤6897:=by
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
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤386714602*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf≤5667430):
  wf≤2*(4593*1476820+1119*r+854*t+331*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(13719+2510)+h*2510≤386714602*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(13719+2510-5)+h*2509≤386714602*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤6897):
  q*(2510+2*pd)≤386714602*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤6897):
  q*(2509+2*(pd-k))≤386714602*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤386714602*q+2510*H):d≤386820022*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n→ℕ) (s v J q T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.TightTests (a j) s v J q T)) =
  n*Fintype.card (ubo.TightTests b s v J q T):=by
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
 let T:=386714602*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤282503:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  omega
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476820:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(13719+2510)+2510*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1476820:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(13719+2510-5)+2509*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(13719+2510)+h*2510≤T+1:=ugw hq height hseed
 have cr:q*(13719+2510-5)+h*2509≤T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2510 q T 13719 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 2510 q T 13719 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2510 q T 13719 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2509 q (T-H) 13715 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 2509 q (T-H) 13715 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2509 q (T-H) 13715 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2510 q T 13719 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2509 q (T-H) 13715 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2510 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2509 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2510+2*primaryDepth f i)≤T+1:=ugp hq hd
  have r2:q*(2509+2*(primaryDepth f i-f.k i))≤T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2510 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2509 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2509 q (T-H) 13715 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*((feeRows 5712 2510 1119 13719)*((T:ℤ)+2510*H+1)-137632184570*q) +
    (exceptionalCount f:ℤ)*(1880742*((T:ℤ)+1)+16390658255*H)) <
   rectangleDimension 1048575 (weight f) 2510 q T 13719 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 5712 2510 1119 13719 q (T+2510*H)):ℤ) =
   (feeRows 5712 2510 1119 13719:ℤ)*((T:ℤ)+2510*H+1)-137632184570*q:=by
  have hc:q*(13719+4*2510)≤T+2510*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 5712 2510 1119 13719 q (T+2510*H) (by decide) (by decide) hc
  have tm:ubo.usd 5712 2510 1119 13719=825793107420:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 5712 2510 1119 13719 q (T+2510*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2510 q T)) +
    (regular f).card*Fintype.card (ubo.TightTests 5712 2510 1119 13719 q (T+2510*H)) +
    Fintype.card (ud2 (Fin (excTwo f).card) 2510 16229 T H (fun _=> 331)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2509 q (T-H) 13715 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2510 q T 13719 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2509 q (T-H))) +
    Fintype.card (ud7 (Fin (excTwo f).card) 2510 16229 T H (fun _=> 331) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2510 q T)) +
    (∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 2510 1119 13719 q (T+2510*H))) +
    Fintype.card (ud2 (Fin (excTwo f).card) 2510 16229 T H (fun _=> 331)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2509 q (T-mixed q f.F) 13715 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2510 q T 13719 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2509 q (T-H))) +
    Fintype.card (ud7 (Fin (excTwo f).card) 2510 16229 T H (fun _=> 331) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 2510 1119 13719 q (T+2510*H))) =
    (regular f).card*Fintype.card (ubo.TightTests 5712 2510 1119 13719 q (T+2510*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2509 q (T-mixed q f.F) 13715 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2509 q (T-H) 13715 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1119:ℕ)=1119:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1119=missDepth f i)∨(∃ j,e j=i∧331=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uAFu
  (J:=13719) (JB:=16229) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1119 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1119) (fun _=> 331) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤386820022*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤282503:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY≤25346414065:=ufw hi hcharge wt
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
    2*(4593:ℤ)*((Az z).card-(A:ℤ))≤391079986:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 4593 23759 (386820022*q) 25346414065 391079986
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
