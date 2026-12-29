import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
import ProximityPrize.SubmissionBinaryLower.NewTail711
import ProximityPrize.SubmissionBinaryLower.OuterStable72
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.uu8
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open ueX (uj1)
private theorem uDca:affineMoments 1048575 3288 20239 3289=![5410405,11859607760,0,0x2c2e2fe8ab1ec8,0x1a99ff50b3a894a42,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAmB:affineMoments 1048575 3288 20239 20239=![61150480,667557984260,0,0x9b6d8355c1baed4,0x203f8bc945d333e786e,0,0,0]:=by
 apply udB 1048575 3288 20239 3289 8475 0 3288 0 3289 0 0 (by decide) _ _ uDca
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAmC:affineMoments 1048575 3288 20239 20240=![61153768,667624530092,0,0x9b717abe251d178,0x2040c55dfb9c51b1c0a,0,0,0]:=by
 rw[show (20240:ℕ)=20239+1 by decide,momentsNext,uAmB]
 decide +kernel
theorem ufc:affineMoments 1048575 3288 20239 23528=![66559240,782952977400,5927099500,0xb64b9557ab71a08,0x29019d6f72f88cc5d30,0x75f71487e945d90b6,0x75f71cbc0a00,9745632676780]:=by
 apply udB 1048575 3288 20239 20240 1644 1 3288 2 3286 2 (-2) (by decide) _ _ uAmC
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfM:affineMoments 1048575 3287 20235 3288=![5407116,11848793528,0,0x2c23dfb822a36c,0x1a91b7f1be198e4a2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAax:affineMoments 1048575 3287 20235 20236=![61123666,667159000590,0,0x9b55bb558cd535c,0x20395ec50fed10d9a64,0,0,0]:=by
 apply udB 1048575 3287 20235 3288 8474 0 3287 0 3288 0 0 (by decide) _ _ uBfM
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAaz:affineMoments 1048575 3287 20235 23522=![66525850,782393887858,5921694028,0xb62a42528eb28a8,0x28f7f0e490cd123c896,0x75d555a06d9fb8fee,0x75d55dd23038,9733783883252]:=by
 apply udB 1048575 3287 20235 20236 1643 1 3286 2 3286 2 (-2) (by decide) _ _ uAax
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3287 20235 23523=![66525850,782393887858,5921694028,0xb62a42528eb28a8,0x28f7f0e490cd123c896,0x75d555a06d9fb8fee,0x75d55dd23038,9733783883252]:=by
 rw[show (23523:ℕ)=23522+1 by decide,momentsNext,uAaz]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1034,11054419322,209,132,428033,10625570753,(if q=1 then 21677892923 else 38044117900),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 6991 33391 36099556088 270602400 q (558560656*q)
  (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA7H:rankKerD 6991 3288=128868654080/\localMoment 6991 3288=753978281657102:=
 Guard77.readRank (by decide +kernel)
theorem uA7F:rankKerD 6990 3287=128796793591/\localMoment 6990 3287=753423247361660:=
 Guard77.readRank (by decide +kernel)
theorem uA7G:rankKerD 6991 3287=128837355588/\localMoment 6991 3287=753744553882238:=
 Guard77.readRank (by decide +kernel)
theorem uA7E:rankKerD 6989 3287=128756238169/\localMoment 6989 3287=753102032759582:=
 Guard77.readRank (by decide +kernel)
theorem uA75:rankKerD 8376 3288=191374468600/\localMoment 8376 3288=0x4982b227e2b32:=
 Guard77.readRank (by decide +kernel)
theorem uA74:rankKerD 8374 3287=191227109139/\localMoment 8374 3287=0x496f7c8779274:=
 Guard77.readRank (by decide +kernel)
theorem uA73:rankKerD 8343 3288=189738440668/\localMoment 8343 3288=0x48a5fb96bf25e:=
 Guard77.readRank (by decide +kernel)
theorem uA72:rankKerD 8340 3287=189542520166/\localMoment 8340 3287=0x488c4a43bd8be:=
 Guard77.readRank (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uu8
end
section
namespace ProximityPrize.SubmissionBinaryLower.uu8
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
def affineWeight (n₀ n₁ n₃ E N:ℤ):ℤ:=
 26456889719-2770*(n₀+n₁)-66*n₃-2770*E+0*N
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3288:ℤ)*(T+1)-q*(localMoment m 3288) -
  ((rankKerD (m-k) 3287:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 3287))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=558422560*q
 (W+1)*((T+1)*66559240-q*782952977400-h*5927099500) -
  (T+1)*0xb64b9557ab71a08+q*0x29019d6f72f88cc5d30+h*0x75f71487e945d90b6 -
  tau*((T+1)*5927099500-q*0x75f71cbc0a00-h*9745632676780)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=558422560*q
 (W-WF+2)*((T-H+1)*66525850-q*782393887858-h*5921694028) -
  (T-H+1)*0xb62a42528eb28a8+q*0x28f7f0e490cd123c896+h*0x75d555a06d9fb8fee -
  tau*((T-H+1)*5921694028-q*0x75d55dd23038-h*9733783883252)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N:ℤ):ℤ:=
 let T:ℕ:=558422560*q
 n₀*localCost q T H 6991 0 +
 n₁*localCost q T H 6991 1 +
 (E-N)*localCost q T H 6991 2 +
 N*localCost q T H 6991 2 +
 nᵣ*localCost q T H 8376 2 +
 n₃*localCost q T H 8343 3 +
 nᵣ*((feeRows 8376 3288 1385 20239)*((T:ℤ)+3288*H+1)-330824058360*q) +
 N*(0*((T:ℤ)+1)+0*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E N
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*23527+3288*tau<=affineWeight n₀ n₁ n₃ E N/\
 1048575*23522+3287*tau<=affineWeight n₀ n₁ n₃ E N-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
 (ec:E+3*n₃<=285962) (small:0<=N) (nt:N<=285962)
 (cap1:n₁<=426756) (capz:tau<=426756)
 (room:0<=(1787065694:ℤ)-t-3288*tau+0*N-2770*n₀-2770*n₁-66*n₃-2770*E)
 (row:293775836473<=1000000*t+2438450*n₀+1219161*n₁-1153087*n₃-81240*tau+0*N):
 udx q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;(clear * - room ec ht;omega)
 ·unfold affineWeight;(clear * - room ec hz;omega)
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    uA7H.1,uA7H.2,uA7F.1,uA7F.2,uA7G.1,uA7G.2,uA7E.1,uA7E.2,uA75.1,uA75.2,uA74.1,uA74.2,uA73.1,uA73.2,uA72.1,uA72.2] <;>
   (clear * - ec cap1 capz row hn0 hn1 hv he hz room ht;omega)
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
 (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
 (t n₀ n₁ n₃ E tau N:ℤ) (pass:udx q t n₀ n₁ n₃ E tau N):
 0 < rawMargin q H h t n₀ n₁ n₃ E tau N:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N=
  (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N +
  ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N +
  (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=by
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
end ProximityPrize.SubmissionBinaryLower.uu8
end
section
namespace ProximityPrize.SubmissionBinaryLower.uu8
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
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
theorem ue9 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=(uc1.exceptions f).card:=rfl
theorem ud4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
theorem uoc {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):udc f ⊆ excTwo f:=by
 intro i hi
 obtain ⟨k,ex,_⟩:=ukj.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩
theorem u87 (w₀ n:ℕ):
 (∑ j∈Finset.range n,(((w₀:ℤ)+2*j+1)))=(n:ℤ)*(w₀+n):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
theorem u86 (w₀ J₀ n:ℕ):
 (∑ j∈Finset.range n,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=
  (n:ℤ)*(w₀+n)*(J₀+1)+(n:ℤ)*(n-1)*(3*(w₀:ℤ)+1+4*n):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
theorem u82 (w₀ J₀:ℕ) (hj:1<=J₀) {U:Type} (E:Finset U) (T H:ℕ) (ht:H<=T) (b:ℕ) (cost extra:ℤ)
 (cs:(b:ℤ)*(w₀+b)=cost) (es:(b:ℤ)*(w₀+b)*(J₀+1)+(b:ℤ)*(b-1)*(3*(w₀:ℤ)+1+4*b)=extra):
  (Fintype.card (ud2 ↥(E) w₀ J₀ T H (fun _=>b)):ℤ) -
   Fintype.card (ud7 ↥(E) w₀ J₀ T H (fun _=>b) (fun _=>1))<=
   ((E).card:ℤ)*(cost*((T:ℤ)+1)+extra*H):=by
 have single:
  (∑ i:Fin b,(((ugH w₀ J₀ T H i.val).card:ℤ)-(ugN w₀ J₀ T H 1 i.val).card))<=
   cost*((T:ℤ)+1)+extra*H:=by
  have c:(∑ j∈Finset.range b,((w₀:ℤ)+2*j+1))=cost:=by rw[u87,cs]
  have d:(∑ j∈Finset.range b,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=extra:=by rw[u86,es]
  rw[<- c,<- d,<- Fin.sum_univ_eq_sum_range,<- Fin.sum_univ_eq_sum_range,
   Finset.sum_mul,Finset.sum_mul,<- Finset.sum_add_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=J₀+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have h0:0<=((w₀:ℤ)+2*(i:ℕ)+1)*H:=by positivity
  linarith only[h0]
 have all:=(mul_le_mul_of_nonneg_left single (Int.ofNat_zero_le (E).card))
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,
  Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_sum,Nat.cast_mul]
 rw[Finset.sum_sub_distrib,mul_sub] at all
 exact all
theorem tail_debt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 ↥(udc f) 3288 23527 T H (fun _=>0)):ℤ) -
  Fintype.card (ud7 ↥(udc f) 3288 23527 T H (fun _=>0) (fun _=>1))<=
  ((udc f).card:ℤ)*(0*((T:ℤ)+1)+0*H):=by
 exact u82 3288 23527 (by decide) (udc f) T H ht 0 _ _ (by norm_num) (by norm_num)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(6991*A+1385*(regular f).card+1352*(three f).card+0*(udc f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 6991+(if i∈regular f then 1385 else 0)+(if i∈three f then 1352 else 0)+(if i∈udc f then 0 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1385 else 0)+(if i∈udc f then 0 else 0)
theorem uf1 (nr n₀ n₁ n₃ E N:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
 ((2*(6991*1476740+1385*nr+1352*n₃+0*N)-1:ℕ):ℤ)=
  affineWeight n₀ n₁ n₃ E N:=by
 have po:1<=2*(6991*1476740+1385*nr+1352*n₃+0*N):=by omega
 zify [po];unfold affineWeight;omega
theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
 weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
  (if i∈Az then 2*primaryDepth f i else 2*missDepth f i)=
   (if i∈Az then 2*6991 else 0) +
   (if i∈regular f then 2*1385 else 0) +
   (if i∈three f then 2*1352 else 0) +
   (if i∈udc f then 2*0 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈udc f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈udc f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476740:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476740<=a)=>
  (by omega:2*(6991*1476740+1385*r+1352*t+0*e)-1 <
   a*(2*6991)+r*(2*1385)+t*(2*1352)+e*(2*0)))
  Az.card (regular f).card (three f).card (udc f).card many
theorem order_at (k r t e l:ℕ) (hk:k<=3)
 (eq:resultantOrder (6991+r+t+e) k 3288<=l+2*r):
 (2*6991:ℤ)+2*(t:ℤ)+2*(e:ℤ)+3288*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5669630) (h2:ne<=285962/\nt<=95320)
 (h3:w+2*1385*nr<=2*(6991*1476740+1385*nr+1352*nt+0*ne)-1+3288*(wf-1048574)):
 w<=36099556088:=by
 have up:wf-1048574<=4621056:=Nat.sub_le_sub_right h1 1048574
 have top:w+2*1385*nr<=2*(6991*1476740+1385*nr+1352*nt+0*ne)+3288*4621056:=
  h3.trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left 3288 up))
 linarith only [top,h2.1,h2.2]
theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 (hi:f.WF<=5669630) (charge:(udc f).card<=285962/\(three f).card<=95320)
 (wt:ubm Q wY+2*1385*(regular f).card<=weight f+3288*(f.WF-(wY-1))):
 ubm Q wY<=36099556088:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476740:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (hexc:(udc f).card<=285962)
 (wt:ubm Q wY+2*1385*(regular f).card<=weight f+3288*(f.WF-(wY-1)))
 (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 3288<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2770 else 0))
 (gapHi:G_val f.WF f.k Az<82301):
 (ubm Q wY:ℤ) -
  (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(6991:ℤ)*((Az.card:ℤ)-(A:ℤ))<=270602400:=by
 classical
 have site (i:I):
  (13982:ℤ)+(if i∈three f then (2704:ℤ) else 0)+(if i∈udc f then (0:ℤ) else 0)+3288*(2*(f.k i:ℤ)-1)<=
   lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1385 else 0) (if i∈three f then 1352 else 0)
   (if i∈udc f then 0 else 0)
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
 have wI:(ubm Q wY:ℤ)+2770*((regular f).card:ℤ)<=
  2*(6991*1476740+1385*((regular f).card:ℤ)+1352*((three f).card:ℤ)+0*((udc f).card:ℤ))-1+3288*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(6991*1476740+1385*(regular f).card+1352*(three f).card+0*(udc f).card):=
   (fun r t e=>(by omega:1<=2*(6991*1476740+1385*r+1352*t+0*e))) _ _ _
  have hW:(weight f:ℤ)=2*(6991*1476740+1385*((regular f).card:ℤ)+1352*((three f).card:ℤ)+0*((udc f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476740:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82300:=by omega
 have hEC:((udc f).card:ℤ)<=285962:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az ∩ udc f).card:ℤ):=by positivity
 change _-_+2*(6991:ℤ)*((Az.card:ℤ)-(1476740:ℕ))<=(270602400:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
theorem ugm {u₀ u₁:I->K} {q:ℕ}
 (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 (∑ i:I,localCost q T H (primaryDepth f i) (f.k i))=
  (count f.k 0:ℤ)*localCost q T H 6991 0 +
  (count f.k 1:ℤ)*localCost q T H 6991 1 +
  ((exceptionalCount f:ℤ)-(udc f).card)*localCost q T H 6991 2 +
  ((udc f).card:ℤ)*localCost q T H 6991 2 +
  ((regular f).card:ℤ)*localCost q T H 8376 2 +
  (count f.k 3:ℤ)*localCost q T H 8343 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
  localCost q T H (primaryDepth f i) (f.k i)=
  (if i∈s0 then localCost q T H 6991 0 else 0) +
  (if i∈s1 then localCost q T H 6991 1 else 0) +
  (if i∈s2e then localCost q T H 6991 2 else 0) +
  (if i∈udc f then localCost q T H 6991 2-localCost q T H 6991 2 else 0) +
  (if i∈s2r then localCost q T H 8376 2 else 0) +
  (if i∈s3 then localCost q T H 8343 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉excTwo f):i∉udc f:=fun hi=>ne (uoc f hi)
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈udc f<;>simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth,hx]<;>ring
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];unfold count;ring
theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
 (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
theorem uex (S:Finset I):
 ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈regular f):f.k i=2/\
 evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=8376/\missDepth f i=1385:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ udc f:=fun he=>fibre.2 (Finset.mem_filter.mp (uoc f he)).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈udc f):f.k i=2/\exceptional f i/\missDepth f i=0:=by
 have fibre:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
 primaryDepth f i<=9728:=by
 unfold primaryDepth;split_ifs<;>omega
theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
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
theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=558422560*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugy {wf r t e:ℕ} (h:wf<=5669630):
 wf<=2*(6991*1476740+1385*r+1352*t+0*e)-1:=by omega
theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(20239+3288)+h*3288<=558422560*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(20239+3288-5)+h*3287<=558422560*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=9728):
 q*(3288+2*pd)<=558422560*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=9728):
 q*(3287+2*(pd-k))<=558422560*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
 (h1:d<=558422560*q+3288*H):d<=558560656*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (GradedSlots w W₁ s q T J d h₀)=
 Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
 (same: ∀j,a j=b):
 (∑j,Fintype.card (ubo.TightTests (a j) s v J q T))=
 n*Fintype.card (ubo.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
end ProximityPrize.SubmissionBinaryLower.uu8
end
section
namespace ProximityPrize.SubmissionBinaryLower.uu8
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (hexc:(udc f).card<=285962)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card):
 FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=558422560*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (udc f).card:=by
  unfold weight;have hA:A=1476740:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 have roomS:1048575*(20239+3288)+3288*d.natDegree<=weight f:=by
  have:=pass.1;rw[<- hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476740:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(20239+3288-5)+3287*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(20239+3288)+h*3288<=T+1:=ugw hq height hseed
 have cr:q*(20239+3288-5)+h*3287<=T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 3288 q T 20239 d.natDegree h 1<=
  2*(Fintype.card (GradedSlots wY (weight f) 3288 q T 20239 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 3288 q T 20239 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 3287 q (T-H) 20235 d.natDegree h):ℤ)<=
  rectangleDimension 1048575 (weight f-f.WF) 3287 q (T-H) 20235 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 3287 q (T-H) 20235 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 3288 q T 20239 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 3287 q (T-H) 20235 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i)=
  (Fintype.card (Seeds (primaryDepth f i) 3288 q T):ℤ) -
   Fintype.card (Seeds (primaryDepth f i-f.k i) 3287 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(3288+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(3287+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 3288 q T r1
  have b:=udb (primaryDepth f i-f.k i) 3287 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 3287 q (T-H) 20235 d.natDegree h 2 +
  2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
   ((regular f).card:ℤ)*((feeRows 8376 3288 1385 20239)*((T:ℤ)+3288*H+1)-330824058360*q)+
   ((udc f).card:ℤ)*(0*((T:ℤ)+1)+0*H)) <
  rectangleDimension 1048575 (weight f) 3288 q T 20239 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 8376 3288 1385 20239 q (T+3288*H)):ℤ)=
  (feeRows 8376 3288 1385 20239:ℤ)*((T:ℤ)+3288*H+1)-330824058360*q:=by
  have hc:q*(20239+4*3288)<=T+3288*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=ubo.uvV 8376 3288 1385 20239 q (T+3288*H) (by decide) (by decide) hc
  have tm:ubo.usd 8376 3288 1385 20239=1984944350160:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 8376 3288 1385 20239 q (T+3288*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=tail_debt f T H hT
 have num_surp:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 3288 q T)) +
   (regular f).card*Fintype.card (ubo.TightTests 8376 3288 1385 20239 q (T+3288*H)) +
   Fintype.card (ud2 ↥(udc f) 3288 23527 T H (fun _=>0)) +
   Fintype.card (GradedSlots wY (weight f-f.WF) 3287 q (T-H) 20235 d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 3288 q T 20239 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3287 q (T-H))) +
   Fintype.card (ud7 ↥(udc f) 3288 23527 T H (fun _=>0) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)->I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 1 H/\
  (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
   (Polynomial.X:Fibre K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 3288 q T)) +
   (∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 3288 1385 20239 q (T+3288*H))) +
   Fintype.card (ud2 ↥(udc f) 3288 23527 T H (fun _=>0)) +
   Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3287 q (T-mixed q f.F) 20235 d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 3288 q T 20239 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3287 q (T-H))) +
   Fintype.card (ud7 ↥(udc f) 3288 23527 T H (fun _=>0) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 3288 1385 20239 q (T+3288*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 8376 3288 1385 20239 q (T+3288*H)):=by
   exact ugx (fun j=>primaryDepth f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3287 q (T-mixed q f.F) 20235 d.natDegree h)=
   Fintype.card (GradedSlots wY (weight f-f.WF) 3287 q (T-H) 20235 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(1385:ℕ)=1385:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
  (∃ j,r j=i/\1385=missDepth f i)\/(∃ j,e j=i/\0=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈udc f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uAFu
  (J:=20239) (JB:=23527) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1385 f.k (primaryDepth f) (missDepth f)
  (fun _=>1385) (fun _=>0) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>1) (fun _=>by decide) Ln er5 Lb Lf (fun j=>(exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=558560656*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(udc f).card<=285962/\(three f).card<=95320:=⟨hexc,n3⟩
 have qw:ubm Q wY<=36099556088:=ufw hi hcharge wt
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
   2*(6991:ℤ)*((Az z).card-(A:ℤ))<=270602400:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 6991 33391 (558560656*q) 36099556088 270602400
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.uu8
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open ueX (uj1)
private theorem uDcT:affineMoments 1048575 2820 16503 2821=![3980431,7483210280,0,7846703477745860,0xe657042a45b5c57d,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbt:affineMoments 1048575 2820 16503 16503=![42570512,380321281282,0,0x588ce3d398f2a5a,0xefe103e77657b1a86b,0,0,0]:=by
 apply udB 1048575 2820 16503 2821 6841 0 2820 0 2821 0 0 (by decide) _ _ uDcT
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbu:affineMoments 1048575 2820 16503 16504=![42573332,380367819742,0,0x588fa9f244c64f8,0xefec3103a9c44f67dd,0,0,0]:=by
 rw[show (16504:ℕ)=16503+1 by decide,momentsNext,uDbt]
 decide +kernel
theorem ufc:affineMoments 1048575 2820 16503 19324=![46549532,449726663972,3739615630,0x68b5c4cd5010f1c,0x134cb87d0c0ce98e890,0x3cecff92cbbc569f7,66988669186720,5273792444830]:=by
 apply udB 1048575 2820 16503 16504 1410 1 2820 2 2818 2 (-2) (by decide) _ _ uDbu
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfF:affineMoments 1048575 2819 16499 2820=![3977610,7475255060,0,7838361836911970,0xe60371bb9670e1f5,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeZ:affineMoments 1048575 2819 16499 16500=![42548370,380049514700,0,0x587cb1009649332,0xefa9cf4eb15898106d,0,0,0]:=by
 apply udB 1048575 2819 16499 2820 6840 0 2819 0 2820 0 0 (by decide) _ _ uBfF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBen:affineMoments 1048575 2819 16499 19318=![46521750,449341950750,3735639430,0x689ed68cf47ded8,0x13473e2f0a499c54cf6,0x3cd8802998928c0f7,66900632145340,5266317189770]:=by
 apply udB 1048575 2819 16499 16500 1409 1 2818 2 2818 2 (-2) (by decide) _ _ uBeZ
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2819 16499 19319=![46521750,449341950750,3735639430,0x689ed68cf47ded8,0x13473e2f0a499c54cf6,0x3cd8802998928c0f7,66900632145340,5266317189770]:=by
 rw[show (19319:ℕ)=19318+1 by decide,momentsNext,uBen]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1711,10966770409,176,86,428079,17586591203,(if q=1 then 28551264460 else 48310339417),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5552 27783 30158843040 448246000 q (337465622*q)
  (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem Xkq:rankKerD 5552 2820=68610673858/\localMoment 5552 2820=324453140521237:=
 Guard77.readRank (by decide +kernel)
theorem Xnw:rankKerD 5551 2819=68564192514/\localMoment 5551 2819=324161505538235:=
 Guard77.readRank (by decide +kernel)
theorem VRM:rankKerD 5552 2819=68591525452/\localMoment 5552 2819=324335298711153:=
 Guard77.readRank (by decide +kernel)
theorem VRE:rankKerD 5550 2819=68536865215/\localMoment 5550 2819=323987774969495:=
 Guard77.readRank (by decide +kernel)
theorem Xoq:rankKerD 6903 2820=110700454696/\localMoment 6903 2820=621173080443643:=
 Guard77.readRank (by decide +kernel)
theorem XiI:rankKerD 6901 2819=110598391239/\localMoment 6901 2819=620412770697335:=
 Guard77.readRank (by decide +kernel)
theorem VFf:rankKerD 6840 2820=108508852150/\localMoment 6840 2820=604392411273805:=
 Guard77.readRank (by decide +kernel)
theorem VEH:rankKerD 6838 2819=108408187419/\localMoment 6838 2819=603647814326207:=
 Guard77.readRank (by decide +kernel)
theorem Xda:rankKerD 8246 2820=162745686691/\localMoment 8246 2820=0x3c14e6aaebd07:=
 Guard77.readRank (by decide +kernel)
theorem VNo:rankKerD 8243 2819=162569404564/\localMoment 8243 2819=0x3bfeac7bfe18b:=
 Guard77.readRank (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.u1U
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
def affineWeight (n₀ n₁ n₃ E N:ℤ):ℤ:=
 21799984511-2576*(n₀+n₁)+2812*n₃-2576*E+2702*N
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2820:ℤ)*(T+1)-q*(localMoment m 2820) -
  ((rankKerD (m-k) 2819:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2819))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=337347182*q
 (W+1)*((T+1)*46549532-q*449726663972-h*3739615630) -
  (T+1)*0x68b5c4cd5010f1c+q*0x134cb87d0c0ce98e890+h*0x3cecff92cbbc569f7 -
  tau*((T+1)*3739615630-q*66988669186720-h*5273792444830)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=337347182*q
 (W-WF+2)*((T-H+1)*46521750-q*449341950750-h*3735639430) -
  (T-H+1)*0x689ed68cf47ded8+q*0x13473e2f0a499c54cf6+h*0x3cd8802998928c0f7 -
  tau*((T-H+1)*3735639430-q*66900632145340-h*5266317189770)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N:ℤ):ℤ:=
 let T:ℕ:=337347182*q
 n₀*localCost q T H 5552 0 +
 n₁*localCost q T H 5552 1 +
 (E-N)*localCost q T H 5552 2 +
 N*localCost q T H 6903 2 +
 nᵣ*localCost q T H 6840 2 +
 n₃*localCost q T H 8246 3 +
 nᵣ*((feeRows 6840 2820 1288 16503)*((T:ℤ)+2820*H+1)-216733778940*q) +
 N*(5635021*((T:ℤ)+1)+134178826054*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E N
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*19323+2820*tau<=affineWeight n₀ n₁ n₃ E N/\
 1048575*19318+2819*tau<=affineWeight n₀ n₁ n₃ E N-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
 (ec:E+3*n₃<=285962) (small:0<=N) (nt:N<=80000)
 (room:0<=(801731674:ℤ)-t-2820*tau+2702*N-2576*n₀-2576*n₁+10540*n₃)
 (row:290470351386<=1000000*t+2349896*n₀+1174828*n₁-1187785*n₃-85475*tau+156100*N):
 udx q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;(clear * - room ec ht;omega)
 ·unfold affineWeight;(clear * - room ec hz;omega)
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    Xkq.1,Xkq.2,Xnw.1,Xnw.2,VRM.1,VRM.2,VRE.1,VRE.2,Xoq.1,Xoq.2,XiI.1,XiI.2,VFf.1,VFf.2,VEH.1,VEH.2,Xda.1,Xda.2,VNo.1,VNo.2] <;>
   (clear * - small nt row hn0 hn1 hv he hz ht room ec;omega)
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
 (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
 (t n₀ n₁ n₃ E tau N:ℤ) (pass:udx q t n₀ n₁ n₃ E tau N):
 0 < rawMargin q H h t n₀ n₁ n₃ E tau N:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N=
  (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N +
  ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N +
  (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=by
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
end ProximityPrize.SubmissionBinaryLower.u1U
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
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
theorem ue9 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=(uc1.exceptions f).card:=rfl
theorem ud4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
theorem uoc {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):udc f ⊆ excTwo f:=by
 intro i hi
 obtain ⟨k,ex,_⟩:=ukj.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩
theorem u87 (w₀ n:ℕ):
 (∑ j∈Finset.range n,(((w₀:ℤ)+2*j+1)))=(n:ℤ)*(w₀+n):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
theorem u86 (w₀ J₀ n:ℕ):
 (∑ j∈Finset.range n,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=
  (n:ℤ)*(w₀+n)*(J₀+1)+(n:ℤ)*(n-1)*(3*(w₀:ℤ)+1+4*n):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
theorem u82 (w₀ J₀:ℕ) (hj:1<=J₀) {U:Type} (E:Finset U) (T H:ℕ) (ht:H<=T) (b:ℕ) (cost extra:ℤ)
 (cs:(b:ℤ)*(w₀+b)=cost) (es:(b:ℤ)*(w₀+b)*(J₀+1)+(b:ℤ)*(b-1)*(3*(w₀:ℤ)+1+4*b)=extra):
  (Fintype.card (ud2 ↥(E) w₀ J₀ T H (fun _=>b)):ℤ) -
   Fintype.card (ud7 ↥(E) w₀ J₀ T H (fun _=>b) (fun _=>1))<=
   ((E).card:ℤ)*(cost*((T:ℤ)+1)+extra*H):=by
 have single:
  (∑ i:Fin b,(((ugH w₀ J₀ T H i.val).card:ℤ)-(ugN w₀ J₀ T H 1 i.val).card))<=
   cost*((T:ℤ)+1)+extra*H:=by
  have c:(∑ j∈Finset.range b,((w₀:ℤ)+2*j+1))=cost:=by rw[u87,cs]
  have d:(∑ j∈Finset.range b,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=extra:=by rw[u86,es]
  rw[<- c,<- d,<- Fin.sum_univ_eq_sum_range,<- Fin.sum_univ_eq_sum_range,
   Finset.sum_mul,Finset.sum_mul,<- Finset.sum_add_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=J₀+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have h0:0<=((w₀:ℤ)+2*(i:ℕ)+1)*H:=by positivity
  linarith only[h0]
 have all:=(mul_le_mul_of_nonneg_left single (Int.ofNat_zero_le (E).card))
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,
  Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_sum,Nat.cast_mul]
 rw[Finset.sum_sub_distrib,mul_sub] at all
 exact all
theorem tail_debt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 ↥(udc f) 2820 19323 T H (fun _=>1351)):ℤ) -
  Fintype.card (ud7 ↥(udc f) 2820 19323 T H (fun _=>1351) (fun _=>1))<=
  ((udc f).card:ℤ)*(5635021*((T:ℤ)+1)+134178826054*H):=by
 exact u82 2820 19323 (by decide) (udc f) T H ht 1351 _ _ (by norm_num) (by norm_num)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(5552*A+1288*(regular f).card+2694*(three f).card+1351*(udc f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 5552+(if i∈regular f then 1288 else 0)+(if i∈three f then 2694 else 0)+(if i∈udc f then 1351 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1288 else 0)+(if i∈udc f then 1351 else 0)
theorem uf1 (nr n₀ n₁ n₃ E N:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
 ((2*(5552*1476740+1288*nr+2694*n₃+1351*N)-1:ℕ):ℤ)=
  affineWeight n₀ n₁ n₃ E N:=by
 have po:1<=2*(5552*1476740+1288*nr+2694*n₃+1351*N):=by omega
 zify [po];unfold affineWeight;omega
theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
 weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
  (if i∈Az then 2*primaryDepth f i else 2*missDepth f i)=
   (if i∈Az then 2*5552 else 0) +
   (if i∈regular f then 2*1288 else 0) +
   (if i∈three f then 2*2694 else 0) +
   (if i∈udc f then 2*1351 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈udc f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈udc f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476740:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476740<=a)=>
  (by omega:2*(5552*1476740+1288*r+2694*t+1351*e)-1 <
   a*(2*5552)+r*(2*1288)+t*(2*2694)+e*(2*1351)))
  Az.card (regular f).card (three f).card (udc f).card many
theorem order_at (k r t e l:ℕ) (hk:k<=3)
 (eq:resultantOrder (5552+r+t+e) k 2820<=l+2*r):
 (2*5552:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2820*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5669630) (h2:ne<=80000/\nt<=95320)
 (h3:w+2*1288*nr<=2*(5552*1476740+1288*nr+2694*nt+1351*ne)-1+2820*(wf-1048574)):
 w<=30158843040:=by
 have up:wf-1048574<=4621056:=Nat.sub_le_sub_right h1 1048574
 have top:w+2*1288*nr<=2*(5552*1476740+1288*nr+2694*nt+1351*ne)+2820*4621056:=
  h3.trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left 2820 up))
 linarith only [top,h2.1,h2.2]
theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 (hi:f.WF<=5669630) (charge:(udc f).card<=80000/\(three f).card<=95320)
 (wt:ubm Q wY+2*1288*(regular f).card<=weight f+2820*(f.WF-(wY-1))):
 ubm Q wY<=30158843040:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476740:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (hexc:(udc f).card<=80000)
 (wt:ubm Q wY+2*1288*(regular f).card<=weight f+2820*(f.WF-(wY-1)))
 (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2820<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2576 else 0))
 (gapHi:G_val f.WF f.k Az<82301):
 (ubm Q wY:ℤ) -
  (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(5552:ℤ)*((Az.card:ℤ)-(A:ℤ))<=448246000:=by
 classical
 have site (i:I):
  (11104:ℤ)+(if i∈three f then (5388:ℤ) else 0)+(if i∈udc f then (2702:ℤ) else 0)+2820*(2*(f.k i:ℤ)-1)<=
   lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1288 else 0) (if i∈three f then 2694 else 0)
   (if i∈udc f then 1351 else 0)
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
 have wI:(ubm Q wY:ℤ)+2576*((regular f).card:ℤ)<=
  2*(5552*1476740+1288*((regular f).card:ℤ)+2694*((three f).card:ℤ)+1351*((udc f).card:ℤ))-1+2820*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(5552*1476740+1288*(regular f).card+2694*(three f).card+1351*(udc f).card):=
   (fun r t e=>(by omega:1<=2*(5552*1476740+1288*r+2694*t+1351*e))) _ _ _
  have hW:(weight f:ℤ)=2*(5552*1476740+1288*((regular f).card:ℤ)+2694*((three f).card:ℤ)+1351*((udc f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476740:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82300:=by omega
 have hEC:((udc f).card:ℤ)<=80000:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az ∩ udc f).card:ℤ):=by positivity
 change _-_+2*(5552:ℤ)*((Az.card:ℤ)-(1476740:ℕ))<=(448246000:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
theorem ugm {u₀ u₁:I->K} {q:ℕ}
 (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 (∑ i:I,localCost q T H (primaryDepth f i) (f.k i))=
  (count f.k 0:ℤ)*localCost q T H 5552 0 +
  (count f.k 1:ℤ)*localCost q T H 5552 1 +
  ((exceptionalCount f:ℤ)-(udc f).card)*localCost q T H 5552 2 +
  ((udc f).card:ℤ)*localCost q T H 6903 2 +
  ((regular f).card:ℤ)*localCost q T H 6840 2 +
  (count f.k 3:ℤ)*localCost q T H 8246 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
  localCost q T H (primaryDepth f i) (f.k i)=
  (if i∈s0 then localCost q T H 5552 0 else 0) +
  (if i∈s1 then localCost q T H 5552 1 else 0) +
  (if i∈s2e then localCost q T H 5552 2 else 0) +
  (if i∈udc f then localCost q T H 6903 2-localCost q T H 5552 2 else 0) +
  (if i∈s2r then localCost q T H 6840 2 else 0) +
  (if i∈s3 then localCost q T H 8246 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉excTwo f):i∉udc f:=fun hi=>ne (uoc f hi)
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈udc f<;>simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth,hx]<;>ring
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];unfold count;ring
theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
 (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
theorem uex (S:Finset I):
 ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈regular f):f.k i=2/\
 evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=6840/\missDepth f i=1288:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ udc f:=fun he=>fibre.2 (Finset.mem_filter.mp (uoc f he)).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈udc f):f.k i=2/\exceptional f i/\missDepth f i=1351:=by
 have fibre:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
 primaryDepth f i<=10885:=by
 unfold primaryDepth;split_ifs<;>omega
theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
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
theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=337347182*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugy {wf r t e:ℕ} (h:wf<=5669630):
 wf<=2*(5552*1476740+1288*r+2694*t+1351*e)-1:=by omega
theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(16503+2820)+h*2820<=337347182*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(16503+2820-5)+h*2819<=337347182*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=10885):
 q*(2820+2*pd)<=337347182*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=10885):
 q*(2819+2*(pd-k))<=337347182*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
 (h1:d<=337347182*q+2820*H):d<=337465622*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (GradedSlots w W₁ s q T J d h₀)=
 Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
 (same: ∀j,a j=b):
 (∑j,Fintype.card (ubo.TightTests (a j) s v J q T))=
 n*Fintype.card (ubo.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
end ProximityPrize.SubmissionBinaryLower.u1U
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1U
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (hexc:(udc f).card<=80000)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card):
 FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=337347182*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (udc f).card:=by
  unfold weight;have hA:A=1476740:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 have roomS:1048575*(16503+2820)+2820*d.natDegree<=weight f:=by
  have:=pass.1;rw[<- hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476740:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(16503+2820-5)+2819*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(16503+2820)+h*2820<=T+1:=ugw hq height hseed
 have cr:q*(16503+2820-5)+h*2819<=T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2820 q T 16503 d.natDegree h 1<=
  2*(Fintype.card (GradedSlots wY (weight f) 2820 q T 16503 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2820 q T 16503 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h):ℤ)<=
  rectangleDimension 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2820 q T 16503 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i)=
  (Fintype.card (Seeds (primaryDepth f i) 2820 q T):ℤ) -
   Fintype.card (Seeds (primaryDepth f i-f.k i) 2819 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2820+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(2819+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2820 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2819 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h 2 +
  2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
   ((regular f).card:ℤ)*((feeRows 6840 2820 1288 16503)*((T:ℤ)+2820*H+1)-216733778940*q)+
   ((udc f).card:ℤ)*(5635021*((T:ℤ)+1)+134178826054*H)) <
  rectangleDimension 1048575 (weight f) 2820 q T 16503 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 6840 2820 1288 16503 q (T+2820*H)):ℤ)=
  (feeRows 6840 2820 1288 16503:ℤ)*((T:ℤ)+2820*H+1)-216733778940*q:=by
  have hc:q*(16503+4*2820)<=T+2820*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=ubo.uvV 6840 2820 1288 16503 q (T+2820*H) (by decide) (by decide) hc
  have tm:ubo.usd 6840 2820 1288 16503=1300402673640:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 6840 2820 1288 16503 q (T+2820*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=tail_debt f T H hT
 have num_surp:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 2820 q T)) +
   (regular f).card*Fintype.card (ubo.TightTests 6840 2820 1288 16503 q (T+2820*H)) +
   Fintype.card (ud2 ↥(udc f) 2820 19323 T H (fun _=>1351)) +
   Fintype.card (GradedSlots wY (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 2820 q T 16503 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2819 q (T-H))) +
   Fintype.card (ud7 ↥(udc f) 2820 19323 T H (fun _=>1351) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)->I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 1 H/\
  (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
   (Polynomial.X:Fibre K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 2820 q T)) +
   (∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 2820 1288 16503 q (T+2820*H))) +
   Fintype.card (ud2 ↥(udc f) 2820 19323 T H (fun _=>1351)) +
   Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2819 q (T-mixed q f.F) 16499 d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 2820 q T 16503 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2819 q (T-H))) +
   Fintype.card (ud7 ↥(udc f) 2820 19323 T H (fun _=>1351) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 2820 1288 16503 q (T+2820*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 6840 2820 1288 16503 q (T+2820*H)):=by
   exact ugx (fun j=>primaryDepth f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2819 q (T-mixed q f.F) 16499 d.natDegree h)=
   Fintype.card (GradedSlots wY (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(1288:ℕ)=1288:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
  (∃ j,r j=i/\1288=missDepth f i)\/(∃ j,e j=i/\1351=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈udc f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uAFu
  (J:=16503) (JB:=19323) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1288 f.k (primaryDepth f) (missDepth f)
  (fun _=>1288) (fun _=>1351) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>1) (fun _=>by decide) Ln er5 Lb Lf (fun j=>(exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=337465622*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(udc f).card<=80000/\(three f).card<=95320:=⟨hexc,n3⟩
 have qw:ubm Q wY<=30158843040:=ufw hi hcharge wt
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
   2*(5552:ℤ)*((Az z).card-(A:ℤ))<=448246000:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 5552 27783 (337465622*q) 30158843040 448246000
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.u1U
end
namespace ProximityPrize.SubmissionBinaryLower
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open Residual6477
namespace Guard77
def credit (p:Plan) (q:ℕ):ℤ:=
 2*(p.x:ℤ)*(p.s+p.x)*((p.T:ℤ)*q+1)
def markedRow (p:Plan) (d:Data) (q H h:ℕ):Row:=
 { corner p d q H h with N:=credit p q }
def marked (p:Plan) (q H h:ℕ) (x:Point):ℤ:=
 p.rawMargin q H h x.t x.n x.m x.v x.e x.z+credit p q*x.N
theorem marked_eq (p:Plan) (q H h:ℕ) (x:Point) :
 (markedRow p (inputs p) q H h).eval x=marked p q H h x:=by
 unfold marked
 rw [<- corner_eq]
 have zn:(corner p (inputs p) q H h).N=0:=rfl
 unfold markedRow Row.eval
 dsimp only
 rw [zn]
 ring
def MarkedPass (p:Plan) (q:ℕ) (x:Point):Prop:=
 0 < marked p q (5*q) 0 x/\0 < marked p q (42*q) 0 x/\0 < marked p q (42*q) (37*q) x
theorem markPass {p:Plan} {q:ℕ} {x:Point} (hn:0<=x.N)
 (pass:p.Pass q x.t x.n x.m x.v x.e x.z):MarkedPass p q x:=by
 have nd:0<=credit p q*x.N:=by unfold credit;positivity
 exact ⟨add_pos_of_pos_of_nonneg pass.2.1 nd,add_pos_of_pos_of_nonneg pass.2.2.1 nd,
  add_pos_of_pos_of_nonneg pass.2.2.2 nd⟩
theorem interpolateMarked (p:Plan) (q H h:ℕ) (hq:q=1\/q=2)
 (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
 (x:Point) (pass:MarkedPass p q x):
 0<marked p q H h x:=by
 obtain ⟨p0,p1,p2⟩:=pass
 have eq:37*(q:ℤ)*marked p q H h x=
  (42*(q:ℤ)-H)*marked p q (5*q) 0 x +
  ((H:ℤ)-5*q-h)*marked p q (42*q) 0 x +
  (h:ℤ)*marked p q (42*q) (37*q) x:=by
  unfold marked Plan.rawMargin Plan.sourcePart Plan.cofactorPart Plan.part Plan.groupedDebt Plan.localCost;push_cast;ring
 have qp:0<q:=by omega
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with z|z|z
 ·have:=mul_pos z p0;have:=mul_nonneg b p1.le;have:=mul_nonneg c p2.le;omega
 ·have:=mul_nonneg a p0.le;have:=mul_pos z p1;have:=mul_nonneg c p2.le;omega
 ·have:=mul_nonneg a p0.le;have:=mul_nonneg b p1.le;have:=mul_pos z p2;omega
theorem withTag {x:Point} (d:Domain x) (nn:0<=x.N) (sub:x.N<=x.e) :
 tagged.eval x<=0:=by
 dsimp only [tagged,Row.eval]
 omega
end Guard77
namespace Residual6477.Plan
open Guard77
variable (p:Plan)
private theorem excCard {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) :
 (excTwo f).card=exceptionalCount f:=uu8.ud4 f
private theorem excEq {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) :
 (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem subsetMarked {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) :
 udc f ⊆ excTwo f:=uu8.uoc f
def upz {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈udc f then 1 else 2
theorem creditBound (hp:p.Valid) {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 ↥(excTwo f) p.s (p.J+p.s:ℕ) T H (fun _=>p.x)):ℤ) -
  Fintype.card (ud7 ↥(excTwo f) p.s (p.J+p.s:ℕ) T H (fun _=>p.x) (fun i=>upz f i))<=
  (exceptionalCount f:ℤ)*(p.L*((T:ℤ)+1)+p.U*H) -
   ((udc f).card:ℤ)*((p.x:ℤ)*(p.s+p.x))*((T:ℤ)+1):=by
 have ufr:(∑ i∈Finset.range p.x,((p.s:ℤ)+2*i+1))=(p.x:ℤ)*(p.s+p.x):=
  (uda.stepTwoSums p.s (p.J+p.s:ℕ) p.x).1
 have uf7:(∑ i∈Finset.range p.x,((p.s:ℤ)+2*i+1)*(2*(i:ℤ)+(p.J+p.s:ℕ)+5*i+1))=p.U:=by
  have hh:=(uda.stepTwoSums p.s (p.J+p.s:ℕ) p.x).2
  push_cast at hh ⊢
  linarith only [hh,hp.tailU]
 have single (db:ℕ) (one:ℤ) (hd:db=1/\one=1\/db=2/\one=0):
  (∑ i:Fin p.x,(((ugH p.s (p.J+p.s:ℕ) T H i.val).card:ℤ)-(ugN p.s (p.J+p.s:ℕ) T H db i.val).card))<=
   p.L*((T:ℤ)+1)+p.U*H-((p.x:ℤ)*(p.s+p.x))*(one*((T:ℤ)+1)):=by
  have hsum:(∑ i∈Finset.range p.x,((p.s:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+((p.J+p.s:ℕ)+5*(i:ℤ)+1)*H))=
   p.L*((T:ℤ)+1)+p.U*H:=by
   have hsplit:(∑ i∈Finset.range p.x,((p.s:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+((p.J+p.s:ℕ)+5*(i:ℤ)+1)*H))=
    (2*((T:ℤ)+1))*(∑ i∈Finset.range p.x,((p.s:ℤ)+2*i+1)) +
    (H:ℤ)*(∑ i∈Finset.range p.x,((p.s:ℤ)+2*i+1)*(2*(i:ℤ)+(p.J+p.s:ℕ)+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7,hp.tailL];push_cast;ring
  rw[<- hsum,<- ufr,<- Fin.sum_univ_eq_sum_range,<- Fin.sum_univ_eq_sum_range,
   Finset.sum_mul,<- Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db<=(p.J+p.s:ℕ)+5*i.val:=by have:=hp.degree;omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((p.s:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  have nt:0<=((p.s:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>norm_num<;>linarith only[nn,nt]
 have point (i:↥(excTwo f)):
  (∑ j:Fin p.x,(((ugH p.s (p.J+p.s:ℕ) T H j.val).card:ℤ)-(ugN p.s (p.J+p.s:ℕ) T H (upz f i) j.val).card))<=
  p.L*((T:ℤ)+1)+p.U*H-((p.x:ℤ)*(p.s+p.x))*((if i.val∈udc f then (1:ℤ) else 0)*((T:ℤ)+1)):=by
  apply single
  unfold upz
  split<;>simp
 have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _ =>point i
 have cnt:(∑ i:↥(excTwo f),if i.val∈udc f then (1:ℤ) else 0)=((udc f).card:ℤ):=by
  have eq:(excTwo f).filter (·∈udc f)=udc f:=
   (Finset.filter_mem_eq_inter).trans (Finset.inter_eq_right.mpr (subsetMarked f))
  rw[<-Finset.attach_eq_univ]
  simpa only[<-Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one] using
   (Finset.sum_attach (excTwo f) (fun i=>if i∈udc f then (1:ℤ) else 0))
 rw[Finset.sum_sub_distrib,<- Finset.mul_sum,<- Finset.sum_mul,cnt,Finset.sum_const,Finset.card_univ,
  Fintype.card_coe,excCard,nsmul_eq_mul] at all
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,
  Nat.cast_sum]
 simp only[Finset.sum_sub_distrib] at all
 linarith only[all]
private theorem bandCover (hp:p.Valid) {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
 p.weight f < ∑ i:I,if i∈Az then 2*p.primaryDepth f i else 2*p.missDepth f i:=by
 classical
 have split (i:I):
  (if i∈Az then 2*p.primaryDepth f i else 2*p.missDepth f i)=
   (if i∈Az then 2*p.b else 0) +
   (if i∈regular f then 2*p.r else 0) +
   (if i∈three f then 2*p.u else 0) +
   (if i∈excTwo f then 2*p.x else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]<;>ring
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]<;>ring
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight
 have hA:A=1476740:=rfl
 rw[hA] at many ⊢
 have pos:0<2*(p.b*1476740+p.r*(regular f).card+p.u*(three f).card+p.x*(excTwo f).card):=by
  have:=hp.base;omega
 apply lt_of_lt_of_le (Nat.sub_lt pos (by decide:0<1))
 linarith only[Nat.mul_le_mul_left p.b many]
private theorem bandOrder (k r t e l:ℕ) (hk:k<=3)
 (eq:resultantOrder (p.b+r+t+e) k p.s<=l+2*r):
 (2*p.b:ℤ)+2*(t:ℤ)+2*(e:ℤ)+p.s*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq ⊢<;>omega
private theorem bandDeficit (hp:p.Valid) (limit bill:ℕ) (hd:p.s*limit+2*p.x*285962<=bill+1) {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (hexc:(excTwo f).card<=285962)
 (wt:ubm Q wY+2*p.r*(regular f).card<=p.weight f+p.s*(f.WF-(wY-1)))
 (ordQ: ∀ i,resultantOrder (p.primaryDepth f i) (f.k i) p.s<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*p.r else 0))
 (gapHi:G_val f.WF f.k Az<=(limit:ℤ)):
 (ubm Q wY:ℤ) -
  (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(p.b:ℤ)*((Az.card:ℤ)-(A:ℤ))<=bill:=by
 classical
 have site (i:I):
  (2*p.b:ℤ)+(if i∈three f then (2*p.u:ℤ) else 0)+(if i∈excTwo f then (2*p.x:ℤ) else 0)+p.s*(2*(f.k i:ℤ)-1)<=
   lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=p.bandOrder (f.k i) (if i∈regular f then p.r else 0) (if i∈three f then p.u else 0)
   (if i∈excTwo f then p.x else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (uu8.charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have hpos:1<=2*(p.b*1476740+p.r*(regular f).card+p.u*(three f).card+p.x*(excTwo f).card):=by
  have:=hp.base;omega
 have wI:=Int.ofNat_le.mpr wt
 have hwf:=f.lower
 unfold weight at wI
 rw[hw,show A=1476740 from rfl] at wI
 rw[hw] at hwf
 push_cast [Nat.cast_sub hwf,Nat.cast_sub hpos] at wI
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=(limit:ℤ):=by omega
 have hEC:((excTwo f).card:ℤ)<=285962:=by exact_mod_cast hexc
 have g:=mul_le_mul_of_nonneg_left hG (Int.natCast_nonneg p.s)
 have e:=mul_le_mul_of_nonneg_left hEC (Int.natCast_nonneg p.x)
 have fit:=mul_nonneg (Int.natCast_nonneg p.x) (Int.natCast_nonneg (Az ∩ excTwo f).card)
 zify at hd
 rw[show A=1476740 from rfl]
 push_cast at sumL ⊢
 linarith only[wI,sumL,g,e,fit,hd]
private theorem bandLocal {u₀ u₁:I->K} {q:ℕ}
 (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 (∑ i:I,p.localCost q T H (p.primaryDepth f i) (f.k i))=
  (count f.k 0:ℤ)*p.localCost q T H p.b 0 +
  (count f.k 1:ℤ)*p.localCost q T H p.b 1 +
  (exceptionalCount f:ℤ)*p.localCost q T H (p.b+p.x) 2 +
  ((regular f).card:ℤ)*p.localCost q T H (p.b+p.r) 2 +
  (count f.k 3:ℤ)*p.localCost q T H (p.b+p.u) 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
  p.localCost q T H (p.primaryDepth f i) (f.k i)=
  (if i∈s0 then p.localCost q T H p.b 0 else 0) +
  (if i∈s1 then p.localCost q T H p.b 1 else 0) +
  (if i∈s2e then p.localCost q T H (p.b+p.x) 2 else 0) +
  (if i∈s2r then p.localCost q T H (p.b+p.r) 2 else 0) +
  (if i∈s3 then p.localCost q T H (p.b+p.u) 3 else 0):=by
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
 rw[excCard];rfl
private theorem bandRegular {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈regular f):f.k i=2/\
 evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\p.primaryDepth f i=(p.b+p.r)/\p.missDepth f i=p.r:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=>fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem bandSite {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\p.missDepth f i=p.x:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem bandTail {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
 (height:mixed q f.F<=H) (i:I) (hi:i∈excTwo f):
 ∃ L:Fibre K,L≠0/\Bounds L 0 2 H/\
  (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem bandDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
 p.primaryDepth f i<=p.b+p.r+p.u+p.x:=by
 unfold primaryDepth;split_ifs<;>omega
theorem payMarked (hp:p.Valid) (limit bill:ℕ) (hd:p.s*limit+2*p.x*285962<=bill+1) (witness:ℕ->CapWitness) {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (price:uhe.allowance p.b (p.J+4*p.s) p.W bill q ((p.T+p.s*42)*q) (p.cap*q) (witness q)=true)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)≤(limit:ℤ))
 (width:p.Width ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree)
 (pass:MarkedPass p q ⟨(f.WF:ℤ)-5242874,count f.k 0,count f.k 1,count f.k 3,
  d.natDegree,exceptionalCount f,(udc f).card⟩):
 FamilyPayment u₀ u₁ q S P Az (p.cap*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=p.T*q
 have height:H<=42*q:=window.height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card<=285962:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[excEq]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=uu8.ugn f kcap
 obtain ⟨hT,sr,cr,hc,localBound⟩:=p.seedBounds hp q H h height hseed
 change H<=T at hT
 have hW_eq:(p.weight f:ℤ)=p.affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight
  rw[show A=1476740 from rfl,h3,excCard];exact p.weightEq hp (regular f).card _ _ _ _ part
 have roomS:1048575*(p.J+p.s)+p.s*d.natDegree<=p.weight f:=by
  have hw:=width.1;rw[<- hW_eq] at hw
  exact_mod_cast hw
 have hWF_le:f.WF<=p.weight f:=by
  unfold weight;rw[show A=1476740 from rfl]
  exact hi.trans (p.weightLarge hp _ _ _)
 have roomC:1048575*(p.J-4+(p.s-1))+(p.s-1)*d.natDegree<=p.weight f-f.WF:=by
  have hw:=width.2;rw[<- hW_eq] at hw
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le]
  linarith only[hw]
 have lowG:rectangleDimension 1048575 (p.weight f) p.s q T p.J d.natDegree h 1<=
  2*(Fintype.card (GradedSlots wY (p.weight f) p.s q T p.J d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (p.weight f) p.s q T p.J d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (p.weight f-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h):ℤ)<=
  rectangleDimension 1048575 (p.weight f-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (p.weight f-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:=p.sourceEq hp (p.weight f) q h d.natDegree
 have ce:=p.cofactorEq hp (p.weight f) f.WF q H h d.natDegree hWF_le hT
 have pos:=interpolateMarked p q H h hq hlo height hseed _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  uu8.nr_eq_aux part
 have local_eq (i:I):p.localCost q T H (p.primaryDepth f i) (f.k i)=
  (Fintype.card (Seeds (p.primaryDepth f i) p.s q T):ℤ) -
   Fintype.card (Seeds (p.primaryDepth f i-f.k i) (p.s-1) q (T-H)):=by
  have hd:=p.bandDepth f i
  have r1:q*(p.s+2*p.primaryDepth f i)<=T+1:=by
   have le:=Nat.mul_le_mul_left q (show p.s+2*p.primaryDepth f i<=p.s+2*(p.b+p.r+p.u+p.x) by omega)
   exact le.trans (localBound.trans (Nat.add_le_add_right (Nat.sub_le _ _) 1))
  have r2:q*(p.s-1+2*(p.primaryDepth f i-f.k i))<=T-H+1:=
   (Nat.mul_le_mul_left q (by omega:p.s-1+2*(p.primaryDepth f i-f.k i)<=p.s+2*(p.b+p.r+p.u+p.x))).trans localBound
  have a:=udb (p.primaryDepth f i) p.s q T r1
  have b:=udb (p.primaryDepth f i-f.k i) (p.s-1) q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (p.weight f-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h 2 +
  2*((∑ i,p.localCost q T H (p.primaryDepth f i) (f.k i)) +
   ((regular f).card:ℤ)*((feeRows (p.b+p.r) p.s p.r p.J:ℤ)*((T:ℤ)+p.s*H+1)-p.refund*q) +
   (exceptionalCount f:ℤ)*(p.L*((T:ℤ)+1)+p.U*H) -
   ((udc f).card:ℤ)*((p.x:ℤ)*(p.s+p.x))*((T:ℤ)+1)) <
  rectangleDimension 1048575 (p.weight f) p.s q T p.J d.natDegree h 1:=by
  rw[se,ce,p.bandLocal f T H kcap]
  dsimp only [marked,credit,rawMargin,groupedDebt] at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[uu8.ugg] at budget
 have rr:=p.regularCost hp q T H hc
 have td:=p.creditBound hp f T H hT
 have num_surp:
  (∑ i,Fintype.card (Seeds (p.primaryDepth f i) p.s q T)) +
   (regular f).card*Fintype.card (ubo.TightTests (p.b+p.r) p.s p.r p.J q (T+p.s*H)) +
   Fintype.card (ud2 ↥(excTwo f) p.s (p.J+p.s) T H (fun _=>p.x)) +
   Fintype.card (GradedSlots wY (p.weight f-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h) <
  Fintype.card (GradedSlots wY (p.weight f) p.s q T p.J d.natDegree h) +
   (∑ i,Fintype.card (Seeds (p.primaryDepth f i-f.k i) (p.s-1) q (T-H))) +
   Fintype.card (ud7 ↥(excTwo f) p.s (p.J+p.s) T H (fun _=>p.x) (fun i=>upz f i)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uu8.uex (regular f)
 let e:↥(excTwo f)->I:=Subtype.val
 have emem (i:↥(excTwo f)):e i∈excTwo f:=i.property
 have eonto (i:I) (hi:i∈excTwo f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(excTwo f)):∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 (upz f (e i)) H/\
  (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
   (Polynomial.X:Fibre K)^r*L:=by
  unfold upz
  split
  ·rename_i hi
   exact uxN f le_rfl _ hi
  exact ⟨3,by decide,bandTail f le_rfl (e i) (emem i)⟩
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=p.bandRegular f (r j) (rmem j)
 have num_full:
  (∑ i,Fintype.card (Seeds (p.primaryDepth f i) p.s q T)) +
   (∑ j,Fintype.card (ubo.TightTests (p.primaryDepth f (r j)) p.s p.r p.J q (T+p.s*H))) +
   Fintype.card (ud2 ↥(excTwo f) p.s (p.J+p.s) T H (fun _=>p.x)) +
   Fintype.card (GradedSlots wY (p.weight f-wdeg wY f.F) (p.s-1) q (T-mixed q f.F) (p.J-4) d.natDegree h) <
  Fintype.card (GradedSlots wY (p.weight f) p.s q T p.J d.natDegree h) +
   (∑ i,Fintype.card (Seeds (p.primaryDepth f i-f.k i) (p.s-1) q (T-H))) +
   Fintype.card (ud7 ↥(excTwo f) p.s (p.J+p.s) T H (fun _=>p.x) (fun i=>upz f i)):=by
  have tc:(∑ j,Fintype.card (ubo.TightTests (p.primaryDepth f (r j)) p.s p.r p.J q (T+p.s*H)))=
   (regular f).card*Fintype.card (ubo.TightTests (p.b+p.r) p.s p.r p.J q (T+p.s*H)):=by
   exact uu8.ugx (fun j=>p.primaryDepth f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (p.weight f-wdeg wY f.F) (p.s-1) q (T-mixed q f.F) (p.J-4) d.natDegree h)=
   Fintype.card (GradedSlots wY (p.weight f-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h):=
   uu8.ugk (congrArg (p.weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(p.r:ℕ)=p.r:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:p.missDepth f i≠0):
  (∃ j,r j=i/\p.r=p.missDepth f i)\/(∃ j,e j=i/\p.x=p.missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(p.bandRegular f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(p.bandSite f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have hs:1<=p.s:=by have:=hp.depth;omega
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uda.uAFu
  (W:=p.weight f) (J:=p.J) (JB:=p.J+p.s) (q:=q) (T:=T) (H:=H)
  (by decide:1<wY) hs hT (Or.inr le_rfl) BinaryIRSProfile.domain (linePow u₀ u₁ q)
  r e (regular f) p.r f.k (p.primaryDepth f) (p.missDepth f) (fun _=>p.r) (fun _=>p.x)
  er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower
  f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun i=>upz f i) (fun i=>by have:=hp.degree;unfold upz;split <;> omega)
  Ln er5 Lb Lf (fun j=>(p.bandSite f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=(p.T+p.s*42)*q:=by
  intro j a
  apply (sc j a).trans
  dsimp only[T]
  linarith only[Nat.mul_le_mul_left p.s height]
 have hcharge:(excTwo f).card+3*(three f).card<=285962:=by
  rw[excEq,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=p.W:=by
  unfold weight at wt
  rw[show A=1476740 from rfl,show wY-1=1048574 by decide] at wt
  exact p.weightMax hp _ _ _ _ _ hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact uu8.three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (p.bandCover hp f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
  (ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(p.b:ℤ)*((Az z).card-(A:ℤ))<=bill:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact p.bandDeficit hp limit bill hd kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=p.cap*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q p.b (p.J+4*p.s) ((p.T+p.s*42)*q) p.W bill
   (witness q) price proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end Residual6477.Plan
namespace u52
open Guard77
def plan:Plan:=⟨3744,1832,790,924,613,11147,301699911,19874193123,501363011,5936200000000000000,59802690715,2997570,22933363518⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![20428710,132567004974,1025605812,139006428533019474,1129888638179658325404,12973114349422707242,12372139101616,939711115252],
  ![20410236,132396096980,1023927700,138827218710333608,1128007029215831610076,12947056048682625170,12347287942840,937661581740],
  (20432481524,64590200758902,20423642056,64554183042974),
  (20432481524,64590200758902,20411604980,64502848845682),
  (28504396255,101521274969346,28463151950,101326091038810),
  (31091350729,114343278811172,31047560102,114129571333738),
  (33126203642,124740644804594,33065029255,124432498046810)⟩
private theorem readData:inputs plan=values:=
 readAll 3744 1832 790 924 613 11147 values (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=⟨true,1914,10779219101,118,72,428093,19667663752,(if q=1 then 30444785701 else 51056826008),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2) :
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
theorem space (x:Point) (d:Domain x) (hs:saved.eval x<=0):plan.Width x.t x.n x.m x.v x.e x.z:=
 by
 apply widths valid d
 obtain ⟨⟨a,b,c,f,g,i,j⟩,pl,ec,tight,hi,ht⟩:=d
 dsimp only [need,plan,Row.eval]
 norm_num
 omega
private def markedBill:Row:=⟨-1000000,-2355321,-1177491,1093916,82106,0,-146691,292098609295⟩
private theorem markCorners (x:Point) (d:Domain x) (sub:tagged.eval x<=0)
 (pk:peak.eval x<=0) (h:markedBill.eval x<=0) (q:ℕ) (hq:q=1\/q=2) :
 MarkedPass plan q x:=by
 unfold MarkedPass
 simp only [<- marked_eq,readData]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩
 ·by_contra! miss
  exact Row.reject d.nn
   (Row.combine 24016005 miss
   (Row.combine 102213407674920604 pk
   (Row.combine 98974422534989488640 d.hi
   (Row.combine 116191235477937786660 d.ev
   (Row.combine 3163769976637456290 sub
   (Row.times 148082954527716390 h)))))) (by decide +kernel)
 ·by_contra! miss
  exact Row.reject d.nn
   (Row.combine 24016005 miss
   (Row.combine 206353243445886454 pk
   (Row.combine 5934180673477244300 d.hi
   (Row.combine 148309544123348061870 d.ev
   (Row.combine 4789320063647432040 sub
   (Row.times 148094035985249640 h)))))) (by decide +kernel)
 ·by_contra! miss
  exact Row.reject d.nn
   (Row.combine 4803201 miss
   (Row.combine 35115304014822404 pk
   (Row.combine 3087936352771340560 d.hi
   (Row.combine 28905582037664947914 d.ev
   (Row.combine 307111156104656124 sub
   (Row.times 29614370981763204 h)))))) (by decide +kernel)
 ·by_contra! miss
  exact Row.reject d.nn
   (Row.combine 615795 miss
   (Row.combine 5241713206341751 pk
   (Row.combine 5075611402488762140 d.hi
   (Row.combine 5958524886904088550 d.ev
   (Row.combine 162244613845698930 sub
   (Row.times 7593997655502180 h)))))) (by decide +kernel)
 ·by_contra! miss
  exact Row.reject d.nn
   (Row.combine 8005335 miss
   (Row.combine 137568828863086663 pk
   (Row.combine 3956120324679078260 d.hi
   (Row.combine 98873029293360001290 d.ev
   (Row.combine 3192880038000736590 sub
   (Row.times 98729357159883840 h)))))) (by decide +kernel)
 ·by_contra! miss
  exact Row.reject d.nn
   (Row.combine 8005335 miss
   (Row.combine 117051013281903707 pk
   (Row.combine 10293121051598717260 d.hi
   (Row.combine 96351940003344453090 d.ev
   (Row.combine 1023703849251302310 sub
   (Row.times 98714569775594760 h)))))) (by decide +kernel)
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 let x:Point:=⟨t,n₀,n₁,n₃,tau,E,N⟩
 Domain x/\(peak.eval x<=0->MarkedPass plan q x)
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (small:0<=N) (sub:N<=E)
 (row:292098609295<=1000000*t+2355321*n₀+1177491*n₁-1093916*n₃-82106*tau+146691*N):
 udx q t n₀ n₁ n₃ E tau N:=by
 let x:Point:=⟨t,n₀,n₁,n₃,tau,E,N⟩
 have d:Domain x:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,small⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,fun pk => markCorners x d (withTag d small sub) pk ?_ q hq⟩
 dsimp only [markedBill,Row.eval,x]
 omega
theorem FGi {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {p:K[X]} {a:Finset I}
 (d:NativeAt f z p a):ucl.urW d.D=udc f:=by
 ext i
 rw[ukj,ucl.urW,Finset.mem_filter]
 simp only [Finset.mem_univ,true_and,d.orders,d.slopeFibre i,d.oddStable i 3 (.inl rfl),d.oddStable i 5 (.inr rfl)]
theorem uAmp {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 ((udc f).card:ℤ)<=(exceptionalCount f:ℤ):=by
 rw[<- uu8.ud4]
 exact Int.ofNat_le.mpr (Finset.card_le_card (uu8.uoc f))
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) d.natDegree (udc f).card):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 let b:Family:=⟨u₀,u₁,q,hq,f,window,kcap,hi,n3,d,red,S,P,Az,native,gap⟩
 have dom:Domain b.pt:=by
  obtain ⟨⟨a,c,e,g,i,j,_⟩,pl,ec,ti,up,ht⟩:=pass.1
  exact ⟨⟨a,c,e,g,i,j,le_rfl⟩,pl,ec,ti,up,ht⟩
 rcases b.base dom with ok|hs
 ·exact ok
 rcases b.gates dom hs with ok|⟨_,pk⟩
 ·exact ok
 have good:=pass.2 (by
  dsimp only [peak,Row.eval,b,Family.pt] at pk ⊢
  omega)
 exact plan.payMarked valid 82300 plan.D valid.deficit priceWitness hq (priced q hq)
  f window kcap hi n3 d red S P Az native (fun z hz => by have:=gap z hz;omega)
  (space b.pt dom hs) good
theorem pay77_full {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (plane:((f.WF:ℤ)-5242874)+2*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=529398) (ec:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962)
 (tight42:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=322017000+1145*(count f.k 3:ℤ)) (upper:((f.WF:ℤ)-5242874)<=426756) (ht:(d.natDegree:ℤ)<=((f.WF:ℤ)-5242874))
 (row:292098609295<=1000000*((f.WF:ℤ)-5242874)+2355321*(count f.k 0:ℤ)+1177491*(count f.k 1:ℤ)-1093916*(count f.k 3:ℤ)-82106*(d.natDegree:ℤ)+146691*((udc f).card:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ hq f window kcap hi n3 d red S P Az native gap
  (cross_pass q hq _ _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht (Int.natCast_nonneg _) (uAmp f) row)
end u52
namespace uAC4
open Guard77
def plan:Plan:=⟨3768,1652,741,1068,710,11307,279090354,19168763191,542025639,5936200000000000000,53965767089,3354040,26313266335⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![18686470,121074309334,752095302,126955478479545034,1035828742121902440624,9568623589857739547,9125360152216,621418572502],
  ![18668556,120911568660,750730750,126784832701432248,1034048750529133470996,9547720523671882475,9105425413700,619915746450],
  (19074799502,59251401716369,19065458920,59214980510957),
  (19074799502,59251401716369,19054376942,59168096180263),
  (27781380047,99240251162099,27740506102,99047220089201),
  (28199486099,101309026120827,28158179952,101112903113943),
  (32803282148,124913985856933,32742696925,124606227358787)⟩
private theorem readData:inputs plan=values:=
 readAll 3768 1652 741 1068 710 11307 values (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=⟨true,2069,10953574693,112,67,428098,21261005028,(if q=1 then 32212482569 else 53795547761),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2) :
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
theorem space (x:Point) (d:Domain x) (hs:saved.eval x<=0):plan.Width x.t x.n x.m x.v x.e x.z:=
 by
 apply widths valid d
 obtain ⟨⟨a,b,c,f,g,i,j⟩,pl,ec,tight,hi,ht⟩:=d
 dsimp only [need,plan,Row.eval]
 norm_num
 omega
private def markedBill:Row:=⟨-1000000,-2370798,-1185232,1062815,72994,0,-179412,296926288313⟩
private theorem markCorners (x:Point) (d:Domain x) (sub:tagged.eval x<=0)
 (pk:peak.eval x<=0) (h:markedBill.eval x<=0) (q:ℕ) (hq:q=1\/q=2) :
 MarkedPass plan q x:=by
 unfold MarkedPass
 simp only [<- marked_eq,readData]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩
 ·by_contra! miss
  exact Row.reject d.nn
   (Row.combine 1062815 miss
   (Row.combine 290881993429659614 d.dt
   (Row.combine 3754902919765638514 d.hi
   (Row.combine 4964245342868866080 d.ev
   (Row.times 5540828923940084 h))))) (by decide +kernel)
 ·by_contra! miss
  exact Row.reject d.nn
   (Row.combine 4562125 miss
   (Row.combine 33714132753407013 pk
   (Row.combine 28311740655387621250 d.ev
   (Row.times 23802806128059000 h)))) (by decide +kernel)
 ·by_contra! miss
  exact Row.reject d.nn
   (Row.combine 18248500 miss
   (Row.combine 121462279306008927 pk
   (Row.combine 113189839665217917000 d.ev
   (Row.times 95197323371255000 h)))) (by decide +kernel)
 ·by_contra! miss
  exact Row.reject d.nn
   (Row.combine 1062815 miss
   (Row.combine 581763986021120476 d.dt
   (Row.combine 7509805823102423416 d.hi
   (Row.combine 9928490669136561860 d.ev
   (Row.times 11081657828023356 h))))) (by decide +kernel)
 ·by_contra! miss
  exact Row.reject d.nn
   (Row.combine 1824850 miss
   (Row.combine 26971306156240027 pk
   (Row.combine 22649392495805940000 d.ev
   (Row.times 19042244868333400 h)))) (by decide +kernel)
 ·by_contra! miss
  exact Row.reject d.nn
   (Row.combine 912425 miss
   (Row.combine 12146227907358101 pk
   (Row.combine 11318983952269713200 d.ev
   (Row.times 9519732320068600 h)))) (by decide +kernel)
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 let x:Point:=⟨t,n₀,n₁,n₃,tau,E,N⟩
 Domain x/\(peak.eval x<=0->MarkedPass plan q x)
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (small:0<=N) (sub:N<=E)
 (row:296926288313<=1000000*t+2370798*n₀+1185232*n₁-1062815*n₃-72994*tau+179412*N):
 udx q t n₀ n₁ n₃ E tau N:=by
 let x:Point:=⟨t,n₀,n₁,n₃,tau,E,N⟩
 have d:Domain x:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,small⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,fun pk => markCorners x d (withTag d small sub) pk ?_ q hq⟩
 dsimp only [markedBill,Row.eval,x]
 omega
theorem FGi {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {p:K[X]} {a:Finset I}
 (d:NativeAt f z p a):ucl.urW d.D=udc f:=by
 ext i
 rw[ukj,ucl.urW,Finset.mem_filter]
 simp only [Finset.mem_univ,true_and,d.orders,d.slopeFibre i,d.oddStable i 3 (.inl rfl),d.oddStable i 5 (.inr rfl)]
theorem uAmp {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 ((udc f).card:ℤ)<=(exceptionalCount f:ℤ):=by
 rw[<- uu8.ud4]
 exact Int.ofNat_le.mpr (Finset.card_le_card (uu8.uoc f))
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) d.natDegree (udc f).card):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 let b:Family:=⟨u₀,u₁,q,hq,f,window,kcap,hi,n3,d,red,S,P,Az,native,gap⟩
 have dom:Domain b.pt:=by
  obtain ⟨⟨a,c,e,g,i,j,_⟩,pl,ec,ti,up,ht⟩:=pass.1
  exact ⟨⟨a,c,e,g,i,j,le_rfl⟩,pl,ec,ti,up,ht⟩
 rcases b.base dom with ok|hs
 ·exact ok
 rcases b.gates dom hs with ok|⟨_,pk⟩
 ·exact ok
 have good:=pass.2 (by
  dsimp only [peak,Row.eval,b,Family.pt] at pk ⊢
  omega)
 exact plan.payMarked valid 82300 plan.D valid.deficit priceWitness hq (priced q hq)
  f window kcap hi n3 d red S P Az native (fun z hz => by have:=gap z hz;omega)
  (space b.pt dom hs) good
theorem pay77 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (plane:((f.WF:ℤ)-5242874)+2*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=529398) (ec:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962)
 (tight42:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=322017000+1145*(count f.k 3:ℤ)) (upper:((f.WF:ℤ)-5242874)<=426756) (ht:(d.natDegree:ℤ)<=((f.WF:ℤ)-5242874))
 (row:296926288313<=1000000*((f.WF:ℤ)-5242874)+2370798*(count f.k 0:ℤ)+1185232*(count f.k 1:ℤ)-1062815*(count f.k 3:ℤ)-72994*(d.natDegree:ℤ)+179412*((udc f).card:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ hq f window kcap hi n3 d red S P Az native gap
  (cross_pass q hq _ _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht (Int.natCast_nonneg _) (uAmp f) row)
end uAC4
namespace Guard77
namespace p106
def plan:Plan:=⟨5864,2771,1350,1486,1,17460,660788464,30407443939,228625223,5936200000000000000,240694678125,5544,56083104⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![48393162,489508934796,3548080536,513286764267085164,6513765070960424442354,70114260445801775049,66866240201376,4916754042816],
  ![48364619,489099303667,3544241315,512857235369715490,6506744855604434190830,70021669096851011890,66777938115605,4909661720965],
  (76343271696,375045303664229,76321290645,374907316822260),
  (76343271696,375045303664229,76292636056,374716809902513),
  (76371940785,375235944356315,76292636056,374716809902513),
  (120093859071,696151124775779,119985697883,695320701145732),
  (125061434715,736127501690315,124913284958,734961567718477)⟩
private theorem readData:inputs plan=values:=
 readAll 5864 2771 1350 1486 1 17460 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,873,10751785470,181,148,428017,8980543835,(if q=1 then 19730232153 else 34971298962),0,0⟩,82300,
  ⟨100000000000000,236966522870016,118471888469680,-109378725217026,-7938389102452,12397269505,0,-29286228186575708835⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2771) (b:=2410350870) (c:=2770074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p106
namespace p180
def plan:Plan:=⟨5588,2752,1307,1370,3,16665,662006948,29482369163,228205371,5936200000000000000,219005054041,16530,160547653⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![45873165,445348152028,3475606752,466980875402751268,5677306605995729905720,65750143546632292272,62704289840832,4783303318752],
  ![45845493,444964891602,3471820000,466578998162550819,5670992595577529252214,65662125197601526000,62620348912000,4776355892000],
  (68269895442,322597490212404,68250256910,322477678604972),
  (68269895442,322597490212404,68223291522,322305870301128),
  (68350849908,323113471640448,68277227801,322649548410344),
  (108230220616,603918783569360,108129552245,603173672095832),
  (110393956057,620558072761214,110257401390,619531078755000)⟩
private theorem readData:inputs plan=values:=
 readAll 5588 2752 1307 1370 3 16665 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,872,10970153342,172,147,428018,8964062200,(if q=1 then 19932118390 else 35383310489),0,0⟩,82300,
  ⟨100000000000000,235249219907705,117612688797432,-109412444415803,-8260138519941,35860074271,0,-29156249022629836581⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2752) (b:=2327667296) (c:=2751074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p180
namespace p209
def plan:Plan:=⟨6194,2873,1368,1581,3,18427,634367456,31871550859,238163671,5936200000000000000,269420535876,17256,183845452⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![52952858,563934697182,3954415156,591327749044071044,7907016410853760039964,82365047638992351962,78549513539112,5681505459500],
  ![52922940,563483770612,3950288092,590854918785364492,7898886123235284312968,82260446774957263502,78449758275168,5673600756252],
  (88641869935,458095160017630,88617167839,457932769500812),
  (88641869935,458095160017630,88585708937,457712390380894),
  (88736309668,458756954751647,88648632486,458153219789790),
  (137072132203,831248685683422,136953910416,830299556062410),
  (145580468749,903239132271801,145416614290,901880349035486)⟩
private theorem readData:inputs plan=values:=
 readAll 6194 2873 1368 1581 3 18427 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,910,10792454610,189,144,428021,9354345774,(if q=1 then 20144703232 else 35613342943),0,0⟩,82300,
  ⟨100000000000000,237751217061678,118864841471912,-109366964356415,-7798580035171,35961197054,0,-29344806016769674918⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2873) (b:=2436793658) (c:=2872074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p209
namespace p210
def plan:Plan:=⟨7789,1664,944,2827,2,22885,1092426770,31233032191,138091047,5936200000000000000,193297908424,6664,81812269⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![38093747,467572171254,768599104,490284457788186122,7770555233427812550924,19114532407148642464,18229056926080,639666431040],
  ![38064207,467114429392,767214656,489804481158841471,7761460258374506717488,19076481966409402912,18192769161216,638130617280],
  (90973678955,524699623084600,90924579925,524383812198920),
  (90973678955,524699623084600,90900049538,524181992559940),
  (91022777544,525103660592960,90924579925,524383812198920),
  (115628366259,739396638420952,115509901510,738444485071112),
  (173667689244,1327958295487160,173469463113,1326035360116440)⟩
private theorem readData:inputs plan=values:=
 readAll 7789 1664 944 2827 2 22885 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,528,10982992435,182,230,427935,5432869877,(if q=1 then 16413765160 else 30112203529),0,0⟩,82300,
  ⟨100000000000000,257762575685673,128872577697713,-87012015873885,-3637169913144,59294509177,0,-32977221193205925545⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=1664) (b:=1691545496) (c:=1663074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p210
end Guard77
namespace u52
open Guard77
def Win (x:Point):Prop:=
 0 < p106.ticket.row.eval x\/
 0 < p180.ticket.row.eval x\/
 0 < p209.ticket.row.eval x\/
 0 < p210.ticket.row.eval x\/
 0 < flat.eval x
def udx77 (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩/\Win ⟨t,n₀,n₁,n₃,tau,E,0⟩
private def invoice:Row:=⟨-1000000,-2355321,-1177491,1093916,82106,0,0,291782578249⟩
private theorem select77 (x:Point) (d:Domain x)
 (h:invoice.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp106,hp180,hp209,hp210,hflatplane52⟩:=bad
 exact Row.reject d.nn
  (Row.combine 1428001942663545473568944340813190692371486122000000 hflatplane52
  (Row.combine 22507979235991582343063648687505732757890830857730 hp210
  (Row.combine 5643249024403049277837851543472515961063929228093836 hp209
  (Row.combine 56883214989533909998086065881495487520025797846885436 hp180
  (Row.combine 1265277858873242544891416891612209080729855817982931 hp106
  (Row.times 6381978147269117327363050300890947301167697738242829342716294 h)))))) (by decide +kernel)
theorem cross_pass_proj (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:291782578249<=1000000*t+2355321*n₀+1177491*n₁-1093916*n₃-82106*tau):
 udx77 q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77 _ d ?_⟩
 ·dsimp only [invoice,Row.eval]
  omega
end u52
namespace u52
open Guard77
private theorem dispatch77 (b:Family) (d:Domain b.pt) (w:Win b.pt):b.Paid:=by
 rcases b.base d with paid|hs
 ·exact paid
 rcases w with h|h|h|h|h
 ·exact b.redeem p106.ticket_ok rfl d hs h
 ·exact b.redeem p180.ticket_ok rfl d hs h
 ·exact b.redeem p209.ticket_ok rfl d hs h
 ·exact b.redeem p210.ticket_ok rfl d hs h
 ·exact (b.gates d hs).elim id (fun e => False.elim ((not_lt_of_ge e.1) h))
theorem ugZ77 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx77 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact dispatch77 ⟨u₀,u₁,q,hq,f,window,kcap,hi,n3,d,red,S,P,Az,native,gap⟩ pass.1 pass.2
theorem pay77_proj {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (plane:((f.WF:ℤ)-5242874)+2*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=529398) (ec:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962)
 (tight42:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=322017000+1145*(count f.k 3:ℤ)) (upper:((f.WF:ℤ)-5242874)<=426756) (ht:(d.natDegree:ℤ)<=((f.WF:ℤ)-5242874))
 (row:291782578249<=1000000*((f.WF:ℤ)-5242874)+2355321*(count f.k 0:ℤ)+1177491*(count f.k 1:ℤ)-1093916*(count f.k 3:ℤ)-82106*(d.natDegree:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ77 hq f window kcap hi n3 d red S P Az native gap
  (cross_pass_proj q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht row)
end u52
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open ueX (uj1)
private theorem uow:
 affineMoments 1048575 4352 25372 4352=
  ![9472128,27475485952,0,0x665aa0b7800880,0x518d053d344ac5bc0,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox:
 affineMoments 1048575 4352 25372 25372=
  ![100961678,1387147428022,0,0x142f856b874eacca,0x54133da8158f0cf89f4,0,0,0]:=by
 apply udB 1048575 4352 25372 4352 10510 0 4353 0 4352 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uoy:
 moments 1048575 4352 25372=
  (100961678,1387147428022,0x142f856b874eacca,0x54133da8158f0cf89f4):=by
 rw[uj1,uox];rfl
private theorem uot:
 affineMoments 1048575 4351 25367 4351=
  ![9467776,27456550400,0,0x664891c9316f00,0x5179d680efac97540,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou:
 affineMoments 1048575 4351 25367 25367=
  ![100918900,1386283071100,0,0x142c4d1b1f799d78,0x5401943d6cbaf556da4,0,0,0]:=by
 apply udB 1048575 4351 25367 4351 10508 0 4352 0 4351 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uov:
 moments 1048575 4351 25367=
  (100918900,1386283071100,0x142c4d1b1f799d78,0x5401943d6cbaf556da4):=by
 rw[uj1,uou];rfl
theorem un8 (W q T:ℕ) (h:1048575*25371<=W) (r:q*25371<=T+1):
 (linearDimension 1048575 W 4352 q T 25371 1:ℤ)=
  ((W:ℤ)+1)*(((T:ℤ)+1)*100961678-q*1387147428022) -
   (((T:ℤ)+1)*0x142f856b874eacca-q*0x54133da8158f0cf89f4):=by
 have ss:=ulF 1048575 W 4352 q T 25371 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
 (h:1048575*25366<=W-WF) (r:q*25366<=T-H+1):
 (linearDimension 1048575 (W-WF) 4351 q (T-H) 25366 2:ℤ)=
  ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*100918900-q*1386283071100) -
   (((T:ℤ)-H+1)*0x142c4d1b1f799d78-q*0x5401943d6cbaf556da4):=by
 have cs:=ulF 1048575 (W-WF) 4351 q (T-H) 25366 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,3084,11047136958,267,69,428096,31691472021,(if q=1 then 42736511827 else 69628424124),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 8514 42779 46087281872 808169600 q (187210461*q)
  (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem Xmj:rankKerD 8514 4352=248633975459/\localMoment 8514 4352=0x66a63a5cb5b02:=
 Guard77.readRank (by decide +kernel)
theorem Xls:rankKerD 8513 4351=248524434335/\localMoment 8513 4351=0x6696dc6c8f7c0:=
 Guard77.readRank (by decide +kernel)
theorem VW6:rankKerD 8514 4351=248589063901/\localMoment 8514 4351=0x66a00a5673f7e:=
 Guard77.readRank (by decide +kernel)
theorem Xbd:rankKerD 8512 4351=248459813472/\localMoment 8512 4351=0x668daf0ffb180:=
 Guard77.readRank (by decide +kernel)
theorem VIT:rankKerD 12162 4352=542387404355/\localMoment 12162 4352=5234958984974146:=
 Guard77.readRank (by decide +kernel)
theorem Xig:rankKerD 12160 4351=542090191680/\localMoment 12160 4351=5231171724187200:=
 Guard77.readRank (by decide +kernel)
theorem VHh:rankKerD 12161 4351=542186561087/\localMoment 12161 4351=5232458713800256:=
 Guard77.readRank (by decide +kernel)
theorem Xd3:rankKerD 8892 4352=273692290790/\localMoment 8892 4352=0x74d19bf57426c:=
 Guard77.readRank (by decide +kernel)
theorem VUE:rankKerD 8890 4351=273506614545/\localMoment 8890 4351=0x74b690b9c5646:=
 Guard77.readRank (by decide +kernel)
theorem Xa3:rankKerD 10510 4352=395009007721/\localMoment 10510 4352=0xc0572294ace4e:=
 Guard77.readRank (by decide +kernel)
theorem VZp:rankKerD 10507 4351=394688832702/\localMoment 10507 4351=0xc021b74452e88:=
 Guard77.readRank (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.une
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
def affineWeight (n₀ n₁ n₃ E N:ℤ):ℤ:=
 26731375631-756*(n₀+n₁)+3236*n₃-756*E+7296*N
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 4352:ℤ)*(T+1)-q*(localMoment m 4352) -
  ((rankKerD (m-k) 4351:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 4351))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=187027677*q
 (W+1)*((T+1)*100961678-q*1387147428022-h*0) -
  (T+1)*0x142f856b874eacca+q*0x54133da8158f0cf89f4+h*0 -
  tau*((T+1)*0-q*0-h*0)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=187027677*q
 (W-WF+2)*((T-H+1)*100918900-q*1386283071100-h*0) -
  (T-H+1)*0x142c4d1b1f799d78+q*0x5401943d6cbaf556da4+h*0 -
  tau*((T-H+1)*0-q*0-h*0)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N M zc:ℤ):ℤ:=
 let T:ℕ:=187027677*q
 n₀*localCost q T H 8514 0 +
 (n₁-M)*localCost q T H 8514 1 +
 M*localCost q T H 12162 1 +
 M*(55531680*((T:ℤ)+4352*H+1)) +
 (E-N)*localCost q T H 8514 2 +
 N*localCost q T H 12162 2 +
 nᵣ*localCost q T H 8892 2 +
 n₃*localCost q T H 10510 3 +
 nᵣ*((feeRows 8892 4352 378 25371)*((T:ℤ)+4352*H+1)-170492002317*q) +
 N*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H)-zc*16780800*((T:ℤ)+1)
def zgO (q:ℕ) (de:ℤ):ℤ:=4672*5*(160*de*(188982501*q+1)+19500000000*(320*42*q))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E (N+M)+320*de
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc-2*zgO q de
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*25371+0*tau<=affineWeight n₀ n₁ n₃ E (N+M)+320*de/\
 1048575*25366+0*tau<=affineWeight n₀ n₁ n₃ E (N+M)+320*de-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N M zc de:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
 (ec:E+3*n₃<=285962) (mn:0<=M) (small:0<=N) (nt:N<=51000) (zn:0<=zc) (dn:0<=de) (mm:M<=51000) (dd:de<=426756) (mix73:7296*(N+M)+320*de<=450000000)
 (room:0<=(-88207966:ℤ)-t-0*tau+7296*(N+M)+320*de-756*n₀-756*n₁+5504*n₃)
 (row:318185022631<=1000000*t+2561511*n₀+1280670*n₁-1201544*n₃+0*tau+258500*N+182000*M+330000*zc+60000*de):
 udx q t n₀ n₁ n₃ E tau N M zc de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;(clear * - mn dn room ec ht;omega)
 ·unfold affineWeight;(clear * - mn dn room ec hz;omega)
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,zgO,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    VHh.1,VHh.2,Xmj.1,Xmj.2,Xls.1,Xls.2,VW6.1,VW6.2,Xbd.1,Xbd.2,VIT.1,VIT.2,Xig.1,Xig.2,Xd3.1,Xd3.2,VUE.1,VUE.2,Xa3.1,Xa3.2,VZp.1,VZp.2] <;>
   (clear * - ht room zn dn dd mm mix73 ec mn small nt row hn0 hn1 hv he hz;omega)
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
 (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
 (t n₀ n₁ n₃ E tau N M zc de:ℤ) (pass:udx q t n₀ n₁ n₃ E tau N M zc de):
 0 < rawMargin q H h t n₀ n₁ n₃ E tau N M zc de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N M zc de=
  (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de +
  ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de +
  (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=by
  unfold rawMargin zgO sourcePart cofactorPart groupedDebt localCost;push_cast;ring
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
def wwO (q:ℕ) (de:ℤ):ℤ:=4952*5*(300*de*(188947188*q+1)+19160000000*(600*42*q))
def wjG (q H h:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E (N+M)+600*de
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc-2*wwO q de
def jtQ (q:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*25371+0*tau<=affineWeight n₀ n₁ n₃ E (N+M)+600*de/\
 1048575*25366+0*tau<=affineWeight n₀ n₁ n₃ E (N+M)+600*de-(t+5242874)/\
 0 < wjG q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de/\
 0 < wjG q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de/\
 0 < wjG q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD localMoment in
theorem qhc (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N M zc de:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
 (ec:E+3*n₃<=285962) (mn:0<=M) (small:0<=N) (nt:N<=51000) (zn:0<=zc) (dn:0<=de) (mm:M<=51000) (dd:de<=426756) (mix73:7296*(N+M)+600*de<=450000000)
 (room:0<=(-88207966:ℤ)-t-0*tau+7296*(N+M)+600*de-756*n₀-756*n₁+5504*n₃)
 (row:319076874621<=1000000*t+2561511*n₀+1280670*n₁-1201552*n₃+0*tau+257821*N+181824*M+332584*zc+106288*de):
 jtQ q t n₀ n₁ n₃ E tau N M zc de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;(clear * - mn dn room ec ht;omega)
 ·unfold affineWeight;(clear * - mn dn room ec hz;omega)
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[wjG,wwO,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    VHh.1,VHh.2,Xmj.1,Xmj.2,Xls.1,Xls.2,VW6.1,VW6.2,Xbd.1,Xbd.2,VIT.1,VIT.2,Xig.1,Xig.2,Xd3.1,Xd3.2,VUE.1,VUE.2,Xa3.1,Xa3.2,VZp.1,VZp.2] <;>
   (clear * - ht room zn dn dd mm mix73 ec mn small nt row hn0 hn1 hv he hz;omega)
theorem ugr75 (q H h:ℕ) (hq:q=1\/q=2)
 (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
 (t n₀ n₁ n₃ E tau N M zc de:ℤ) (pass:jtQ q t n₀ n₁ n₃ E tau N M zc de):
 0 < wjG q H h t n₀ n₁ n₃ E tau N M zc de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < wjG q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c0
 have p1:0 < wjG q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c1
 have p2:0 < wjG q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=c2
 have eq:37*(q:ℤ)*wjG q H h t n₀ n₁ n₃ E tau N M zc de=
  (42*(q:ℤ)-H)*wjG q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de +
  ((H:ℤ)-5*q-h)*wjG q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de +
  (h:ℤ)*wjG q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=by
  unfold wjG wwO sourcePart cofactorPart groupedDebt localCost;push_cast;ring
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
end ProximityPrize.SubmissionBinaryLower.une
end
section
section ProofsBandPrice70
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" =>Polynomial K
local notation "LP" =>LocalPoly (Polynomial K)
open scoped Classical
abbrev Key:=(ℕ×ℕ×ℕ×ℕ) × ℕ
def Cell (m s:ℕ) (e:ℕ×ℕ×ℕ×ℕ):=e.1+e.2.1<=s/\depth e<m/\(e.2.1<2\/e.2.2.1=0)
def within (q T:ℕ) (u:Key):=u.2 < T+1-q*localWeight u.1
structure Chart (A:Type) (p:Key->Prop) where
 f:A->Key
 inj:Function.Injective f
 mem:∀u,(∃x,f x=u)↔p u
theorem same {A B:Type} [Fintype A] [Fintype B] {p q:Key->Prop}
 (a:Chart A p) (b:Chart B q) (h:∀u,p u↔q u):Fintype.card A=Fintype.card B:=by
 have eq:Set.range a.f=Set.range b.f:=Set.ext (fun u=>(a.mem u).trans ((h u).trans (b.mem u).symm))
 exact Fintype.card_congr (((Equiv.ofInjective a.f a.inj).trans (show Set.range a.f ≃ Set.range b.f from by rw[eq])).trans
  (Equiv.ofInjective b.f b.inj).symm)
def seeds (m s q T:ℕ):Chart (Seeds m s q T) (fun u=>Cell m s u.1/\within q T u) where
 f x:=(x.1.1,x.2.val)
 inj:=by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ h
  change (a,b)=(c,d) at h
  cases Prod.mk.inj h with
  | intro e g =>cases e;cases g;rfl
 mem:=by
  rintro ⟨⟨k,j,a,b⟩,i⟩
  constructor
  ·rintro ⟨⟨⟨e,he⟩,⟨t,ht⟩⟩,h⟩
   change (e,t)=((k,j,a,b),i) at h
   obtain ⟨rfl,rfl⟩:=Prod.mk.inj h
   exact ⟨(ujg _ _ _ _ _ _).mp he,ht⟩
  ·rintro ⟨hc,ht⟩
   exact ⟨⟨⟨_,(ujg m s k j a b).mpr hc⟩,i,ht⟩,rfl⟩
def qDD {A:Type} {p:Key->Prop} (a:Chart A p) (q:Key->Prop):
 Chart {x:A//q (a.f x)} (fun u=>p u/\q u) where
 f x:=a.f x.1
 inj:=fun _ _ h=>Subtype.ext (a.inj h)
 mem:=by
  intro u
  rw [<-a.mem]
  constructor
  ·rintro ⟨x,rfl⟩
   exact ⟨⟨x.1,rfl⟩,x.2⟩
  ·rintro ⟨⟨x,rfl⟩,h⟩
   exact ⟨⟨x,h⟩,rfl⟩
def picked (n m s r J q T:ℕ):Chart (Pick n m s r J q T)
 (fun u=>(Cell n s u.1/\within q T u)/\chosen m r J u.1):=
 qDD (seeds n s q T) (fun u=>chosen m r J u.1)
theorem qaQ (n m s J q T:ℕ) (hn:m<=n) (hj:2*m+s<=J+2):
 Fintype.card (Pick n m s s J q T)=Fintype.card (Seeds m s q T):=by
 refine same (picked _ _ _ _ _ _ _) (seeds _ _ _ _) ?_
 rintro ⟨⟨k,j,a,b⟩,i⟩
 simp only[Cell,depth,chosen,within,localWeight]
 omega
def xKx {A B:Type} {p q:Key->Prop} (a:Chart A p) (b:Chart B q)
 (hd:∀u,p u->q u->False):Chart (A ⊕ B) (fun u=>p u\/q u) where
 f:=Sum.elim a.f b.f
 inj:=by
  rintro (x|x) (y|y) h
  ·exact congrArg _ (a.inj h)
  ·exact False.elim (hd (b.f y) ((a.mem _).mp ⟨x,h⟩) ((b.mem _).mp ⟨y,rfl⟩))
  ·exact False.elim (hd (a.f y) ((a.mem _).mp ⟨y,rfl⟩) ((b.mem _).mp ⟨x,h⟩))
  ·exact congrArg _ (b.inj h)
 mem:=by
  intro u
  rw [<-a.mem,<-b.mem]
  constructor
  ·rintro ⟨x|y,h⟩
   ·exact .inl ⟨x,h⟩
   ·exact .inr ⟨y,h⟩
  ·rintro (⟨x,h⟩|⟨x,h⟩)
   ·exact ⟨.inl x,h⟩
   ·exact ⟨.inr x,h⟩
def len (q T j k b:ℕ):ℕ:=T+1-q*(k+j+2*b)
abbrev High (s r q T:ℕ) (N:ℕ->ℕ->ℕ):=
 Σ h:Fin (s-r),Σ k:Fin (h.val+1),Σ b:Fin (N (s-h.val) k.val),Fin (len q T (s-h.val) k.val b.val)
def upper (s r q T:ℕ) (N:ℕ->ℕ->ℕ):Chart (High s r q T N)
 (fun u=>r<u.1.2.1/\u.1.1+u.1.2.1<=s/\u.1.2.2.1=0/\
  u.1.2.2.2<N u.1.2.1 u.1.1/\within q T u) where
 f v:=((v.2.1.val,s-v.1.val,0,v.2.2.1.val),v.2.2.2.val)
 inj:=by
  rintro ⟨⟨h,hh⟩,⟨k,hk⟩,⟨b,hb⟩,⟨i,hi⟩⟩ ⟨⟨j,hj⟩,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ h0
  change ((k,s-h,0,b),i)=((x,s-j,0,y),z) at h0
  simp only [Prod.mk.injEq,true_and] at h0
  have he:h=j:=by omega
  subst j
  obtain ⟨⟨rfl,_,rfl⟩,rfl⟩:=h0
  rfl
 mem:=by
  rintro ⟨⟨k,j,a,b⟩,i⟩
  constructor
  ·rintro ⟨⟨⟨t,ht⟩,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩,h⟩
   change ((x,s-t,0,y),z)=((k,j,a,b),i) at h
   simp only [Prod.mk.injEq] at h
   obtain ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩:=h
   change x<t+1 at hx
   exact ⟨show r<s-t by omega,show x+(s-t)<=s by omega,rfl,hy,hz⟩
  ·rintro ⟨hj,hk,ha,hb,hi⟩
   change a=0 at ha
   subst a
   change r<j at hj
   change k+j<=s at hk
   have e:s-(s-j)=j:=by omega
   refine ⟨⟨⟨s-j,by omega⟩,⟨k,?_⟩,⟨b,?_⟩,⟨i,?_⟩⟩,?_⟩
   ·exact (show k<s-j+1 by omega)
   ·change b<N (s-(s-j)) k
    rw[e];exact hb
   ·change i<len q T (s-(s-j)) k b
    rw[e];exact hi
   ·change ((k,s-(s-j),0,b),i)=_
    rw[e]
abbrev Low (m s r q T:ℕ):={x:Seeds m s q T//x.1.1.2.1<=r}
def xTZ (m s r q T:ℕ) (N:ℕ->ℕ->ℕ):
 Chart (Low m s r q T ⊕ High s r q T N)
 (fun u=>((Cell m s u.1/\within q T u)/\u.1.2.1<=r)\/
  (r<u.1.2.1/\u.1.1+u.1.2.1<=s/\u.1.2.2.1=0/\
  u.1.2.2.2<N u.1.2.1 u.1.1/\within q T u)):=
 xKx (qDD (seeds m s q T) (fun u=>u.1.2.1<=r)) (upper s r q T N)
  (fun _ h g=>not_le.mpr g.1 h.2)
def zHx (m _j k:ℕ):ℕ:=m-k
def zvQ (J j k:ℕ):ℕ:=(J+2-j-k)/2
theorem qjQ (m s r q T:ℕ) (hr:1<=r):
 Fintype.card (Seeds m s q T)=Fintype.card (Low m s r q T)+Fintype.card (High s r q T (zHx m)):=by
 rw[<-Fintype.card_sum]
 refine same (seeds _ _ _ _) (xTZ m s r q T (zHx m)) ?_
 rintro ⟨⟨k,j,a,b⟩,i⟩
 simp only[Cell,depth,within,localWeight,zHx]
 omega
theorem qob (n m s r J q T:ℕ) (hr:1<=r) (hn:m<=n) (hn':J<n) (hj:2*m+r<=J+2):
 Fintype.card (Pick n m s r J q T)=Fintype.card (Low m s r q T)+Fintype.card (High s r q T (zvQ J)):=by
 rw[<-Fintype.card_sum]
 refine same (picked _ _ _ _ _ _ _) (xTZ m s r q T (zvQ J)) ?_
 rintro ⟨⟨k,j,a,b⟩,i⟩
 simp only[Cell,depth,chosen,within,localWeight,zvQ]
 omega
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" =>Polynomial K
local notation "LP" =>LocalPoly (Polynomial K)
open scoped Classical
def block (q T j k n:ℕ):ℤ:=∑ b∈ Finset.range n,(len q T j k b:ℤ)
def line (q T j:ℕ) (N:ℕ->ℕ->ℕ) (h:ℕ):ℤ:=
 ∑ k∈ Finset.range h,block q T j k (N j k)
def count (s r q T:ℕ) (N:ℕ->ℕ->ℕ):ℤ:=
 ∑ h∈ Finset.range (s-r),line q T (s-h) N (h+1)
theorem zbd (s r q T:ℕ) (N:ℕ->ℕ->ℕ):
 (Fintype.card (High s r q T N):ℤ)=count s r q T N:=by
 simp only [High,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
 unfold count line block
 simp only [<-Fin.sum_univ_eq_sum_range]
theorem uApz (q T H j k u v:ℕ) (hu:u<=v):
 block q T j k v-block q (T-H) j k u<=
  ((v:ℤ)-u)*(T+1)+(u:ℤ)*H:=by
 have aux:block q T j k u<=block q (T-H) j k u+(u:ℤ)*H:=by
  unfold block
  have z:(u:ℤ)*H=∑ _∈Finset.range u,(H:ℤ):=by simp
  rw [z,<-Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  unfold len
  omega
 induction v,hu using Nat.le_induction with
 | base=>simpa using (by linarith:block q T j k u-block q (T-H) j k u<=(u:ℤ)*H)
 | succ v hv ih =>
  have e:block q T j k (v+1)=block q T j k v+len q T j k v:=Finset.sum_range_succ _ _
  have w:(len q T j k v:ℤ)<=(T:ℤ)+1:=by unfold len;omega
  rw [e];push_cast;linarith
theorem uApy (q T H j k u v:ℕ) (hu:u<=v) (h:j+k+2*v<=30000):
 ((v:ℤ)-u)*((T:ℤ)+1-30000*q)<=
  block q T j k v-block q (T-H) j k u:=by
 have aux:block q (T-H) j k u<=block q T j k u:=by
  apply Finset.sum_le_sum
  intro b _
  unfold len
  omega
 induction v,hu using Nat.le_induction with
 | base =>simpa using sub_nonneg.mpr aux
 | succ v hv ih =>
  have e:block q T j k (v+1)=block q T j k v+len q T j k v:=Finset.sum_range_succ _ _
  have bd:=Nat.mul_le_mul_left q (show k+j+2*v<=30000 by omega)
  rw[Nat.mul_comm q 30000] at bd
  have w:(T:ℤ)+1-30000*q<=len q T j k v:=by unfold len;omega
  rw [e];push_cast;linarith [ih (by omega)]
def gap (j k:ℕ):ℤ:=(zvQ 25371 j k:ℤ)-zvQ 25366 j k
theorem jDm (j h:ℕ) (he:j+h<=4352):
 2*(∑k∈Finset.range h,gap j k)<=5*h+1:=by
 have e:∑k∈Finset.range h,gap j k=
  2*h+(zvQ 25371 j 0:ℤ)-zvQ 25371 j h:=by
  induction h with
  | zero=>simp
  | succ h ih=>
   rw[Finset.sum_range_succ,ih (by omega)]
   unfold gap zvQ
   omega
 rw[e]
 unfold zvQ
 omega
theorem shared (q T H j k:ℕ) (he:j+k<=4352) (hH:H<=42*q):
 block q T j k (zvQ 25371 j k)-block q (T-H) j k (zvQ 25366 j k) -
 (block q T j k (zHx 12162 j k)-block q (T-H) j k (zHx 12160 j k))<=
  (gap j k-2)*(T+1)+610000*q:=by
 have hu:=uApz q T H j k (zvQ 25366 j k) (zvQ 25371 j k) (by unfold zvQ;omega)
 have hl:=uApy q T H j k (zHx 12160 j k) (zHx 12162 j k)
  (by unfold zHx;omega) (by unfold zHx;omega)
 have diff:(zHx 12162 j k:ℤ)-zHx 12160 j k=2:=by unfold zHx;omega
 have fee:(zvQ 25366 j k:ℤ)*H<=550000*q:=by
  have he:=Nat.mul_le_mul (show zvQ 25366 j k<=13000 by unfold zvQ;omega) hH
  exact_mod_cast (show zvQ 25366 j k*H<=550000*q by omega)
 rw [diff] at hl
 unfold gap
 linarith only [hu,hl,fee]
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" =>Polynomial K
local notation "LP" =>LocalPoly (Polynomial K)
open scoped Classical
def fee (q T H j h:ℕ) (A B:ℕ->ℕ->ℕ):ℤ:=
 line q T j A (h+1)-line q (T-H) j B h
theorem wxu (q T H j h:ℕ) (he:j+h=4352) (hH:H<=42*q):
 2*(fee q T H j h (zvQ 25371) (zvQ 25366)-fee q T H j h (zHx 12162) (zHx 12160))<=
 (3*(h:ℤ)-3303)*(T+1)+(1220000*(h:ℤ)+730000000)*q:=by
 have hu:=uApz q T H j h 0 (zvQ 25371 j h) (by omega)
 have hl:=uApy q T H j h 0 (zHx 12162 j h) (by omega) (by unfold zHx;omega)
 have n1:(zvQ 25371 j h:ℤ)=10510:=by unfold zvQ;omega
 have n2:(zHx 12162 j h:ℤ)=12162-h:=by unfold zHx;omega
 have z:block q (T-H) j h 0=0:=by simp [block]
 rw[n1,z] at hu
 rw[n2,z] at hl
 push_cast at hu hl
 have sum:line q T j (zvQ 25371) h-line q (T-H) j (zvQ 25366) h-
  (line q T j (zHx 12162) h-line q (T-H) j (zHx 12160) h)<=
  ((∑k∈Finset.range h,gap j k)-2*h)*(T+1)+610000*h*q:=by
  have l:=Finset.sum_le_sum (s:=Finset.range h)
   (fun k hk=>shared q T H j k (by have:=Finset.mem_range.mp hk;omega) hH)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.sum_mul,Finset.sum_const,
   Finset.card_range,nsmul_eq_mul] at l
  unfold line
  linarith only[l]
 have g:=mul_le_mul_of_nonneg_right (jDm j h he.le) (show (0:ℤ)<=T+1 by positivity)
 have step (N:ℕ->ℕ->ℕ):line q T j N (h+1)=line q T j N h+block q T j h (N j h):=
  Finset.sum_range_succ _ _
 unfold fee
 rw[step,step]
 linarith only[hu,hl,sum,g,show (0:ℤ)<=q by positivity,show (0:ℤ)<=(h:ℤ)*q by positivity]
theorem qYr (q T H r s:ℕ) (hs:r<s) (A B:ℕ->ℕ->ℕ):
 count s r q T A-count (s-1) r q (T-H) B=
  ∑h∈Finset.range (s-r),fee q T H (s-h) h A B:=by
 unfold count fee
 rw [Finset.sum_sub_distrib]
 congr 1
 rw [show s-r=s-1-r+1 by omega,Finset.sum_range_succ']
 have hz:line q (T-H) (s-0) B 0=0:=by simp [line]
 rw [hz,add_zero]
 apply Finset.sum_congr rfl
 intro h _
 rw [show s-1-h=s-(h+1) by omega]
theorem xEi (q T H:ℕ) (hH:H<=42*q):
 count 4352 952 q T (zvQ 25371)-count 4351 952 q (T-H) (zvQ 25366) -
 (count 4352 952 q T (zHx 12162)-count 4351 952 q (T-H) (zHx 12160))<=
 (3052350:ℤ)*(T+1)+5000000000000*q:=by
 have sumBound (n:ℕ) (hn:n<=3400):
  4*∑h∈Finset.range n,(fee q T H (4352-h) h (zvQ 25371) (zvQ 25366)-
   fee q T H (4352-h) h (zHx 12162) (zHx 12160))<=
  (3*(n:ℤ)*(n-1)-6606*n)*(T+1)+(1220000*(n:ℤ)*(n-1)+1460000000*n)*q:=by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[Finset.sum_range_succ]
   push_cast
   linarith only[ih (by omega),wxu q T H (4352-n) n (by omega) hH]
 have h:=sumBound 3400 le_rfl
 rw [Finset.sum_sub_distrib] at h
 rw [qYr q T H 952 4352 (by decide),qYr q T H 952 4352 (by decide)]
 change 4*((∑h∈Finset.range (4352-952),_)-(∑h∈Finset.range (4352-952),_))<=_ at h
 push_cast at h
 linarith only[h,show (0:ℤ)<=q by positivity]
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" =>Polynomial K
local notation "LP" =>LocalPoly (Polynomial K)
open scoped Classical
theorem uAmo (q T H:ℕ) (hH:H<=42*q):
 (Fintype.card (Pick (pad 25371) 12162 4352 952 25371 q T):ℤ)-
  Fintype.card (Pick (pad 25371-2) 12160 4351 952 25366 q (T-H))<=
 (Fintype.card (Seeds 12162 4352 q T):ℤ)-Fintype.card (Seeds 12160 4351 q (T-H))+
  ((3052350:ℤ)*(T+1)+5000000000000*q):=by
 rw[qob _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
  qob _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
  qjQ 12162 4352 952 q T (by decide),qjQ 12160 4351 952 q (T-H) (by decide)]
 push_cast
 rw [zbd,zbd,zbd,zbd]
 linarith only[xEi q T H hH]
end
end ProximityPrize.SubmissionBinaryLower.uia
end ProofsBandPrice70
section ProofsOuterBand72
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH uda
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
open uia
open scoped Classical
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem uCPJ {w W WF s q T H J JB:ℕ}
 (hw:1< w) (hs:1<=s) (hH:H<=T) (hJB:J<=JB) (hJ:5<=J)
 (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
 (orders primaryOrder:I->ℕ) (reg:R->I) (bad:B->I) (regularDepth:R->ℕ) (exceptionalDepth:B->ℕ)
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (hirrK:Irreducible (liftCRat F))
 (total:totalDegree F=5)
 (fdeg:∀ j,(F.coeff j).natDegree<=5)
 (quartic:(F.coeff 1).natDegree=4)
 (kreg: ∀ r,orders (reg r)=2\/orders (reg r)=1/\
  ((F.coeff 0).coeff 5).eval (Polynomial.C (x (reg r)))=0/\und.quartic F (x (reg r))=0)
 (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
 (exactOrd:∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
 (a L:B->Fibre K) (db:B->ℕ)
 (hd:∀ i,db i<=JB) (hLne:∀ i,L i≠0)
 (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
 (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
 (haN:∀ i,a i≠0) (hf0:∀ i,(localized (x (bad i)) (y (bad i)) fc).coeff 0=a i*L i)
 (l:ℕ) (hl:l<s) (rho:I->ℕ) (hp:∀i,1<=rho i) (hb:∀i,rho (bad i)=l)
 (hx:∀i,rho i<s->∃j,bad j=i)
 (hm:∀i,primaryOrder i<=pad J) (he:∀i,exceptionalDepth i<=J)
 {hE:(K[X])[X]} {bd Mx Nz Dw:ℕ} (gate:uiU.Gate F hE H)
 (wCap:wdeg w F<=Dw+5*w) (lm:W+(J-4)*Dw<2*Mx) (ln:T+(J-4)*H<Nz)
 (surplus:(∑ i,Fintype.card (Pick (pad J) (primaryOrder i) s (rho i) (uo0 J s (rho i)) q T))+
  (∑ r,Fintype.card (uom.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)))+
  Fintype.card (ud2 B l JB T H exceptionalDepth)+
  Module.finrank K (uiU.Batch hE s bd Mx Nz H)+
  Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
  Fintype.card (TotalSlots w W s q T J)+
   (∑ i,Fintype.card (Pick (pad J-orders i) (primaryOrder i-orders i) (s-1) (rho i) (uo0 J s (rho i)-5) q (T-H)))+
   Fintype.card (ud7 B l JB T H exceptionalDepth db)):
 ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
  uiU.Paid F (source q T u) hE bd/\
  resultant F (source q T u) 1 s≠0/\totalDegree (source q T u)<=J/\
  (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
   localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i))/\
  (∀ r:R,∀ l< regularDepth r,∀ j,resultantOrder (primaryOrder (reg r)) (orders (reg r)) s<=2*l+j->j<=J+4*s->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
  (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
   (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=TotalSlots w W s q T J->K
 let V:=AV K primaryOrder orders rho J s q T H
 let C:=ud7 B l JB T H exceptionalDepth db->K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁:(U×V)→ₗ[K](Global K w W s q T×V):=
  ((udH.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(udH.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(uia.system primaryOrder orders rho x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows:((U×V)×C)→ₗ[K]((r:R)->uom.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)->K):=
  LinearMap.pi (fun i =>
   (uom.qai F (x (reg i)) (y (reg i)) (orders (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i:B):C→ₗ[K] ut0 K l JB T H (db i) (exceptionalDepth i):=
  LinearMap.pi fun j =>LinearMap.pi fun t =>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] Eqs49 K l JB T H (exceptionalDepth i):=
  (ug8.urh (bf i) (a i) (L i)
   (uia.residual primaryOrder orders rho x y fc (bad i))).comp
   ((L₁.comp (LinearMap.fst K (U×V) C)).prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows:((U×V)×C)→ₗ[K](ud2 B l JB T H exceptionalDepth->K):=
  LinearMap.pi fun r =>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let ERows:=(uiU.zoW F hE w W s q T H bd Mx Nz J).comp sourceRead
 let rows:=primaryRows.prod (regularRows.prod (BRows.prod ERows))
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H:=
  umH.Sharp.uAHz (by omega) _ _ (hy (bad r)) fc F heq height fdeg slope (bad0 r) j
 have bfCap:=uBPQ hw0 fc (J:=5) (by rw[<-heq,total])
 have contact (u:U) (v:V)
  (h:uia.system primaryOrder orders rho x y fc (udH.extend w W s q T J u,v)=0):=
  uDHe primaryOrder orders rho x y fc hw0 hs hJ hH hm hy bfCap hfc
   (udH.extend w W s q T J u,v)
   (uBPQ hw0 _ (u5o hw0 u)) h
 have unique:∀ u,rows u=0->out u=0->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:uia.system primaryOrder orders rho x y fc (udH.extend w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:udH.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=by
   funext i
   have con:=contact u v p i
   rw[uu] at con
   let g:=uia.residual primaryOrder orders rho x y fc (J:=J) (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (H:=H) i
   have eg:g (0,v)=0-localized (x i) (y i) fc*zwa (wqs (v i)):=by
    change localized (x i) (y i) (decode (width q T) (0:Global K w W s q T))-(localized (x i) (y i) fc*zwa (wqs (v i)))=_
    have zz:localized (x i) (y i) (decode (width q T) (0:Global K w W s q T))=0:=(localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (x i) (y i)).map_zero
    rw[zz]
   unfold g at eg
   rw[eg] at con
   apply uDzU (hp i) _ (ord i) (exactOrd i) _ (v i) con
   intro hi
   obtain ⟨j,rfl⟩:=hx i hi
   exact ⟨by rw[hf0];exact mul_ne_zero (haN j) (hLne j),fun t=>(hf j t).slope⟩
  have ez:BRows ((u,v),z)=0:=congrArg (fun p =>p.2.2.1) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=uia.residual primaryOrder orders rho x y fc (J:=J) (W:=W) (s:=s) (q:=q) (T:=T) (H:=H) (bad i)
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    ((udH.extend w W s q T J u,v),zread i z)=0 at et
   rw[uu,vz,show ((0:Global K w W s q T),(0:V))=0 from rfl] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (l+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.uAP6 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
  Module.finrank K (RV K primaryOrder rho J s q T ×
   (((r:R)->uom.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)->K)×((ud2 B l JB T H exceptionalDepth->K)×uiU.Batch hE s bd Mx Nz H)))+
   Module.finrank K (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
    (J-5)->K)<Module.finrank K ((U×V)×C):=by
  simp only[RV,U,V,C,AV,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id,Module.finrank_pi,Module.finrank_pi_fintype,Finset.card_univ,nsmul_eq_mul] using surplus
 have sz':Module.finrank K (RV K primaryOrder rho J s q T ×
  (((r:R)->uom.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)->K)×((ud2 B l JB T H exceptionalDepth->K)×uiU.Batch hE s bd Mx Nz H)))+
  Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
   (J-totalDegree F)->K)<Module.finrank K ((U×V)×C):=by
  rw[slope,total]
  exact sz
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=uAAh rows out
  (totalMultiples F w W s q T J) unique sz'
 let U':=udH.extend w W s q T J u
 have hp:uia.system primaryOrder orders rho x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=uAWX F w W s q T J hw0 hirr (by omega) inv hirrK u notBad
 let v':=zIf primaryOrder orders rho v
 let v0:Aux K primaryOrder orders s 1 q T H:=fun i=>zn6 (Nat.sub_le_sub_right (hm i) (orders i)) (v' i)
 have hit:ERows ((u,v),z)=0:=congrArg (fun p=>p.2.2.2) zero
 have pay:=uiU.paid (b:=bd) (M:=Mx) (N:=Nz) (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) hw0 hJ slope inv fdeg quartic height wCap gate lm ln U' (u5o hw0 u) hit
 refine ⟨U',v0,pay,slope ▸ proper,u5o hw0 u,?_,?_,?_⟩
 ·intro i
  exact uDyq (hm i) (v' i) _ _ (ord i) (contact u v hp i).1
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p =>p.2.1) zero
  intro i l hl j lo hi
  have eo:uom.qai F (x (reg i)) (y (reg i)) (orders (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H) U'=0:=
   congrFun er i
  exact uom.qPA F (x (reg i)) (y (reg i)) (orders (reg i)) (primaryOrder (reg i)) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo (fdeg 0) quartic.le inv (kreg i)
   (fun a _ h =>u5n (upw.mp (u5o hw0 u)) a h) l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p =>p.2.2.1) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=uia.residual primaryOrder orders rho x y fc (J:=J) (W:=W) (s:=s) (q:=q) (T:=T) (H:=H) (bad i)
  change ug8.urh (bf i) (a i) (L i) g ((U',v),zread i z)=0 at e
  have gr (j:ℕ) (hj:j<exceptionalDepth i):Bounds ((g (U',v)).coeff j) (l+2*j) JB T:=by
   have hr:rho (bad i)<s:=by rw[hb];exact hl
   have h:=(contact u v hp (bad i)).2 hr j (by rw[uo0,if_pos hr];have:=he i;omega)
   rw[uo0,if_pos hr,hb] at h
   exact h.mono le_rfl hJB le_rfl
  have ht:=uBlY (bf i) (a i) (L i) g ((U',v),zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
  have hs':=restore (bf i) (a i) (L i) (hf0 i) (exceptionalDepth i)
   (g (U',v)) (zwa (v' (bad i))) ht
  change remainderConditions (bf i) (a i) (L i) (exceptionalDepth i)
   (localized (x (bad i)) (y (bad i)) (decode (width q T) U')-bf i*zwa (v' (bad i))+bf i*zwa (v' (bad i))) at hs'
  rwa [sub_add_cancel] at hs'
section
open ucK uck ucz ubo ujb
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority:=high) "X" =>Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem uCIa (n:ℕ) (h:n<=5):
 Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem uBdm {w W WF s q T H J JB:ℕ}
 (hw:1< w) (hs:1<=s) (hH:H<=T) (hJB:J<=JB) (hJ:5<=J)
 (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
 (regularSites:Finset I) (depth:ℕ)
 (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
 (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
 (mark: ∀ i,b i≠0->
  (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (fweight:wdeg w F<=WF) (hwf:w-1<=WF)
 (quartic:(F.coeff 1).natDegree=4)
 (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
 (fdeg: ∀ j,(F.coeff j).natDegree<=5)
 (hirrK:Irreducible (liftCRat F))
 (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
 (hy: ∀ i,(y i).natDegree<=q)
 (total:totalDegree F=5)
 (kreg: ∀ r,k (reg r)=2\/k (reg r)=1/\
  ((F.coeff 0).coeff 5).eval (Polynomial.C (x (reg r)))=0/\und.quartic F (x (reg r))=0)
 (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
 (L:E->Fibre K) (db:E->ℕ)
 (hd: ∀ i,db i<=JB) (hLne: ∀ i,L i≠0)
 (er5: ∀ i,er i<=5) (hL: ∀ i,Bounds (L i) 0 (db i) H)
 (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
  (X:Fibre K)^(er r)*L r)
 (bad0: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)
 (l:ℕ) (hl:l<s) (rho:I->ℕ) (hp:∀i,1<=rho i) (hb:∀i,rho (ex i)=l)
 (hx:∀i,rho i<s->∃j,ex j=i)
 (hm:∀i,m i<=pad J) (he:∀i,be i<=J)
 {hE:(K[X])[X]} {bd Mx Nz Dw:ℕ} (gate:uiU.Gate F hE H)
 (wCap:wdeg w F<=Dw+5*w) (lm:W+(J-4)*Dw<2*Mx) (ln:T+(J-4)*H<Nz)
 (surplus:(∑ i,Fintype.card (Pick (pad J) (m i) s (rho i) (uo0 J s (rho i)) q T))+
  (∑ r:R,Fintype.card (uom.Sites (k (reg r)) (m (reg r)) s (br r) J q (T+s*H)))+
  Fintype.card (ud2 E l JB T H be)+
  Module.finrank K (uiU.Batch hE s bd Mx Nz H)+
  Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
  Fintype.card (TotalSlots w W s q T J)+
   (∑ i,Fintype.card (Pick (pad J-k i) (m i-k i) (s-1) (rho i) (uo0 J s (rho i)-5) q (T-H)))+
   Fintype.card (ud7 E l JB T H be db)):
 ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
  excluded.card<=Fintype.card R*H/\
  (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1))/\
  (∀ i,resultantOrder (m i) (k i) s<=
   lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0))/\
  ∀ z∉excluded,uiU.Clear x F hE z->∀ (P:K[X]) (fits:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0->
   (∀ i,i∈fits↔P.eval (x i)=(y i).eval z)->
   W<2*bd*hE.natDegree+(∑ i,if i∈fits then 2*m i else 2*b i)->
   BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,pay,proper,capG,primary,rtests,etests⟩:=uCPJ hw hs hH hJB hJ x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK total fdeg quartic kreg ord exactOrd (fun i=>(X:Fibre K)^er i) L db hd hLne
  (fun i=>uCIa (er i) (er5 i)) hL bad0
  (fun i=>pow_ne_zero _ X_ne_zero) exForm l hl rho hp hb hx hm he gate wCap lm ln surplus
 have bound:=uq4 F (source q T u) s J (fdeg 0) quartic.le capG
 exact uBdn hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord
  (fun r =>(kreg r).imp_right fun h=>⟨h.1,h.2.2⟩) regF u v pay proper bound primary rtests L exForm etests
end
end ProximityPrize.SubmissionBinaryLower.udj
end ProofsOuterBand72
section ProofsTopBand70Core
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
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
theorem ue9 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=(uc1.exceptions f).card:=rfl
theorem ud4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
theorem uoc {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):udc f ⊆ excTwo f:=by
 intro i hi
 obtain ⟨k,ex,_⟩:=ukj.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩
theorem u87 (w₀ n:ℕ):
 (∑ j∈Finset.range n,(((w₀:ℤ)+2*j+1)))=(n:ℤ)*(w₀+n):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
theorem u86 (w₀ J₀ n:ℕ):
 (∑ j∈Finset.range n,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=
  (n:ℤ)*(w₀+n)*(J₀+1)+(n:ℤ)*(n-1)*(3*(w₀:ℤ)+1+4*n):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
noncomputable def uty {E:Finset I} (zc:Finset I) (i:↥E):ℕ:=if i.val∈zc then 0 else 1
theorem u82 (w₀ J₀:ℕ) (hj:1<=J₀) (E zc:Finset I) (sub:zc⊆E) (T H:ℕ) (ht:H<=T) (b:ℕ) (cost extra:ℤ)
 (cs:(b:ℤ)*(w₀+b)=cost) (es:(b:ℤ)*(w₀+b)*(J₀+1)+(b:ℤ)*(b-1)*(3*(w₀:ℤ)+1+4*b)=extra):
  (Fintype.card (ud2 ↥E w₀ J₀ T H (fun _=>b)):ℤ) -
   Fintype.card (ud7 ↥E w₀ J₀ T H (fun _=>b) (uty zc))<=
   (E.card:ℤ)*(cost*((T:ℤ)+1)+extra*H)-(zc.card:ℤ)*cost*((T:ℤ)+1):=by
 have single (db:ℕ) (one:ℤ) (hd:db=0/\one=1\/db=1/\one=0):
  (∑ i:Fin b,(((ugH w₀ J₀ T H i.val).card:ℤ)-(ugN w₀ J₀ T H db i.val).card))<=
   cost*((T:ℤ)+1)+extra*H-cost*(one*((T:ℤ)+1)):=by
  have c:(∑ j∈Finset.range b,((w₀:ℤ)+2*j+1))=cost:=by rw[u87,cs]
  have d:(∑ j∈Finset.range b,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=extra:=by rw[u86,es]
  rw[<- c,<- d,<- Fin.sum_univ_eq_sum_range,<- Fin.sum_univ_eq_sum_range,
   Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,<- Finset.sum_add_distrib,<- Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db<=J₀+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have h0:0<=((w₀:ℤ)+2*(i:ℕ)+1)*H:=by positivity
  have h3:0<=((w₀:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>norm_num<;>linarith only[h0,h3]
 have point (i:↥E):
  (∑ j:Fin b,(((ugH w₀ J₀ T H j.val).card:ℤ)-(ugN w₀ J₀ T H (uty zc i) j.val).card))<=
  cost*((T:ℤ)+1)+extra*H-cost*((if i.val∈zc then (1:ℤ) else 0)*((T:ℤ)+1)):=by
  apply single
  unfold uty
  split<;>simp
 have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _ =>point i
 have cnt:(∑ i:↥E,if i.val∈zc then (1:ℤ) else 0)=(zc.card:ℤ):=by
  have eq:E.filter (·∈zc)=zc:=
   (Finset.filter_mem_eq_inter).trans (Finset.inter_eq_right.mpr sub)
  rw[<-Finset.attach_eq_univ]
  simpa only[<-Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one] using
   (Finset.sum_attach E (fun i=>if i∈zc then (1:ℤ) else 0))
 rw[Finset.sum_sub_distrib,<- Finset.mul_sum,<- Finset.sum_mul,cnt,Finset.sum_const,Finset.card_univ,
  Fintype.card_coe,nsmul_eq_mul] at all
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum]
 simp only[Finset.sum_sub_distrib] at all
 linarith only[all]
theorem tail_debt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (zc:Finset I) (sub:zc⊆udc f) (T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 ↥(udc f) 952 25371 T H (fun _=>3648)):ℤ) -
  Fintype.card (ud7 ↥(udc f) 952 25371 T H (fun _=>3648) (uty zc))<=
  ((udc f).card:ℤ)*(16780800*((T:ℤ)+1)+657908420544*H)-(zc.card:ℤ)*16780800*((T:ℤ)+1):=by
 exact u82 952 25371 (by decide) (udc f) zc sub T H ht 3648 _ _ (by norm_num) (by norm_num)
section
open ujb ufW ucV
local notation (priority:=high) "X" =>Polynomial.X
noncomputable def uo7 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=>f.k i=2/\exceptional f i/\
  ((evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0\/
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0)/\
  (taylor (linePow u₀ u₁ q i) (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4=0
theorem uDAx {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):uo7 f⊆udc f:=by
 intro i h
 obtain ⟨two,bad,hc,_⟩:=(Finset.mem_filter.mp h).2
 exact ukj.mpr ⟨two,bad,hc⟩
private theorem uDh4 {R:Type*} [CommRing R] (p:R[X]) (x:R) (n k:ℕ)
 (d:p.natDegree< n):
 (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)):=by
 nth_rw 1 [p.as_sum_range' n d]
 simp only[map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
private theorem uBjz (p:K[X][X]) (x:K[X]) (de:p.natDegree<=5):
 (taylor x p).coeff 3=p.coeff 3:=by
 rw[uDh4 _ _ 6 _ (de.trans_lt (by decide))]
 have four:(4:K[X])=0:=by
  rw[show (4:K[X])=2*2 by ring,CharTwo.two_eq_zero,zero_mul]
 have ten:(10:K[X])=0:=by
  rw[show (10:K[X])=2*5 by ring,CharTwo.two_eq_zero,zero_mul]
 simp only[Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
  show Nat.choose 0 3=0 by decide,show Nat.choose 1 3=0 by decide,
  show Nat.choose 2 3=0 by decide,show Nat.choose 3 3=1 by decide,
  show Nat.choose 4 3=4 by decide,show Nat.choose 5 3=10 by decide,
  Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,four,ten,mul_zero,
  Nat.sub_self,pow_zero,mul_one,zero_add,add_zero]
theorem uDAi {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
 (height:mixed q f.F<=H) (i:I) (one:f.k i=2) (bad:ueK.exceptional f i)
 (top:(evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0)
 (h4:(taylor (linePow u₀ u₁ q i) (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4=0):
 ∃ L:Fibre K,L≠0/\Bounds L 0 0 H/\
  (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
   (X:Fibre K)^(2*f.k i-1)*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=ueK.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i bad)
 have max_deg:L.natDegree<=1:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[<-form,natDegree_X_pow] at d
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(evalXAt (f.F.coeff 0) x).natDegree<=5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(evalXAt (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have lead:(evalXAt (f.F.coeff 0) x).coeff _=(evalXAt (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at lead
   have zx:=leadingCoeff_eq_zero.mp (lead.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  rw[one] at d
  omega
 have deg72:L.natDegree<=0:=by
  have ce:L.coeff 1=0:=by
   have h:g.coeff 4=0:=h4
   have fm:g=X^(2*f.k i-1)*L:=form
   rw[one,show (2*2-1:ℕ)=3 by decide] at fm
   rw[fm,show (4:ℕ)=1+3 by decide] at h
   simpa only [coeff_X_pow_mul] using h
  by_contra! high
  have ne:=leadingCoeff_ne_zero.mpr hn
  exact ne (by rw[leadingCoeff,show L.natDegree=1 by omega];exact ce)
 have hs (b:ℕ):(L.coeff b).natDegree<=H:=
  ueK.u1F f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
   a=0/\b<=0/\j<=H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=>e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans deg72,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
theorem uDAl {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
 (height:mixed q f.F<=H) (i:I) (hi:i∈uo7 f):
 ∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 0 H/\
  (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
   (X:Fibre K)^r*L:=by
 obtain ⟨two,bad,hc,h4⟩:=(Finset.mem_filter.mp hi).2
 rcases hc.symm with top|hc
 ·obtain ⟨L,ln,bd,eq⟩:=uDAi f height i two bad top h4
  rw[two] at eq
  exact ⟨3,by decide,L,ln,bd,eq⟩
 refine ⟨5,by decide,?_⟩
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L₀,deg₀,lc,form₀⟩:=ueK.tail_data f i bad
 rw[two] at deg₀ form₀
 change g=X^3*L₀ at form₀
 have h0c:L₀.coeff 0=0:=by
  have h:g.coeff 3=0:=(uBjz _ y (natDegree_map_le.trans (f.degree 0))).trans hc
  rw[form₀,show (3:ℕ)=0+3 by decide] at h
  simpa only [coeff_X_pow_mul] using h
 let L₁:=L₀.divX
 have hdiv:L₀=X*L₁:=by
  simpa only [L₁,h0c,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add L₀).symm
 have form₁:g=X^4*L₁:=by
  rw[form₀,hdiv,<-mul_assoc,<-pow_succ]
 have h1c:L₁.coeff 0=0:=by
  have h:g.coeff 4=0:=h4
  rw[form₁,show (4:ℕ)=0+4 by decide] at h
  simpa only [coeff_X_pow_mul] using h
 let L:=L₁.divX
 have hdiv1:L₁=X*L:=by
  simpa only [L,h1c,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add L₁).symm
 have deg:L.natDegree<=0:=by
  dsimp only [L,L₁]
  rw[natDegree_divX_eq_natDegree_tsub_one,natDegree_divX_eq_natDegree_tsub_one]
  omega
 have form:g=X^5*L:=by
  rw[form₁,hdiv1,<-mul_assoc,<-pow_succ]
 have hn₀:L₀≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i bad)
 have hn:L≠0:=fun h=>hn₀ (by rw[hdiv,hdiv1,h,mul_zero,mul_zero])
 have hs (b:ℕ):(L.coeff b).natDegree<=H:=
  by
   dsimp only [L,L₁]
   rw[coeff_divX,coeff_divX]
   apply ueK.u1F f i height bad L₀
   rw[two]
   exact form₀
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
   a=0/\b<=0/\j<=H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=>e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
end
noncomputable def ones {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i =>f.k i=1/\¬exceptional f i/\
  (evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)).natDegree<4/\
  (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0
noncomputable def extra {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=udc f ∪ ones f
theorem zv6 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {i:I} (h:i∈ones f):f.k i=1:=
 (Finset.mem_filter.mp h).2.1
theorem wpL {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (extra f).card=(udc f).card+(ones f).card:=by
 apply Finset.card_union_of_disjoint
 apply Finset.disjoint_left.mpr
 intro i hi ho
 have h:=(Finset.mem_filter.mp (uoc f hi)).2.1
 have t:=zv6 ho
 omega
theorem wua {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):(ones f).card<=count f.k 1:=by
 apply Finset.card_le_card
 exact fun i h =>Finset.mem_filter.mpr ⟨Finset.mem_univ i,zv6 h⟩
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(8514*A+378*(regular f).card+1996*(three f).card+3648*(extra f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 8514+(if i∈regular f then 378 else 0)+(if i∈three f then 1996 else 0)+(if i∈extra f then 3648 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 378 else 0)+(if i∈extra f then 3648 else 0)
theorem uf1 (nr n₀ n₁ n₃ E N:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
 ((2*(8514*1476740+378*nr+1996*n₃+3648*N)-1:ℕ):ℤ)=
  affineWeight n₀ n₁ n₃ E N:=by
 have po:1<=2*(8514*1476740+378*nr+1996*n₃+3648*N):=by omega
 zify [po];unfold affineWeight;omega
theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
 weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
  (if i∈Az then 2*primaryDepth f i else 2*missDepth f i)=
   (if i∈Az then 2*8514 else 0) +
   (if i∈regular f then 2*378 else 0) +
   (if i∈three f then 2*1996 else 0) +
   (if i∈extra f then 2*3648 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈extra f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈extra f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476740:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476740<=a)=>
  (by omega:2*(8514*1476740+378*r+1996*t+3648*e)-1 <
   a*(2*8514)+r*(2*378)+t*(2*1996)+e*(2*3648)))
  Az.card (regular f).card (three f).card (extra f).card many
theorem order_at (k r t e l:ℕ) (hk:k<=3)
 (eq:resultantOrder (8514+r+t+e) k 4352<=l+2*r):
 (2*8514:ℤ)+2*(t:ℤ)+2*(e:ℤ)+4352*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
theorem ugl (w wf nr nt ne u73:ℕ) (h1:wf<=5669630) (h2:7296*ne+u73<=450000000/\nt<=95320)
 (h3:w+2*378*nr<=2*(8514*1476740+378*nr+1996*nt+3648*ne)-1+u73+4352*(wf-1048574)):
 w<=46087281872:=by
 have up:wf-1048574<=4621056:=Nat.sub_le_sub_right h1 1048574
 have top:w+2*378*nr<=2*(8514*1476740+378*nr+1996*nt+3648*ne)+u73+4352*4621056:=
  h3.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.sub_le _ _) _) (Nat.mul_le_mul_left 4352 up))
 linarith only [top,h2.1,h2.2]
theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 {u73:ℕ} (hi:f.WF<=5669630) (charge:7296*(extra f).card+u73<=450000000/\(three f).card<=95320)
 (wt:ubm Q wY+2*378*(regular f).card<=weight f+u73+4352*(f.WF-(wY-1))):
 ubm Q wY<=46087281872:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476740:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ _ hi charge wt
theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) {u73:ℕ} (hexc:7296*(extra f).card+u73<=450000000)
 (wt:ubm Q wY+2*378*(regular f).card<=weight f+u73+4352*(f.WF-(wY-1)))
 (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 4352<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 756 else 0))
 (gapHi:G_val f.WF f.k Az<82301):
 (ubm Q wY:ℤ) -
  (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(8514:ℤ)*((Az.card:ℤ)-(A:ℤ))<=808169600:=by
 classical
 have site (i:I):
  (17028:ℤ)+(if i∈three f then (3992:ℤ) else 0)+(if i∈extra f then (7296:ℤ) else 0)+4352*(2*(f.k i:ℤ)-1)<=
   lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 378 else 0) (if i∈three f then 1996 else 0)
   (if i∈extra f then 3648 else 0)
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
 have wI:(ubm Q wY:ℤ)+756*((regular f).card:ℤ)<=
  2*(8514*1476740+378*((regular f).card:ℤ)+1996*((three f).card:ℤ)+3648*((extra f).card:ℤ))-1+u73+4352*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(8514*1476740+378*(regular f).card+1996*(three f).card+3648*(extra f).card):=
   (fun r t e=>(by omega:1<=2*(8514*1476740+378*r+1996*t+3648*e))) _ _ _
  have hW:(weight f:ℤ)=2*(8514*1476740+378*((regular f).card:ℤ)+1996*((three f).card:ℤ)+3648*((extra f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476740:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82300:=by omega
 have hEC:7296*((extra f).card:ℤ)+u73<=450000000:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az ∩ extra f).card:ℤ):=by positivity
 change _-_+2*(8514:ℤ)*((Az.card:ℤ)-(1476740:ℕ))<=(808169600:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
theorem ugm {u₀ u₁:I->K} {q:ℕ}
 (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 (∑ i:I,localCost q T H (primaryDepth f i) (f.k i))=
  (count f.k 0:ℤ)*localCost q T H 8514 0 +
  ((count f.k 1:ℤ)-(ones f).card)*localCost q T H 8514 1 +
  ((ones f).card:ℤ)*localCost q T H 12162 1 +
  ((exceptionalCount f:ℤ)-(udc f).card)*localCost q T H 8514 2 +
  ((udc f).card:ℤ)*localCost q T H 12162 2 +
  ((regular f).card:ℤ)*localCost q T H 8892 2 +
  (count f.k 3:ℤ)*localCost q T H 10510 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
  localCost q T H (primaryDepth f i) (f.k i)=
  (if i∈s0 then localCost q T H 8514 0 else 0) +
  (if i∈s1 then localCost q T H 8514 1 else 0) +
  (if i∈ones f then localCost q T H 12162 1-localCost q T H 8514 1 else 0) +
  (if i∈s2e then localCost q T H 8514 2 else 0) +
  (if i∈udc f then localCost q T H 12162 2-localCost q T H 8514 2 else 0) +
  (if i∈s2r then localCost q T H 8892 2 else 0) +
  (if i∈s3 then localCost q T H 10510 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉excTwo f):i∉udc f:=fun hi=>ne (uoc f hi)
  have no (hn:f.k i≠1):i∉ones f:=fun h=>hn (zv6 h)
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth,extra,no (by decide)]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   by_cases hm:i∈ones f <;>simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth,extra,hm]<;>ring
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈udc f<;>simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth,hx,extra,no (by decide)]<;>ring
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,primaryDepth,extra,no (by decide)]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,primaryDepth,extra,no (by decide)]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];unfold count;ring
theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
 (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
theorem uex (S:Finset I):
 ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈regular f):f.k i=2/\
 evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=8892/\missDepth f i=378:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ udc f:=fun he=>fibre.2 (Finset.mem_filter.mp (uoc f he)).2.2
 have no:i∉ones f:=fun ho=>(by decide:(2:ℕ)≠1) (fibre.1.symm.trans (zv6 ho))
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne,extra,no]
 ·simp[missDepth,h,ne,extra,no]
theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈udc f):f.k i=2/\exceptional f i/\missDepth f i=3648:=by
 have fibre:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h,extra]⟩
theorem u7m {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈ones f):f.k i=1/\¬exceptional f i/\
  ((f.F.coeff 0).coeff 5).eval (Polynomial.C (BinaryIRSProfile.domain i))=0/\
  und.quartic f.F (BinaryIRSProfile.domain i)=0/\
  primaryDepth f i=12162/\missDepth f i=3648:=by
 obtain ⟨k,n,hd,h5⟩:=(Finset.mem_filter.mp h).2
 have nr:i∉regular f:=fun hr=>(by decide:(1:ℕ)≠2) (k.symm.trans (Finset.mem_filter.mp hr).2.1)
 have nt:i∉three f:=fun ht=>(by decide:(1:ℕ)≠3) (k.symm.trans (Finset.mem_filter.mp ht).2)
 have h4:=Polynomial.coeff_eq_zero_of_natDegree_lt hd
 rw [evalXAt,Polynomial.coeff_map] at h4 h5
 exact ⟨k,n,h5,h4,by simp [primaryDepth,extra,h,nt,nr],by simp [missDepth,extra,h,nr]⟩
theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
 primaryDepth f i<=14536:=by
 unfold primaryDepth;split_ifs<;>omega
theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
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
theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=187027677*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugy {wf r t e:ℕ} (h:wf<=5669630):
 wf<=2*(8514*1476740+378*r+1996*t+3648*e)-1:=by omega
theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(25371+4352)+h*4352<=187027677*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(25371+4352-5)+h*4351<=187027677*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=14536):
 q*(4352+2*pd)<=187027677*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=14536):
 q*(4351+2*(pd-k))<=187027677*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
 (h1:d<=187027677*q+4352*H):d<=187210461*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (TotalSlots w W₁ s q T J)=
 Fintype.card (TotalSlots w W₂ s q T J):=by cases h;rfl
theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
 (same: ∀j,a j=b):
 (∑j,Fintype.card (ubo.TightTests (a j) s v J q T))=
 n*Fintype.card (ubo.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
end ProximityPrize.SubmissionBinaryLower.une
end ProofsTopBand70Core
end
section
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open uia (Pick pad qaQ uAmo)
noncomputable def top {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈udc f then 952 else 4352
theorem uCn4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (hH:H<=42*q):
 ((∑i,Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T):ℕ):ℤ)-
  ((∑i,Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H)):ℕ):ℤ)<=
 ((∑i,Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℕ):ℤ)-
  ((∑i,Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):ℕ):ℤ) +
  ((udc f).card:ℤ)*(3052350*((T:ℤ)+1)+5000000000000*q):=by
 have pt (i:I):
  (Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T):ℤ)-
  Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H))<=
  (Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℤ)-
  Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)) +
  (if i∈udc f then 3052350*((T:ℤ)+1)+5000000000000*q else 0):=by
  by_cases h:i∈udc f
  ·have hk:=(exc_site f i h).1
   have nr:i∉regular f:=fun a=>(Finset.mem_filter.mp a).2.2 (exc_site f i h).2.1
   have nt:i∉three f:=fun a=>(by decide:(2:ℕ)≠3) (hk.symm.trans (Finset.mem_filter.mp a).2)
   have em:primaryDepth f i=12162:=by simp[primaryDepth,nr,nt,h,extra]
   have et:top f i=952:=if_pos h
   rw[et,em,hk,if_pos h,uia.uo0,if_pos (by decide)]
   exact uAmo q T H hH
  have lim:primaryDepth f i<=12200:=by
   by_cases h1:i∈ones f
   ·rw[(u7m f i h1).2.2.2.2.1];decide
   ·simp only[primaryDepth,extra,Finset.mem_union,h,h1,or_self,ite_false]
    split_ifs<;>omega
  have et:top f i=4352:=if_neg h
  rw[et,if_neg h,add_zero,uia.uo0,if_neg (by decide),qaQ _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
  have extra:Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 4352 29718 q (T-H))=
   Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):=by
   refine uia.same (uia.picked _ _ _ _ _ _ _) (uia.seeds _ _ _ _) ?_
   rintro ⟨⟨k,j,a,b⟩,i'⟩
   simp only[uia.Cell,uia.depth,uia.chosen,uia.within,ukq.localWeight,pad]
   omega
  rw[extra]
 have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pt i)
 rw[Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,nsmul_eq_mul] at h
 simp only[ugg] at h
 exact h
end ProximityPrize.SubmissionBinaryLower.une
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open uia (Pick pad qaQ uAmo)
private theorem FzY {r n e d:ℕ} (hr:r+n<=2097152) (hn:n<=95320) (hc:7296*e+320*d<=450000000):
 2*(8514*1476740+378*r+1996*n+3648*e)-1+320*d+(25371-4)*426756<2*19500000000:=by
 have hs:=Nat.sub_le (2*(8514*1476740+378*r+1996*n+3648*e)) 1
 linarith only[hr,hn,hc,hs]
private theorem VcW {r n e d:ℕ} (hr:r+n<=2097152) (hn:n<=95320) (hc:7296*e+600*d<=450000000):
 2*(8514*1476740+378*r+1996*n+3648*e)-1+600*d+(25371-4)*426756<2*19160000000:=by
 have hs:=Nat.sub_le (2*(8514*1476740+378*r+1996*n+3648*e)) 1
 linarith only[hr,hn,hc,hs]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (hexc:(extra f).card<=51000)
 (hE:K[X][X]) (gate:uiU.Gate f.F hE (mixed q f.F))
 (deg:hE.natDegree<=426756) (mix73:7296*(extra f).card+320*hE.natDegree<=450000000) (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card (ones f).card (uo7 f).card hE.natDegree):
 FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=187027677*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=ugn f kcap
 have oldW:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) ((udc f).card+(ones f).card):=by
  unfold weight;have hA:A=1476740:=rfl
  rw[hA,h3,wpL,<-Nat.cast_add];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+320*hE.natDegree
 have hW_eq:(W:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)
  ((udc f).card+(ones f).card)+320*hE.natDegree:=by
  unfold W;push_cast;rw[oldW]
 have roomS:1048575*25371<=W:=by
  have t:=pass.1;rw[<- hW_eq,zero_mul,add_zero] at t;exact_mod_cast t
 have hWF_le:f.WF<=W:=by
  clear*-roomS hi;omega
 have roomC:1048575*25366<=W-f.WF:=by
  have t:=pass.2.1;rw[<- hW_eq,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[t]
 have sr:q*25371<=T+1:=by dsimp only [T];clear*-hq;omega
 have cr:q*25366<=T-H+1:=by dsimp only [T];clear*-hq height;omega
 have lowG:(linearDimension 1048575 (W) 4352 q T 25371 1:ℤ)<=
  2*(Fintype.card (TotalSlots wY (W) 4352 q T 25371):ℤ):=by
  exact_mod_cast (uki wY (W) 4352 q T 25371 (by decide) roomS).1
 have highG:2*(Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366):ℤ)<=
  (linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ):=by
  exact_mod_cast (uki wY (W-f.WF) 4351 q (T-H) 25366 (by decide) roomC).2
 have se:(linearDimension 1048575 (W) 4352 q T 25371 1:ℤ)=sourcePart q h (W) d.natDegree:=by
  rw[un8 _ _ _ roomS sr]
  unfold sourcePart T;push_cast;ring
 have ce:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ)=cofactorPart q H h (W) f.WF d.natDegree:=by
  rw[un5 _ _ _ _ _ hWF_le hT roomC cr]
  unfold cofactorPart T;push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i)=
  (Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℤ) -
   Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(4352+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(4351+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 4352 q T r1
  have b:=udb (primaryDepth f i-f.k i) 4351 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ) +
  2*zgO q hE.natDegree +
  2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
   ((ones f).card:ℤ)*(55531680*((T:ℤ)+4352*H+1)) +
   ((regular f).card:ℤ)*((feeRows 8892 4352 378 25371)*((T:ℤ)+4352*H+1)-170492002317*q)+
   ((udc f).card:ℤ)*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H)-((uo7 f).card:ℤ)*16780800*((T:ℤ)+1)) <
  (linearDimension 1048575 (W) 4352 q T 25371 1:ℤ):=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H)):ℤ)=
  (feeRows 8892 4352 378 25371:ℤ)*((T:ℤ)+4352*H+1)-170492002317*q:=by
  have hc:q*(25371+4*4352)<=T+4352*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=ubo.uvV 8892 4352 378 25371 q (T+4352*H) (by decide) (by decide) hc
  have tm:ubo.usd 8892 4352 378 25371=0xee2cb1004e:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have rone:(Fintype.card (uom.ws8 12162 4352 3648 25371 (T+4352*H)):ℤ)=
  55531680*((T:ℤ)+4352*H+1):=by
  rw [uom.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=tail_debt f (uo7 f) (uDAx f) T H hT
 have totalRows:=uCn4 f T H height
 have nr:Module.finrank K (uiU.Batch hE 4352 160 19500000000 (188982501*q+1) H)<=
  4672*5*(160*hE.natDegree*(188982501*q+1)+19500000000*(320*(42*q))):=by
  exact (uiU.zCq gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
   (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 320 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 4352 160 19500000000 (188982501*q+1) H):ℤ)<=zgO q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold zgO;push_cast at p;linarith only[p]
 have num_surp:
  (∑ i,Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T)) +
   ((regular f).card*Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H)) +
    (ones f).card*Fintype.card (uom.ws8 12162 4352 3648 25371 (T+4352*H))) +
   Fintype.card (ud2 ↥(udc f) 952 25371 T H (fun _=>3648)) +
   Module.finrank K (uiU.Batch hE 4352 160 19500000000 (188982501*q+1) H)+
   Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366) <
  Fintype.card (TotalSlots wY (W) 4352 q T 25371) +
   (∑ i,Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H))) +
   Fintype.card (ud7 ↥(udc f) 952 25371 T H (fun _=>3648) (uty (uo7 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,rone];push_cast at budget td totalRows ⊢;linarith only[lowG,highG,budget,td,totalRows,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)->I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 (uty (uo7 f) i) H/\
  (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
   (Polynomial.X:Fibre K)^r*L:=by
  by_cases p:i.val∈uo7 f
  ·rw[uty,if_pos p]
   exact uDAl f le_rfl _ p
  ·rw[uty,if_neg p]
   exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 obtain ⟨o,omem,oonto⟩:=uex (ones f)
 have onefacts (j:Fin (ones f).card):=u7m f (o j) (omem j)
 let hybrid:Fin (regular f).card ⊕ Fin (ones f).card->I:=Sum.elim r o
 let layer:Fin (regular f).card ⊕ Fin (ones f).card->ℕ:=Sum.elim (fun _=>378) (fun _=>3648)
 have num_full:
  (∑ i,Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T)) +
   (∑ j,Fintype.card (uom.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25371 q (T+4352*H))) +
   Fintype.card (ud2 ↥(udc f) 952 25371 T H (fun _=>3648)) +
   Module.finrank K (uiU.Batch hE 4352 160 19500000000 (188982501*q+1) H)+
   Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25366) <
  Fintype.card (TotalSlots wY (W) 4352 q T 25371) +
   (∑ i,Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H))) +
   Fintype.card (ud7 ↥(udc f) 952 25371 T H (fun _=>3648) (uty (uo7 f))):=by
  have tc:(∑ j,Fintype.card (uom.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25371 q (T+4352*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H))+(ones f).card*Fintype.card (uom.ws8 12162 4352 3648 25371 (T+4352*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (· + ·)
   ·have hh (j:Fin (regular f).card):f.k (hybrid (.inl j))=2:=(facts j).1
    have pp (j:Fin (regular f).card):primaryDepth f (hybrid (.inl j))=8892:=(facts j).2.2.1
    simp only [hh,pp,uom.qj1,layer,Sum.elim_inl,Finset.sum_const,
     Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   ·have hh (j:Fin (ones f).card):f.k (hybrid (.inr j))=1:=(onefacts j).1
    have pp (j:Fin (ones f).card):primaryDepth f (hybrid (.inr j))=12162:=(onefacts j).2.2.2.2.1
    simp only [hh,pp,uom.qh7,layer,Sum.elim_inr,Finset.sum_const,
     Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25366)=
   Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366):=
   ugk (congrArg (W - ·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,hybrid j=i/\layer j=378:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨.inl j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
  (∃ j,hybrid j=i/\layer j=missDepth f i)\/(∃ j,e j=i/\3648=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈udc f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  by_cases ho:i∈ones f
  ·obtain ⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(u7m f i ho).2.2.2.2.2.symm⟩
  ·simp[missDepth,hr,he,ho,extra] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have rcap:(regular f).card+(ones f).card<=2097152:=by
  have hs:=wua f;clear*-hs part;omega
 have lm:W+(25371-4)*426756<2*19500000000:=by
  unfold W weight
  have hA:A=1476740:=rfl
  rw[hA]
  have rn:(regular f).card+(three f).card<=2097152:=by clear*-part h3;omega
  exact FzY rn n3 mix73
 have ln:T+(25371-4)*H<188982501*q+1:=by
  unfold T;clear*-height;omega
 have hwcap:wdeg wY f.F<=426756+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,qcap,ec,sc,wt₀,ordQ,capQ⟩:=udj.uBdm
  (J:=25371) (JB:=25371) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) hybrid e (regular f) 378 f.k (primaryDepth f) (missDepth f)
  layer (fun _=>3648) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic) (by
   rintro (j|j)
   ·exact Or.inl (facts j).1
   ·exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro (j|j);exact (facts j).2.1;exact (onefacts j).2.1)
  L (uty (uo7 f)) (fun j=>by unfold uty;split<;>decide) Ln er5 Lb Lf (fun j=>(exc_site f (e j) (emem j)).2.1)
  952 (by decide) (top f) (fun i=>by unfold top;split<;>decide) (fun i=>if_pos (emem i))
  (fun i h=>eonto i (by by_contra hz;have hh:top f i=4352:=if_neg hz;rw[hh] at h;omega))
  (fun i=>(depth_le f i).trans (by decide)) (fun i=>by decide) gate hwcap lm ln num_full
 have wt:ubm Q wY+2*378*(regular f).card<=weight f+320*hE.natDegree+4352*(f.WF-(wY-1)):=by
  exact wt₀
 have rcard:(regular f).card+(ones f).card<=2097152:=by
  have hs:=wua f;clear*-hs part;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=187210461*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:7296*(extra f).card+320*hE.natDegree<=450000000/\(three f).card<=95320:=⟨mix73,n3⟩
 have qw:ubm Q wY<=46087281872:=ufw hi hcharge wt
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
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (by unfold W;have hh:=ugs f (Az z) many (forced z hzS);clear*-hh;omega)
 have deficit (z:K) (hz:z∈S \ E):
  (ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(8514:ℤ)*((Az z).card-(A:ℤ))<=808169600:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) mix73 wt ordQ (gap z hzS)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 8514 42779 (187210461*q) 46087281872 808169600
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
theorem ugZ75 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (hexc:(extra f).card<=51000)
 (hE:K[X][X]) (gate:uiU.Gate f.F hE (mixed q f.F))
 (deg:hE.natDegree<=426756) (mix73:7296*(extra f).card+600*hE.natDegree<=450000000) (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
 (pass:jtQ q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card (ones f).card (uo7 f).card hE.natDegree):
 FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=187027677*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=ugn f kcap
 have oldW:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) ((udc f).card+(ones f).card):=by
  unfold weight;have hA:A=1476740:=rfl
  rw[hA,h3,wpL,<-Nat.cast_add];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+600*hE.natDegree
 have hW_eq:(W:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)
  ((udc f).card+(ones f).card)+600*hE.natDegree:=by
  unfold W;push_cast;rw[oldW]
 have roomS:1048575*25371<=W:=by
  have t:=pass.1;rw[<- hW_eq,zero_mul,add_zero] at t;exact_mod_cast t
 have hWF_le:f.WF<=W:=by
  clear*-roomS hi;omega
 have roomC:1048575*25366<=W-f.WF:=by
  have t:=pass.2.1;rw[<- hW_eq,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[t]
 have sr:q*25371<=T+1:=by dsimp only [T];clear*-hq;omega
 have cr:q*25366<=T-H+1:=by dsimp only [T];clear*-hq height;omega
 have lowG:(linearDimension 1048575 (W) 4352 q T 25371 1:ℤ)<=
  2*(Fintype.card (TotalSlots wY (W) 4352 q T 25371):ℤ):=by
  exact_mod_cast (uki wY (W) 4352 q T 25371 (by decide) roomS).1
 have highG:2*(Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366):ℤ)<=
  (linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ):=by
  exact_mod_cast (uki wY (W-f.WF) 4351 q (T-H) 25366 (by decide) roomC).2
 have se:(linearDimension 1048575 (W) 4352 q T 25371 1:ℤ)=sourcePart q h (W) d.natDegree:=by
  rw[un8 _ _ _ roomS sr]
  unfold sourcePart T;push_cast;ring
 have ce:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ)=cofactorPart q H h (W) f.WF d.natDegree:=by
  rw[un5 _ _ _ _ _ hWF_le hT roomC cr]
  unfold cofactorPart T;push_cast;ring
 have pos:=ugr75 q H h hq hlo height hseed _ _ _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i)=
  (Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℤ) -
   Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(4352+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(4351+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 4352 q T r1
  have b:=udb (primaryDepth f i-f.k i) 4351 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ) +
  2*wwO q hE.natDegree +
  2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
   ((ones f).card:ℤ)*(55531680*((T:ℤ)+4352*H+1)) +
   ((regular f).card:ℤ)*((feeRows 8892 4352 378 25371)*((T:ℤ)+4352*H+1)-170492002317*q)+
   ((udc f).card:ℤ)*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H)-((uo7 f).card:ℤ)*16780800*((T:ℤ)+1)) <
  (linearDimension 1048575 (W) 4352 q T 25371 1:ℤ):=by
  rw[se,ce,ugm f T H kcap]
  unfold wjG groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H)):ℤ)=
  (feeRows 8892 4352 378 25371:ℤ)*((T:ℤ)+4352*H+1)-170492002317*q:=by
  have hc:q*(25371+4*4352)<=T+4352*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=ubo.uvV 8892 4352 378 25371 q (T+4352*H) (by decide) (by decide) hc
  have tm:ubo.usd 8892 4352 378 25371=0xee2cb1004e:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have rone:(Fintype.card (uom.ws8 12162 4352 3648 25371 (T+4352*H)):ℤ)=
  55531680*((T:ℤ)+4352*H+1):=by
  rw [uom.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=tail_debt f (uo7 f) (uDAx f) T H hT
 have totalRows:=uCn4 f T H height
 have nr:Module.finrank K (uiU.Batch hE 4352 300 19160000000 (188947188*q+1) H)<=
  4952*5*(300*hE.natDegree*(188947188*q+1)+19160000000*(600*(42*q))):=by
  exact (uiU.zCq gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
   (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 600 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 4352 300 19160000000 (188947188*q+1) H):ℤ)<=wwO q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold wwO;push_cast at p;linarith only[p]
 have num_surp:
  (∑ i,Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T)) +
   ((regular f).card*Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H)) +
    (ones f).card*Fintype.card (uom.ws8 12162 4352 3648 25371 (T+4352*H))) +
   Fintype.card (ud2 ↥(udc f) 952 25371 T H (fun _=>3648)) +
   Module.finrank K (uiU.Batch hE 4352 300 19160000000 (188947188*q+1) H)+
   Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366) <
  Fintype.card (TotalSlots wY (W) 4352 q T 25371) +
   (∑ i,Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H))) +
   Fintype.card (ud7 ↥(udc f) 952 25371 T H (fun _=>3648) (uty (uo7 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,rone];push_cast at budget td totalRows ⊢;linarith only[lowG,highG,budget,td,totalRows,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)->I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 (uty (uo7 f) i) H/\
  (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
   (Polynomial.X:Fibre K)^r*L:=by
  by_cases p:i.val∈uo7 f
  ·rw[uty,if_pos p]
   exact uDAl f le_rfl _ p
  ·rw[uty,if_neg p]
   exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 obtain ⟨o,omem,oonto⟩:=uex (ones f)
 have onefacts (j:Fin (ones f).card):=u7m f (o j) (omem j)
 let hybrid:Fin (regular f).card ⊕ Fin (ones f).card->I:=Sum.elim r o
 let layer:Fin (regular f).card ⊕ Fin (ones f).card->ℕ:=Sum.elim (fun _=>378) (fun _=>3648)
 have num_full:
  (∑ i,Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T)) +
   (∑ j,Fintype.card (uom.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25371 q (T+4352*H))) +
   Fintype.card (ud2 ↥(udc f) 952 25371 T H (fun _=>3648)) +
   Module.finrank K (uiU.Batch hE 4352 300 19160000000 (188947188*q+1) H)+
   Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25366) <
  Fintype.card (TotalSlots wY (W) 4352 q T 25371) +
   (∑ i,Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H))) +
   Fintype.card (ud7 ↥(udc f) 952 25371 T H (fun _=>3648) (uty (uo7 f))):=by
  have tc:(∑ j,Fintype.card (uom.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25371 q (T+4352*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H))+(ones f).card*Fintype.card (uom.ws8 12162 4352 3648 25371 (T+4352*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (· + ·)
   ·have hh (j:Fin (regular f).card):f.k (hybrid (.inl j))=2:=(facts j).1
    have pp (j:Fin (regular f).card):primaryDepth f (hybrid (.inl j))=8892:=(facts j).2.2.1
    simp only [hh,pp,uom.qj1,layer,Sum.elim_inl,Finset.sum_const,
     Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   ·have hh (j:Fin (ones f).card):f.k (hybrid (.inr j))=1:=(onefacts j).1
    have pp (j:Fin (ones f).card):primaryDepth f (hybrid (.inr j))=12162:=(onefacts j).2.2.2.2.1
    simp only [hh,pp,uom.qh7,layer,Sum.elim_inr,Finset.sum_const,
     Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25366)=
   Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366):=
   ugk (congrArg (W - ·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,hybrid j=i/\layer j=378:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨.inl j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
  (∃ j,hybrid j=i/\layer j=missDepth f i)\/(∃ j,e j=i/\3648=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈udc f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  by_cases ho:i∈ones f
  ·obtain ⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(u7m f i ho).2.2.2.2.2.symm⟩
  ·simp[missDepth,hr,he,ho,extra] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have rcap:(regular f).card+(ones f).card<=2097152:=by
  have hs:=wua f;clear*-hs part;omega
 have lm:W+(25371-4)*426756<2*19160000000:=by
  unfold W weight
  have hA:A=1476740:=rfl
  rw[hA]
  have rn:(regular f).card+(three f).card<=2097152:=by clear*-part h3;omega
  exact VcW rn n3 mix73
 have ln:T+(25371-4)*H<188947188*q+1:=by
  unfold T;clear*-height;omega
 have hwcap:wdeg wY f.F<=426756+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,qcap,ec,sc,wt₀,ordQ,capQ⟩:=udj.uBdm
  (J:=25371) (JB:=25371) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) hybrid e (regular f) 378 f.k (primaryDepth f) (missDepth f)
  layer (fun _=>3648) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic) (by
   rintro (j|j)
   ·exact Or.inl (facts j).1
   ·exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro (j|j);exact (facts j).2.1;exact (onefacts j).2.1)
  L (uty (uo7 f)) (fun j=>by unfold uty;split<;>decide) Ln er5 Lb Lf (fun j=>(exc_site f (e j) (emem j)).2.1)
  952 (by decide) (top f) (fun i=>by unfold top;split<;>decide) (fun i=>if_pos (emem i))
  (fun i h=>eonto i (by by_contra hz;have hh:top f i=4352:=if_neg hz;rw[hh] at h;omega))
  (fun i=>(depth_le f i).trans (by decide)) (fun i=>by decide) gate hwcap lm ln num_full
 have wt:ubm Q wY+2*378*(regular f).card<=weight f+600*hE.natDegree+4352*(f.WF-(wY-1)):=by
  exact wt₀
 have rcard:(regular f).card+(ones f).card<=2097152:=by
  have hs:=wua f;clear*-hs part;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=187210461*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:7296*(extra f).card+600*hE.natDegree<=450000000/\(three f).card<=95320:=⟨mix73,n3⟩
 have qw:ubm Q wY<=46087281872:=ufw hi hcharge wt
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
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (by unfold W;have hh:=ugs f (Az z) many (forced z hzS);clear*-hh;omega)
 have deficit (z:K) (hz:z∈S \ E):
  (ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(8514:ℤ)*((Az z).card-(A:ℤ))<=808169600:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) mix73 wt ordQ (gap z hzS)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 8514 42779 (187210461*q) 46087281872 808169600
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.une
end
