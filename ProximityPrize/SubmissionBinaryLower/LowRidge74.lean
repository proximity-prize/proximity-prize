import ProximityPrize.SubmissionBinaryLower.FourthAb47
import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ueX (uj1)
private theorem uDcc:affineMoments 1048575 3386 19391 3387 = ![5737578,12951626072,0,13580744832634364,34491696688683125969,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAmB:affineMoments 1048575 3386 19391 19391 = ![59935124,630180382694,0,660791296564650022,8618232797619297692291,0,0,0]:=by
 apply udB 1048575 3386 19391 3387 8002 0 3386 0 3387 0 0 (by decide) _ _ uDcc
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAmC:affineMoments 1048575 3386 19391 19392 = ![59938510,630246040620,0,660860143818674667,8619567814722089583486,0,0,0]:=by
 rw[show (19392:ℕ)=19391+1 by decide,momentsNext,uAmB]
 decide +kernel
theorem ufc:affineMoments 1048575 3386 19391 22778 = ![65671008,747877854432,6472945094,784205910046433184,11154472122684132192864,143106555039577206231,136477191881184,10960313563430]:=by
 apply udB 1048575 3386 19391 19392 1693 1 3386 2 3384 2 (-2) (by decide) _ _ uAmC
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfO:affineMoments 1048575 3385 19387 3386 = ![5734191,12940157690,0,13568719379712905,34450978505091065795,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAax:affineMoments 1048575 3385 19387 19388 = ![59908962,629801191682,0,660393686420616080,8611694452033206301190,0,0,0]:=by
 apply udB 1048575 3385 19387 3386 8001 0 3385 0 3386 0 0 (by decide) _ _ uBfO
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAaz:affineMoments 1048575 3385 19387 22772 = ![65638074,747338698622,6467212596,783640564831530500,11144030986278181568540,142949302492577406810,136327224004392,10947373405740]:=by
 apply udB 1048575 3385 19387 19388 1692 1 3384 2 3384 2 (-2) (by decide) _ _ uAax
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3385 19387 22773 = ![65638074,747338698622,6467212596,783640564831530500,11144030986278181568540,142949302492577406810,136327224004392,10947373405740]:=by
 rw[show (22773:ℕ)=22772+1 by decide,momentsNext,uAaz]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1052,10932666131,207,130,428115,10806915312,(if q=1 then 21737484291 else 38072626946),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 6606 32935 35360433551 275281800 q (549531087*q)
   (5939900000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5x:rankKerD 6606 3386=116396657032∧localMoment 6606 3386=656353488886926:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5v:rankKerD 6605 3385=116330649880∧localMoment 6605 3385=655859372711495:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5w:rankKerD 6606 3385=116369648301∧localMoment 6606 3385=656154814980030:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5u:rankKerD 6604 3385=116291658230∧localMoment 6604 3385=655564019887870:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7D:rankKerD 7872 3386=171213118237∧localMoment 7872 3386=1106842741801238:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7C:rankKerD 7870 3385=171076931525∧localMoment 7870 3385=1105672066598590:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA69:rankKerD 7717 3386=163918609917∧localMoment 7717 3386=1043059049304553:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA68:rankKerD 7714 3385=163739906375∧localMoment 7714 3385=1041536954620510:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.ut2

namespace ProximityPrize.SubmissionBinaryLower.ut2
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def affineWeight (n₀ n₁ n₃ E N:ℤ):ℤ:=
 24821734703-2532*(n₀+n₁)-310*n₃-2532*E+0*N
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3386:ℤ)*(T+1)-q*(localMoment m 3386) -
  ((rankKerD (m-k) 3385:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 3385))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=549388875*q
 (W+1)*((T+1)*65671008-q*747877854432-h*6472945094) -
  (T+1)*784205910046433184+q*11154472122684132192864+h*143106555039577206231 -
  tau*((T+1)*6472945094-q*136477191881184-h*10960313563430)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=549388875*q
 (W-WF+2)*((T-H+1)*65638074-q*747338698622-h*6467212596) -
  (T-H+1)*783640564831530500+q*11144030986278181568540+h*142949302492577406810 -
  tau*((T-H+1)*6467212596-q*136327224004392-h*10947373405740)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N:ℤ):ℤ:=
 let T:ℕ:=549388875*q
 n₀*localCost q T H 6606 0 +
 n₁*localCost q T H 6606 1 +
 (E-N)*localCost q T H 6606 2 +
 N*localCost q T H 6606 2 +
 nᵣ*localCost q T H 7872 2 +
 n₃*localCost q T H 7717 3 +
 nᵣ*((feeRows 7872 3386 1266 19391)*((T:ℤ)+3386*H+1)-302102906419*q) +
 N*(0*((T:ℤ)+1)+0*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E N
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*22777+3386*tau≤affineWeight n₀ n₁ n₃ E N ∧
 1048575*22772+3385*tau≤affineWeight n₀ n₁ n₃ E N-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N ∧
 0 < rawMargin q (37*q) 0 t n₀ n₁ n₃ E tau N ∧
 0 < rawMargin q (37*q) (32*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau N:ℤ)
  (hz:0≤tau) (ht:0≤t) (r:uARE75 t n₀ n₁ n₃ E tau):
  udx q t n₀ n₁ n₃ E tau N:=by
 obtain ⟨_,room,r0,r1,r2,r3,r4,r5⟩:=r
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;linarith only[room,ht]
 ·unfold affineWeight;linarith only[room,hz]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    uA5x.1,uA5x.2,uA5v.1,uA5v.2,uA5w.1,uA5w.2,uA5u.1,uA5u.2,uA7D.1,uA7D.2,uA7C.1,uA7C.2,uA69.1,uA69.2,uA68.1,uA68.2] <;>
   linarith only[r0,r1,r2,r3,r4,r5]
theorem ugr (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤37*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau N:ℤ) (pass:udx q t n₀ n₁ n₃ E tau N):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau N:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N:=c0
 have p1:0 < rawMargin q (37*q) 0 t n₀ n₁ n₃ E tau N:=c1
 have p2:0 < rawMargin q (37*q) (32*q) t n₀ n₁ n₃ E tau N:=c2
 have eq:32*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N =
   (37*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N +
   ((H:ℤ)-5*q-h)*rawMargin q (37*q) 0 t n₀ n₁ n₃ E tau N +
   (h:ℤ)*rawMargin q (37*q) (32*q) t n₀ n₁ n₃ E tau N:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0≤37*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤32*(q:ℤ)) bad
 rcases (show 0<37*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega

end ProximityPrize.SubmissionBinaryLower.ut2

namespace ProximityPrize.SubmissionBinaryLower.ut2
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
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
theorem ue9 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(uc1.exceptions f).card:=rfl
theorem ud4 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
theorem uoc {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):udc f ⊆ excTwo f:=by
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
theorem u82 (w₀ J₀:ℕ) (hj:1≤J₀) {U:Type} (E:Finset U) (T H:ℕ) (ht:H≤T) (b:ℕ) (cost extra:ℤ)
 (cs:(b:ℤ)*(w₀+b)=cost) (es:(b:ℤ)*(w₀+b)*(J₀+1)+(b:ℤ)*(b-1)*(3*(w₀:ℤ)+1+4*b)=extra):
  (Fintype.card (ud2 ↥(E) w₀ J₀ T H (fun _=> b)):ℤ) -
   Fintype.card (ud7 ↥(E) w₀ J₀ T H (fun _=> b) (fun _=>1)) ≤
   ((E).card:ℤ)*(cost*((T:ℤ)+1)+extra*H):=by
 have single:
   (∑ i:Fin b,(((ugH w₀ J₀ T H i.val).card:ℤ)-(ugN w₀ J₀ T H 1 i.val).card)) ≤
    cost*((T:ℤ)+1)+extra*H:=by
  have c: (∑ j∈Finset.range b,((w₀:ℤ)+2*j+1))=cost:=by rw[u87,cs]
  have d: (∑ j∈Finset.range b,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=extra:=by rw[u86,es]
  rw[← c,← d,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1≤J₀+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have h0:0≤((w₀:ℤ)+2*(i:ℕ)+1)*H:=by positivity
  linarith only[h0]
 have all:=(mul_le_mul_of_nonneg_left single (Int.ofNat_zero_le (E).card))
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,
   Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_sum,Nat.cast_mul]
 rw[Finset.sum_sub_distrib,mul_sub] at all
 exact all
theorem tail_debt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (ht:H≤T):
  (Fintype.card (ud2 ↥(udc f) 3386 22777 T H (fun _=> 0)):ℤ) -
   Fintype.card (ud7 ↥(udc f) 3386 22777 T H (fun _=> 0) (fun _=>1)) ≤
   ((udc f).card:ℤ)*(0*((T:ℤ)+1)+0*H):=by
 exact u82 3386 22777 (by decide) (udc f) T H ht 0 _ _ (by norm_num) (by norm_num)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(6606*A+1266*(regular f).card+1111*(three f).card+0*(udc f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 6606+(if i∈regular f then 1266 else 0)+(if i∈three f then 1111 else 0)+(if i∈udc f then 0 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1266 else 0)+(if i∈udc f then 0 else 0)
theorem uf1 (nr n₀ n₁ n₃ E N:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(6606*1476820+1266*nr+1111*n₃+0*N)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E N:=by
 have po:1≤2*(6606*1476820+1266*nr+1111*n₃+0*N):=by omega
 zify [po];unfold affineWeight;omega
theorem ugs {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*6606 else 0) +
    (if i∈regular f then 2*1266 else 0) +
    (if i∈three f then 2*1111 else 0) +
    (if i∈udc f then 2*0 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈udc f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈udc f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476820:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476820≤a)=>
  (by omega:2*(6606*1476820+1266*r+1111*t+0*e)-1 <
   a*(2*6606)+r*(2*1266)+t*(2*1111)+e*(2*0)))
  Az.card (regular f).card (three f).card (udc f).card many
theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (6606+r+t+e) k 3386≤l+2*r):
  (2*6606:ℤ)+2*(t:ℤ)+2*(e:ℤ)+3386*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
theorem ugl (w wf nr nt ne:ℕ) (h1:wf≤5667430) (h2:ne≤282503 ∧ nt≤94168)
  (h3:w+2*1266*nr≤2*(6606*1476820+1266*nr+1111*nt+0*ne)-1+3386*(wf-1048574)):
  w≤35360433551:=by
 have up : wf-1048574≤4618856 := Nat.sub_le_sub_right h1 1048574
 have hpos : 1 ≤ 2*(6606*1476820+1266*nr+1111*nt+0*ne) := by linarith
 have hadd := Nat.sub_add_cancel hpos
 have hmul := Nat.mul_le_mul_left 3386 up
 linarith only [h3, hadd, hmul, h2.1, h2.2]
theorem ufw {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5667430) (charge:(udc f).card≤282503 ∧ (three f).card≤94168)
  (wt:ubm Q wY+2*1266*(regular f).card≤weight f+3386*(f.WF-(wY-1))):
  ubm Q wY≤35360433551:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476820:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
theorem ufv {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(udc f).card≤282503)
  (wt:ubm Q wY+2*1266*(regular f).card≤weight f+3386*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 3386≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2532 else 0))
  (gapHi:G_val f.WF f.k Az<81301):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(6606:ℤ)*((Az.card:ℤ)-(A:ℤ))≤275281800:=by
 classical
 have site (i:I):
   (13212:ℤ)+(if i∈three f then (2222:ℤ) else 0)+(if i∈udc f then (0:ℤ) else 0)+3386*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1266 else 0) (if i∈three f then 1111 else 0)
   (if i∈udc f then 0 else 0)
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
 have wI:(ubm Q wY:ℤ)+2532*((regular f).card:ℤ) ≤
   2*(6606*1476820+1266*((regular f).card:ℤ)+1111*((three f).card:ℤ)+0*((udc f).card:ℤ))-1+3386*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(6606*1476820+1266*(regular f).card+1111*(three f).card+0*(udc f).card):=
   (fun r t e=> (by omega:1≤2*(6606*1476820+1266*r+1111*t+0*e))) _ _ _
  have hW:(weight f:ℤ)=2*(6606*1476820+1266*((regular f).card:ℤ)+1111*((three f).card:ℤ)+0*((udc f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476820:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤81300:=by omega
 have hEC:((udc f).card:ℤ)≤282503:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ udc f).card:ℤ):=by positivity
 change _-_+2*(6606:ℤ)*((Az.card:ℤ)-(1476820:ℕ))≤(275281800:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
theorem ugm {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 6606 0 +
   (count f.k 1:ℤ)*localCost q T H 6606 1 +
   ((exceptionalCount f:ℤ)-(udc f).card)*localCost q T H 6606 2 +
   ((udc f).card:ℤ)*localCost q T H 6606 2 +
   ((regular f).card:ℤ)*localCost q T H 7872 2 +
   (count f.k 3:ℤ)*localCost q T H 7717 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 6606 0 else 0) +
   (if i∈s1 then localCost q T H 6606 1 else 0) +
   (if i∈s2e then localCost q T H 6606 2 else 0) +
   (if i∈udc f then localCost q T H 6606 2 - localCost q T H 6606 2 else 0) +
   (if i∈s2r then localCost q T H 7872 2 else 0) +
   (if i∈s3 then localCost q T H 7717 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉excTwo f):i∉udc f:=fun hi=>ne (uoc f hi)
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈udc f <;> simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth,hx] <;> ring
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4]; unfold count; ring
theorem ugg {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
theorem uex (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
theorem ueH {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=7872∧missDepth f i=1266:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ udc f:=fun he=> fibre.2 (Finset.mem_filter.mp (uoc f he)).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈udc f):f.k i=2∧exceptional f i∧missDepth f i=0:=by
 have fibre:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤9728:=by
 unfold primaryDepth;split_ifs<;>omega
theorem ugn {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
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
theorem three_mem {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤549388875*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugy {wf r t e:ℕ} (h:wf≤5667430):
  wf≤2*(6606*1476820+1266*r+1111*t+0*e)-1:=by omega
theorem ugw {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(19391+3386)+h*3386≤549388875*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugv {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(19391+3386-5)+h*3385≤549388875*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem ugp {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤9728):
  q*(3386+2*pd)≤549388875*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugq {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤9728):
  q*(3385+2*(pd-k))≤549388875*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugt {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤549388875*q+3386*H):d≤549531087*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
theorem ugx {n b:ℕ} (a:Fin n→ℕ) (s v J q T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.TightTests (a j) s v J q T)) =
  n*Fintype.card (ubo.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]

end ProximityPrize.SubmissionBinaryLower.ut2

namespace ProximityPrize.SubmissionBinaryLower.ut2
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (hexc:(udc f).card≤282503)
  (smallH:mixed q f.F≤37*q)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card):
  FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=549388875*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (udc f).card:=by
  unfold weight;have hA:A=1476820:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 have roomS:1048575*(19391+3386)+3386*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1476820:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(19391+3386-5)+3385*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(19391+3386)+h*3386≤T+1:=ugw hq height hseed
 have cr:q*(19391+3386-5)+h*3385≤T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 3386 q T 19391 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 3386 q T 19391 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 3386 q T 19391 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 3385 q (T-H) 19387 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 3385 q (T-H) 19387 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 3385 q (T-H) 19387 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 3386 q T 19391 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 3385 q (T-H) 19387 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo smallH hseed _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 3386 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 3385 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(3386+2*primaryDepth f i)≤T+1:=ugp hq hd
  have r2:q*(3385+2*(primaryDepth f i-f.k i))≤T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 3386 q T r1
  have b:=udb (primaryDepth f i-f.k i) 3385 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 3385 q (T-H) 19387 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*((feeRows 7872 3386 1266 19391)*((T:ℤ)+3386*H+1)-302102906419*q)+
    ((udc f).card:ℤ)*(0*((T:ℤ)+1)+0*H)) <
   rectangleDimension 1048575 (weight f) 3386 q T 19391 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 7872 3386 1266 19391 q (T+3386*H)):ℤ) =
   (feeRows 7872 3386 1266 19391:ℤ)*((T:ℤ)+3386*H+1)-302102906419*q:=by
  have hc:q*(19391+4*3386)≤T+3386*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 7872 3386 1266 19391 q (T+3386*H) (by decide) (by decide) hc
  have tm:ubo.usd 7872 3386 1266 19391=1812617438514:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 7872 3386 1266 19391 q (T+3386*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=tail_debt f T H hT
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3386 q T)) +
    (regular f).card*Fintype.card (ubo.TightTests 7872 3386 1266 19391 q (T+3386*H)) +
    Fintype.card (ud2 ↥(udc f) 3386 22777 T H (fun _=> 0)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 3385 q (T-H) 19387 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3386 q T 19391 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3385 q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 3386 22777 T H (fun _=> 0) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)→I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 1 H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Fibre K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3386 q T)) +
    (∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 3386 1266 19391 q (T+3386*H))) +
    Fintype.card (ud2 ↥(udc f) 3386 22777 T H (fun _=> 0)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3385 q (T-mixed q f.F) 19387 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3386 q T 19391 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3385 q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 3386 22777 T H (fun _=> 0) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 3386 1266 19391 q (T+3386*H))) =
    (regular f).card*Fintype.card (ubo.TightTests 7872 3386 1266 19391 q (T+3386*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3385 q (T-mixed q f.F) 19387 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 3385 q (T-H) 19387 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1266:ℕ)=1266:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1266=missDepth f i)∨(∃ j,e j=i∧0=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈udc f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uAFu
  (J:=19391) (JB:=22777) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1266 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1266) (fun _=> 0) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=>1) (fun _=> by decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤549531087*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge: (udc f).card≤282503 ∧ (three f).card≤94168:=⟨hexc,n3⟩
 have qw:ubm Q wY≤35360433551:=ufw hi hcharge wt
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
    2*(6606:ℤ)*((Az z).card-(A:ℤ))≤275281800:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5939900000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 6606 32935 (549531087*q) 35360433551 275281800
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost

end ProximityPrize.SubmissionBinaryLower.ut2

namespace ProximityPrize.SubmissionBinaryLower.uAnu
open ucg (count)
open uAYd (uAXM uAaa)
open ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt uf8 uck ucK ucU
open ucZ BinaryWeightedMultiplicity BCHKSSubstitutionVanish ucT.Weighted
open u1T (A)
open ubx (ufs linePow)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private abbrev m:ℕ:=300
private abbrev s:ℕ:=212
private abbrev W:ℕ:=886091999
private abbrev minWF:ℕ:=5*wY-1
private abbrev maxWF:ℕ:=5872020
private abbrev delay (q:ℕ):ℕ:=q*max (W/(wY-1)) (s+2*m)
private abbrev B:ℕ:=(W+s*(maxWF-(wY-1)))/wY
private abbrev seedCap (q:ℕ):ℕ:=(s+1)*(1902+q)+delay q
open ueS
set_option maxRecDepth 8000
private theorem unD:udw wY W s=30697029802737 ∧ gMoment wY W s=10593920863160116:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem highCounts0:udw wY (W-5454874) (s-1)=30166109301860 ∧ gMoment wY (W-5454874) (s-1)=10348955948968350:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem highCounts1:udw wY (W-5466974) (s-1)=30165169131860 ∧ gMoment wY (W-5466974) (s-1)=10348514455723850:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem highCounts2:udw wY (W-5474774) (s-1)=30164563071860 ∧ gMoment wY (W-5474774) (s-1)=10348229856772850:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem highCounts3:udw wY (W-5480074) (s-1)=30164151261860 ∧ gMoment wY (W-5480074) (s-1)=10348036475434350:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem highCounts4:udw wY (W-5483874) (s-1)=30163856001860 ∧ gMoment wY (W-5483874) (s-1)=10347897824663350:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem highCounts5:udw wY (W-5486674) (s-1)=30163638441860 ∧ gMoment wY (W-5486674) (s-1)=10347795660937350:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem highCounts6:udw wY (W-5488774) (s-1)=30163475271860 ∧ gMoment wY (W-5488774) (s-1)=10347719038142850:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem unE:rankKerD m s=14003336 ∧ localMoment m s=3915100165:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u7i:rankKerD (m-0) (s-1)=13954270 ∧ localMoment (m-0) (s-1)=3895471145:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u7j:rankKerD (m-1) (s-1)=13849736 ∧ localMoment (m-1) (s-1)=3857505679:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ump:rankKerD (m-2) (s-1)=13745625 ∧ localMoment (m-2) (s-1)=3819793167:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umL:rankKerD (m-3) (s-1)=13641937 ∧ localMoment (m-3) (s-1)=3782332763:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uARk {q:ℕ} (hq:q=1∨q=2):
  max (seedCap q:ℚ) (u1T.uhQ q B (seedCap q)) ≤
   if q=1 then 3000000000000000000 else 3000000000000000000:=by
 rcases hq with rfl | rfl<;>decide +kernel
attribute [local irreducible] Polynomial.resultant in
private theorem uAlJ {L:Type} [Field L] [CharP L 2]
  (F G:ContactPoly (Polynomial L)) (d q H U D:ℕ)
  (hf:mixed q F≤ H) (hg:mixed q G≤ H+D) (hu:H≤ U) (j a:ℕ):
  (((resultant F G 1 d).coeff j).coeff a).natDegree≤(d+1)*U+D:=by
 let p:=((resultant F G 1 d).coeff j).coeff a
 change p.natDegree≤_
 by_cases zero:p=0
 ·rw[zero,Polynomial.natDegree_zero]
  exact Nat.zero_le _
 have ne:p.coeff p.natDegree≠0:=by
  rw[coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr zero
 have hh:=ubo.uv9 F G q H (H+D) d hf hg a j p.natDegree ne
 simp only[zero_mul,zero_add,one_mul] at hh
 have hb:p.natDegree≤(d+1)*H+D:=by
  rw[Nat.add_mul,one_mul]
  clear * - hh
  omega
 exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)
def bandSurplus (v₀ w₀ q H:ℕ):ℤ:=
 sourceSize wY W s q (H+delay q)-sourceSize wY (W-w₀) (s-1) q (delay q)-
  ((N:ℤ)-(v₀:ℤ))*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q))-
  (v₀:ℤ)*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))
private def umX (q:ℕ):ℤ:=if q=1 then 50259644 else 100415600
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
private theorem uAmH {q H:ℕ} (v₀ w₀ h₀:ℕ) (r₀:ℤ) (start:0<bandSurplus v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*umX q)
  (hq:q=1∨q=2) (high:(h₀*q+1)≤ H):
  0< bandSurplus v₀ w₀ q H+(r₀:ℤ)*umX q:=by
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*rankKerD m s
 have nonnegative:0≤ slope:=by dsimp only[slope];rw[unD.1,unE.1];decide +kernel
 have changeH:bandSurplus v₀ w₀ q H+(r₀:ℤ)*umX q=bandSurplus v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*umX q+slope*((H:ℤ)-((h₀*q+1):ℕ)):=by
  unfold bandSurplus slope sourceSize localSize
  push_cast
  ring
 rw[changeH]
 exact add_pos_of_pos_of_nonneg start
  (mul_nonneg nonnegative (sub_nonneg.mpr (by exact_mod_cast high)))
private theorem uAh3 {q j:ℕ} (hq:q=1∨q=2) (hj:j≤3):
  localSize (m-2) (s-1) q (delay q)-localSize (m-j) (s-1) q (delay q) ≤
   (if j=3 then umX q else 0)
   - (if j=0 then 2*umX q else 0)-(if j=1 then umX q else 0):=by
 rcases hq with rfl|rfl<;>interval_cases j<;>
  simp only[localSize,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2] <;> decide +kernel
private theorem uw2 {q H WF:ℕ} (r₀:ℤ) (w₀:ℕ)
  (start:0<bandSurplus 0 w₀ q (37*q+1)+(r₀:ℤ)*umX q)
  (hq:q=1∨q=2) (high:37*q+1≤ H) (wf:w₀≤ WF) (k:I→ℕ) (hk:∀ i,k i≤3)
  (short:r₀+((Finset.univ.filter fun i=> k i=3).card:ℤ)≤
   2*((Finset.univ.filter fun i=> k i=0).card:ℤ)+(Finset.univ.filter fun i=> k i=1).card):
  (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q)-
   localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H)))<
   sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H):=by
 have ht:H+delay q-H=delay q:=by omega
 have mi (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,mi]
 let a:=localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)
 let c:=umX q
 have cp:0≤c:=by rcases hq with rfl|rfl<;>decide +kernel
 have site (i:I):
   localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q)≤
    a+(if k i=3 then c else 0)-(if k i=0 then 2*c else 0)-(if k i=1 then c else 0):=by
  have hh:=uAh3 hq (hk i)
  dsimp only[a,c]
  linarith only[hh]
 have total:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i (_:i∈(Finset.univ:Finset I))=> site i)
 conv_rhs at total =>
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
   ←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter]
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at total
 have rpay:=mul_le_mul_of_nonneg_right short cp
 have bound:(∑ i:I,(localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q))) ≤
   (N:ℤ)*a-(r₀:ℤ)*c:=by
  linarith only[total,rpay]
 have fcap:q*((W-w₀)/(wY-1))≤ delay q+1:=
  ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W w₀))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
 have cofactor:=uAXM (w:=wY) (xWt:=W-WF) (yWt:=W-w₀) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left wf W) fcap
 have surplus:=uAmH 0 w₀ 37 r₀ start hq high
 unfold bandSurplus at surplus
 dsimp only[a,c] at bound
 push_cast at surplus
 linarith only[bound,cofactor,surplus]
private theorem highStart0 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5454874 q (37*q+1)+(65433:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,highCounts0.1,highCounts0.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem highStart1 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5466974 q (37*q+1)+(58394:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,highCounts1.1,highCounts1.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem highStart2 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5474774 q (37*q+1)+(53856:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,highCounts2.1,highCounts2.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem highStart3 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5480074 q (37*q+1)+(50773:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,highCounts3.1,highCounts3.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem highStart4 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5483874 q (37*q+1)+(48562:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,highCounts4.1,highCounts4.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem highStart5 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5486674 q (37*q+1)+(46933:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,highCounts5.1,highCounts5.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem highStart6 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5488774 q (37*q+1)+(45711:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,highCounts6.1,highCounts6.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
attribute [local irreducible] ubx.uhQ Polynomial.resultant in
private theorem uChg {u₀ u₁:I→K} {q:ℕ} (qpos:1≤ q)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902)
  (μ σ weight delayCap wfCap:ℕ) (hi:f.WF≤ wfCap) (hs:1≤σ)
  (wc:q*(weight/(wY-1))≤ delayCap+1) (mc:q*(σ+2*μ)≤ delayCap+1)
  (load:(weight:ℤ)<2*(μ:ℤ)*A)
  (budget:let H:=mixed q f.F
   (∑ i,(localSize (mult μ 0 (f.k i)) σ q (H+delayCap) -
    localSize (mult μ 0 (f.k i)-f.k i) (σ-1) q (H+delayCap-H))) <
   sourceSize wY weight σ q (H+delayCap)-sourceSize wY (weight-f.WF) (σ-1) q (H+delayCap-H))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native:∀z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (cost:ℕ)
  (paid:max (((σ+1)*(1902+q)+delayCap:ℕ):ℚ)
    (u1T.uhQ q ((weight+σ*(wfCap-(wY-1)))/wY) ((σ+1)*(1902+q)+delayCap))≤(cost:ℚ)):
  SliceTicket u₀ u₁ q S P Az cost:=by
 classical
 let H:=mixed q f.F
 let T:=H+delayCap
 have hH:H≤1902+q:=(uADo q f.F).trans (by rw[f.slope,mul_one];omega)
 have ht:H≤ T:=Nat.le_add_right _ _
 have tsub:T-H=delayCap:=by omega
 have capW:q*(weight/(wY-1))≤ T-H+1:=by rwa [tsub]
 have capM i:q*(σ+2*mult μ 0 (f.k i))≤ T-H+1:=by
  simpa only [tsub,mult,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using mc
 have rootLoad:(weight:ℤ)<(2*(μ:ℤ)+3*0)*A-0*(0-(-5*(N:ℤ))):=by simpa only [mul_zero,zero_mul,add_zero,sub_zero] using load
 obtain ⟨G,proper,gW,gT,_,each⟩:=uBEs (W:=weight) (s:=σ) (m:=μ) (d:=0) (A:=A)
  (by decide:1< wY) hs ht (Nat.zero_le μ)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
  f.k f.fc f.F f.eq f.fw rfl f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd
  capW capM budget 0 (-5*(N:ℤ)) (N:ℤ) rootLoad
 let R:=resultant f.F G 1 σ
 have original:=uu4 f.F G wY f.WF weight 1 σ f.fw.le gW (by simpa using f.lower)
 have within:ubm R wY≤weight+σ*(f.WF-(wY-1)):=by
  simpa only [R,Nat.one_mul] using original
 have room:=within.trans
  (Nat.add_le_add_left (Nat.mul_le_mul_left σ (Nat.sub_le_sub_right hi (wY-1))) weight)
 have rb:R.natDegree≤(weight+σ*(wfCap-(wY-1)))/wY:=by
  have rcoeff:R.coeff R.natDegree≠0:=by
   rw[coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr proper
  have wr:=ukg R wY R.natDegree rcoeff
  apply (Nat.le_div_iff_mul_le (by decide:0< wY)).mpr
  rw[Nat.mul_comm]
  exact (Nat.le_add_left _ _).trans (wr.trans room)
 have capR j a:((R.coeff j).coeff a).natDegree≤(σ+1)*(1902+q)+delayCap:=
  uAlJ f.F G σ q H (1902+q) delayCap le_rfl gT hH j a
 have van z (hz:z∈S):triEval R z (P z)=0:=by
  obtain ⟨dz⟩:=native z hz
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  obtain ⟨low,upper⟩:=uAaa f.k (Az z)
  exact (each z (P z) (Az z) pd many (fun i hi=>(fit i).mp hi) root low upper).1
 exact SliceTicket.ordinary R _ _ proper rb capR van paid
attribute [local irreducible] ubx.uhQ Polynomial.resultant in
theorem pay {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (hk:∀i,f.k i≤3) (high:37*q+1≤mixed q f.F)
  (ridge:ut2.HighRidge ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native:∀z∈S,Nonempty (NativeAt f z (P z) (Az z))):
  FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 classical
 have hi:f.WF≤maxWF:=window.upper.le
 let weight:=W
 let σ:=s
 let μ:=m
 let wfCap:=maxWF
 let delayCap:=delay q
 have budget:
   (∑ i,(localSize (mult m 0 (f.k i)) s q (mixed q f.F+delay q)-
    localSize (mult m 0 (f.k i)-f.k i) (s-1) q (mixed q f.F+delay q-mixed q f.F)))<
    sourceSize wY W s q (mixed q f.F+delay q)-sourceSize wY (W-f.WF) (s-1) q (mixed q f.F+delay q-mixed q f.F):=by
  unfold ut2.HighRidge at ridge
  unfold count at ridge
  rcases ridge with ⟨ht,hr⟩|⟨ht,hr⟩|⟨ht,hr⟩|⟨ht,hr⟩|⟨ht,hr⟩|⟨ht,hr⟩|⟨ht,hr⟩
  ·exact uw2 65433 5454874 (highStart0 hq) hq high (by omega) f.k hk (by omega)
  ·exact uw2 58394 5466974 (highStart1 hq) hq high (by omega) f.k hk (by omega)
  ·exact uw2 53856 5474774 (highStart2 hq) hq high (by omega) f.k hk (by omega)
  ·exact uw2 50773 5480074 (highStart3 hq) hq high (by omega) f.k hk (by omega)
  ·exact uw2 48562 5483874 (highStart4 hq) hq high (by omega) f.k hk (by omega)
  ·exact uw2 46933 5486674 (highStart5 hq) hq high (by omega) f.k hk (by omega)
  ·exact uw2 45711 5488774 (highStart6 hq) hq high (by omega) f.k hk (by omega)
 have hs:1≤σ:=by decide
 have wc:q*(weight/(wY-1))≤delayCap+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(σ+2*μ)≤delayCap+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 have load:(weight:ℤ)<2*(μ:ℤ)*A:=by decide +kernel
 let cost:=3000000000000000000
 have paid:max (seedCap q:ℚ) (u1T.uhQ q B (seedCap q)) ≤ (cost:ℚ):=by
  simpa only[ite_self,cost,Nat.cast_ofNat] using uARk hq
 have ticket:SliceTicket u₀ u₁ q S P Az cost:=
  uChg (by omega) f window.seed μ σ weight delayCap wfCap hi hs wc mc load budget S P Az native cost paid
 refine ⟨∅,1,fun _=> S,fun _=>cost,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·simp
 ·simp [cost];omega
end ProximityPrize.SubmissionBinaryLower.uAnu
