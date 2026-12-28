import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ueX (uj1)
private theorem a7:JrG 1048575 3288 20237 3289 = ![5410405,11859607760,0,0x2c2e2fe8ab1ec8,0x1a99ff50b3a894a42,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem a8:JrG 1048575 3288 20237 20237 = ![61143903,667424882222,0,0x9b65945c74f9eea,0x203d189f3cd02629ff6,0,0,0]:=by
 apply udB 1048575 3288 20237 3289 8474 0 3288 0 3289 0 0 (by decide) _ _ a7
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem a9:JrG 1048575 3288 20237 20238 = ![61147191,667491421478,0,0x9b698bab285db3e,0x203e5224152b0c19c3a,0,0,0]:=by
 rw[show (20238:ℕ)=20237+1 by decide,JrM,a8]
 decide +kernel
theorem ufc:JrG 1048575 3288 20237 23526 = ![66552663,782809057842,5927099500,0xb643014e7901a0e,0x28febece6bb55174658,0x75f451f75c96e498e,0x75f45a2b5128,9745632676780]:=by
 apply udB 1048575 3288 20237 20238 1644 1 3288 2 3286 2 (-2) (by decide) _ _ a9
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ab:JrG 1048575 3287 20233 3288 = ![5407116,11848793528,0,0x2c23dfb822a36c,0x1a91b7f1be198e4a2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ai:JrG 1048575 3287 20233 20234 = ![61117091,667025958752,0,0x9b4dcd476803e9b,0x2036ebfb6ece06ce5d6,0,0,0]:=by
 apply udB 1048575 3287 20233 3288 8473 0 3287 0 3288 0 0 (by decide) _ _ ab
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aj:JrG 1048575 3287 20233 23520 = ![66519275,782250041652,5921694028,0xb621af67e42f077,0x28f512ca1d1ad8f5d18,0x75d293b4d72675286,0x75d29be66da0,9733783883252]:=by
 apply udB 1048575 3287 20233 20234 1643 1 3286 2 3286 2 (-2) (by decide) _ _ ai
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:JrG 1048575 3287 20233 23521 = ![66519275,782250041652,5921694028,0xb621af67e42f077,0x28f512ca1d1ad8f5d18,0x75d293b4d72675286,0x75d29be66da0,9733783883252]:=by
 rw[show (23521:ℕ)=23520+1 by decide,JrM,aj]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1012,11210438000,206,134,428191,10389764526,(if q=1 then 21598105374 else 38002445885),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 6991 33389 36083619640 264684000 q (571594685*q)
   (0x526ec3943d57c000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem qLe:Jcl 6991 3288=128868654080/\JQS 6991 3288=753978281657102:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLf:Jcl 6990 3287=128796793591/\JQS 6990 3287=753423247361660:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLg:Jcl 6991 3287=128837355588/\JQS 6991 3287=753744553882238:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLh:Jcl 6989 3287=128756238169/\JQS 6989 3287=753102032759582:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLi:Jcl 8376 3288=191374468600/\JQS 8376 3288=0x4982b227e2b32:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLj:Jcl 8374 3287=191227109139/\JQS 8374 3287=0x496f7c8779274:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLk:Jcl 8343 3288=189738440668/\JQS 8343 3288=0x48a5fb96bf25e:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLl:Jcl 8340 3287=189542520166/\JQS 8340 3287=0x488c4a43bd8be:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uu8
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def affineWeight (n₀ n₁ n₃ E N:ℤ):ℤ:=
 26459126839-2770*(n₀+n₁)-66*n₃-2770*E+0*N
def localCost (q T H m k:ℕ):ℤ:=
 (Jcl m 3288:ℤ)*(T+1)-q*(JQS m 3288) -
  ((Jcl (m-k) 3287:ℤ)*((T:ℤ)-H+1)-q*(JQS (m-k) 3287))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=571456589*q
 (W+1)*((T+1)*66552663-q*782809057842-h*5927099500) -
  (T+1)*0xb643014e7901a0e+q*0x28febece6bb55174658+h*0x75f451f75c96e498e -
  tau*((T+1)*5927099500-q*0x75f45a2b5128-h*9745632676780)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=571456589*q
 (W-WF+2)*((T-H+1)*66519275-q*782250041652-h*5921694028) -
  (T-H+1)*0xb621af67e42f077+q*0x28f512ca1d1ad8f5d18+h*0x75d293b4d72675286 -
  tau*((T-H+1)*5921694028-q*0x75d29be66da0-h*9733783883252)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N:ℤ):ℤ:=
 let T:ℕ:=571456589*q
 n₀*localCost q T H 6991 0 +
 n₁*localCost q T H 6991 1 +
 (E-N)*localCost q T H 6991 2 +
 N*localCost q T H 6991 2 +
 nᵣ*localCost q T H 8376 2 +
 n₃*localCost q T H 8343 3 +
 nᵣ*((feeRows 8376 3288 1385 20237)*((T:ℤ)+3288*H+1)-330731566675*q) +
 N*(0*((T:ℤ)+1)+0*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E N
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*23525+3288*tau<=affineWeight n₀ n₁ n₃ E N/\
 1048575*23520+3287*tau<=affineWeight n₀ n₁ n₃ E N-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N/\
 0 < rawMargin q (40*q) 0 t n₀ n₁ n₃ E tau N/\
 0 < rawMargin q (40*q) (35*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] Jcl JQS in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N:ℤ)
  (ak:0<=n₀) (al:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
  (ec:E+3*n₃<=279038) (small:0<=N) (nt:N<=279038)
  (cap1:n₁<=423126) (capz:tau<=423126)
  (room:0<=(1790421374:ℤ)-t-3288*tau+0*N-2770*n₀-2770*n₁-66*n₃-2770*E)
  (row:292683*1000000<=1000000*t+2438450*n₀+1219161*n₁-1153087*n₃-81240*tau+0*N):
  udx q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;linarith only[room,ht]
 ·unfold affineWeight;linarith only[room,hz]
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    qLe.1,qLe.2,qLf.1,qLf.2,qLg.1,qLg.2,qLh.1,qLh.2,qLi.1,qLi.2,qLj.1,qLj.2,qLk.1,qLk.2,qLl.1,qLl.2] <;>
   linarith only[ec,cap1,capz,row,ak,al,hv,he,hz,room,ht]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=40*q) (hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau N:ℤ) (pass:udx q t n₀ n₁ n₃ E tau N):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau N:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N:=c0
 have p1:0 < rawMargin q (40*q) 0 t n₀ n₁ n₃ E tau N:=c1
 have p2:0 < rawMargin q (40*q) (35*q) t n₀ n₁ n₃ E tau N:=c2
 have eq:35*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N =
   (40*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N +
   ((H:ℤ)-5*q-h)*rawMargin q (40*q) 0 t n₀ n₁ n₃ E tau N +
   (h:ℤ)*rawMargin q (40*q) (35*q) t n₀ n₁ n₃ E tau N:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl|rfl<;>decide
 have a:0<=40*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=35*(q:ℤ)) bad
 rcases (show 0<40*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e|e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
end ProximityPrize.SubmissionBinaryLower.uu8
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have ak:(∑ i∈Az,ucU.charge (k i)) =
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
 rw[ak]
 ring
noncomputable def excTwo {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2/\exceptional f i
theorem ue9 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=(uc1.exceptions f).card:=rfl
theorem ud4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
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
  (Fintype.card (ud2 ↥(E) w₀ J₀ T H (fun _=> b)):ℤ) -
   Fintype.card (ud7 ↥(E) w₀ J₀ T H (fun _=> b) (fun _=>1))<=
   ((E).card:ℤ)*(cost*((T:ℤ)+1)+extra*H):=by
 have single:
   (∑ i:Fin b,(((ugH w₀ J₀ T H i.val).card:ℤ)-(ugN w₀ J₀ T H 1 i.val).card))<=
    cost*((T:ℤ)+1)+extra*H:=by
  have c: (∑ j∈Finset.range b,((w₀:ℤ)+2*j+1))=cost:=by rw[u87,cs]
  have d: (∑ j∈Finset.range b,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=extra:=by rw[u86,es]
  rw[← c,← d,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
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
  (Fintype.card (ud2 ↥(udc f) 3288 23525 T H (fun _=> 0)):ℤ) -
   Fintype.card (ud7 ↥(udc f) 3288 23525 T H (fun _=> 0) (fun _=>1))<=
   ((udc f).card:ℤ)*(0*((T:ℤ)+1)+0*H):=by
 exact u82 3288 23525 (by decide) (udc f) T H ht 0 _ _ (by norm_num) (by norm_num)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(6991*A+1385*(regular f).card+1352*(three f).card+0*(udc f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 6991+(if i∈regular f then 1385 else 0)+(if i∈three f then 1352 else 0)+(if i∈udc f then 0 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1385 else 0)+(if i∈udc f then 0 else 0)
theorem uf1 (nr n₀ n₁ n₃ E N:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(6991*1476900+1385*nr+1352*n₃+0*N)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E N:=by
 have po:1<=2*(6991*1476900+1385*nr+1352*n₃+0*N):=by omega
 zify [po];unfold affineWeight;omega
theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*6991 else 0) +
    (if i∈regular f then 2*1385 else 0) +
    (if i∈three f then 2*1352 else 0) +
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
 unfold weight;have hA:A=1476900:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476900<=a)=>
  (by omega:2*(6991*1476900+1385*r+1352*t+0*e)-1 <
   a*(2*6991)+r*(2*1385)+t*(2*1352)+e*(2*0)))
  Az.card (regular f).card (three f).card (udc f).card many
theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (6991+r+t+e) k 3288<=l+2*r):
  (2*6991:ℤ)+2*(t:ℤ)+2*(e:ℤ)+3288*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5666000) (h2:ne<=279038/\nt<=93013)
  (h3:w+2*1385*nr<=2*(6991*1476900+1385*nr+1352*nt+0*ne)-1+3288*(wf-1048574)):
  w<=36083619640:=by
 have up:wf-1048574<=4617426:=Nat.sub_le_sub_right h1 1048574
 have top:w+2*1385*nr<=2*(6991*1476900+1385*nr+1352*nt+0*ne)+3288*4617426:=
  h3.trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left 3288 up))
 linarith only [top,h2.1,h2.2]
theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  (hi:f.WF<=5666000) (charge:(udc f).card<=279038/\(three f).card<=93013)
  (wt:ubm Q wY+2*1385*(regular f).card<=weight f+3288*(f.WF-(wY-1))):
  ubm Q wY<=36083619640:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476900:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (ao:(udc f).card<=279038)
  (wt:ubm Q wY+2*1385*(regular f).card<=weight f+3288*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 3288<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2770 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(6991:ℤ)*((Az.card:ℤ)-(A:ℤ))<=264684000:=by
 classical
 have site (i:I):
   (13982:ℤ)+(if i∈three f then (2704:ℤ) else 0)+(if i∈udc f then (0:ℤ) else 0)+3288*(2*(f.k i:ℤ)-1)<=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1385 else 0) (if i∈three f then 1352 else 0)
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
 have wI:(ubm Q wY:ℤ)+2770*((regular f).card:ℤ)<=
   2*(6991*1476900+1385*((regular f).card:ℤ)+1352*((three f).card:ℤ)+0*((udc f).card:ℤ))-1+3288*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have am:=f.lower;rw[hw] at h am
  have al:1<=2*(6991*1476900+1385*(regular f).card+1352*(three f).card+0*(udc f).card):=
   (fun r t e=> (by omega:1<=2*(6991*1476900+1385*r+1352*t+0*e))) _ _ _
  have hW:(weight f:ℤ)=2*(6991*1476900+1385*((regular f).card:ℤ)+1352*((three f).card:ℤ)+0*((udc f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476900:=rfl;rw[hA];zify [al]
  push_cast [Nat.cast_sub am] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=80500:=by omega
 have aq:((udc f).card:ℤ)<=279038:=by exact_mod_cast ao
 have ak:(0:ℤ)<=((Az ∩ udc f).card:ℤ):=by positivity
 change _-_+2*(6991:ℤ)*((Az.card:ℤ)-(1476900:ℕ))<=(264684000:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,aq,ak]
theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 6991 0 +
   (count f.k 1:ℤ)*localCost q T H 6991 1 +
   ((exceptionalCount f:ℤ)-(udc f).card)*localCost q T H 6991 2 +
   ((udc f).card:ℤ)*localCost q T H 6991 2 +
   ((regular f).card:ℤ)*localCost q T H 8376 2 +
   (count f.k 3:ℤ)*localCost q T H 8343 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let ak:=excTwo f
 let al:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have am: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 6991 0 else 0) +
   (if i∈s1 then localCost q T H 6991 1 else 0) +
   (if i∈ak then localCost q T H 6991 2 else 0) +
   (if i∈udc f then localCost q T H 6991 2 - localCost q T H 6991 2 else 0) +
   (if i∈al then localCost q T H 8376 2 else 0) +
   (if i∈s3 then localCost q T H 8343 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉excTwo f):i∉udc f:=fun hi=>ne (uoc f hi)
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,ak,al,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,ak,al,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈udc f <;> simp[s0,s1,ak,al,s3,hki,nr,he,nt,primaryDepth,hx] <;> ring
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,ak,al,s3,hki,hr,he,thin he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,ak,al,s3,hki,nr,ne,thin ne,ht,primaryDepth]
 simp only[am,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,ak,al,s3]
 rw[ud4];unfold count;ring
theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
theorem uex (S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2/\
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=8376/\missDepth f i=1385:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ udc f:=fun he=> fibre.2 (Finset.mem_filter.mp (uoc f he)).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈udc f):f.k i=2/\exceptional f i/\missDepth f i=0:=by
 have fibre:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i<=9728:=by
 unfold primaryDepth;split_ifs<;>omega
theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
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
 have ak:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs ak
theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=571456589*q:=by
 rcases hq with rfl|rfl<;>omega
theorem ugy {wf r t e:ℕ} (h:wf<=5666000):
 wf<=2*(6991*1476900+1385*r+1352*t+0*e)-1:=by omega
theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(20237+3288)+h*3288<=571456589*q+1:=by
 rcases hq with rfl|rfl<;>omega
theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(20237+3288-5)+h*3287<=571456589*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=9728):
  q*(3288+2*pd)<=571456589*q+1:=by
 rcases hq with rfl|rfl<;>omega
theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=9728):
  q*(3287+2*(pd-k))<=571456589*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=571456589*q+3288*H):d<=571594685*q:=by
 rcases hq with rfl|rfl<;>omega
theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (yR4 w W₁ s q T J d h₀) =
 Fintype.card (yR4 w W₂ s q T J d h₀):=by cases h;rfl
theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.YMH (a j) s v J q T)) =
  n*Fintype.card (ubo.YMH b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
end ProximityPrize.SubmissionBinaryLower.uu8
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5666000) (n3:(three f).card<=93013)
  (d:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (av:(udc f).card<=279038)
  (smallH:mixed q f.F<=40*q)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card):
  YNB u₀ u₁ q S P Az (0x526ec3943d57c000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=YPr d
 let T:=571456589*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have ak:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have aA:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) ak
 obtain ⟨part,h3⟩:=ugn f kcap
 have al:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (udc f).card:=by
  unfold weight;have hA:A=1476900:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 have roomS:1048575*(20237+3288)+3288*d.natDegree<=weight f:=by
  have:=pass.1;rw[← al] at this;exact_mod_cast this
 have am:f.WF<=weight f:=by
  unfold weight;have hA:A=1476900:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(20237+3288-5)+3287*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[← al] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub am];linarith only[this]
 have sr:q*(20237+3288)+h*3288<=T+1:=ugw hq height ak
 have cr:q*(20237+3288-5)+h*3287<=T-H+1:=ugv hq height ak
 have lowG:JrJ 1048575 (weight f) 3288 q T 20237 d.natDegree h 1<=
   2*(Fintype.card (yR4 wY (weight f) 3288 q T 20237 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 3288 q T 20237 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have aw:2*(Fintype.card (yR4 wY (weight f-f.WF) 3287 q (T-H) 20233 d.natDegree h):ℤ)<=
   JrJ 1048575 (weight f-f.WF) 3287 q (T-H) 20233 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 3287 q (T-H) 20233 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:JrJ 1048575 (weight f) 3288 q T 20237 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:JrJ 1048575 (weight f-f.WF) 3287 q (T-H) 20233 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub am,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq aA smallH ak _ _ _ _ _ _ _ pass
 have aB:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (YMB (primaryDepth f i) 3288 q T):ℤ) -
    Fintype.card (YMB (primaryDepth f i-f.k i) 3287 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(3288+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(3287+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 3288 q T r1
  have b:=udb (primaryDepth f i-f.k i) 3287 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:JrJ 1048575 (weight f-f.WF) 3287 q (T-H) 20233 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*((feeRows 8376 3288 1385 20237)*((T:ℤ)+3288*H+1)-330731566675*q)+
    ((udc f).card:ℤ)*(0*((T:ℤ)+1)+0*H)) <
   JrJ 1048575 (weight f) 3288 q T 20237 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← al,← aB] at pos
  have aq:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[aq] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.YMH 8376 3288 1385 20237 q (T+3288*H)):ℤ) =
   (feeRows 8376 3288 1385 20237:ℤ)*((T:ℤ)+3288*H+1)-330731566675*q:=by
  have hc:q*(20237+4*3288)<=T+3288*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 8376 3288 1385 20237 q (T+3288*H) (by decide) (by decide) hc
  have tm:ubo.usd 8376 3288 1385 20237=1984389400050:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.YMH 8376 3288 1385 20237 q (T+3288*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=tail_debt f T H hT
 have num_surp:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 3288 q T)) +
    (regular f).card*Fintype.card (ubo.YMH 8376 3288 1385 20237 q (T+3288*H)) +
    Fintype.card (ud2 ↥(udc f) 3288 23525 T H (fun _=> 0)) +
    Fintype.card (yR4 wY (weight f-f.WF) 3287 q (T-H) 20233 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 3288 q T 20237 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 3287 q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 3288 23525 T H (fun _=> 0) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,aw,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)->I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r<=5/\∃ L:YN4 K,L≠0/\Bounds L 0 1 H/\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:YN4 K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 3288 q T)) +
    (∑ j,Fintype.card (ubo.YMH (primaryDepth f (r j)) 3288 1385 20237 q (T+3288*H))) +
    Fintype.card (ud2 ↥(udc f) 3288 23525 T H (fun _=> 0)) +
    Fintype.card (yR4 wY (weight f-wdeg wY f.F) 3287 q (T-mixed q f.F) 20233 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 3288 q T 20237 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 3287 q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 3288 23525 T H (fun _=> 0) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.YMH (primaryDepth f (r j)) 3288 1385 20237 q (T+3288*H))) =
    (regular f).card*Fintype.card (ubo.YMH 8376 3288 1385 20237 q (T+3288*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (yR4 wY (weight f-wdeg wY f.F) 3287 q (T-mixed q f.F) 20233 d.natDegree h) =
    Fintype.card (yR4 wY (weight f-f.WF) 3287 q (T-H) 20233 d.natDegree h):=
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
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=K8m
  (J:=20237) (JB:=23525) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1385 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1385) (fun _=> 0) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=>1) (fun _=> by decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=571594685*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge: (udc f).card<=279038/\(three f).card<=93013:=⟨av,n3⟩
 have qw:ubm Q wY<=36083619640:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have ao:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z ao
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:Jsy (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z ao))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(6991:ℤ)*((Az z).card-(A:ℤ))<=264684000:=by
  have ao:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z ao) av wt ordQ (gap z ao)
 let cost:=0x526ec3943d57c000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 6991 33389 (571594685*q) 36083619640 264684000
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.uu8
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
private theorem a7:JrG 1048575 4194 16853 4195 = ![8801110,24607903560,0,0x5babe45c61c914,0x46677795e32989d83,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem a8:JrG 1048575 4194 16853 16853 = ![61895091,583342415778,0,0x87d1e095f5bfc56,0x17aed674b89d0ec9f5a,0,0,0]:=by
 apply udB 1048575 4194 16853 4195 6329 0 4194 0 4195 0 0 (by decide) _ _ a7
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem a9:JrG 1048575 4194 16853 16854 = ![61899285,583413097260,0,0x87d6171933f4e3b,0x17afebcd669b4dae7e3,0,0,0]:=by
 rw[show (16854:ℕ)=16853+1 by decide,JrM,a8]
 decide +kernel
theorem ufc:JrG 1048575 4194 16853 21048 = ![70694103,743931717288,12299552274,0xad35bc2b1a5292c,0x2220494df866f845041,0xd3fc02ae693530cd9,0xd3fc1221218c,25795234906770]:=by
 apply udB 1048575 4194 16853 16854 2097 1 4194 2 4192 2 (-2) (by decide) _ _ a9
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ab:JrG 1048575 4193 16849 4194 = ![8796915,24590309730,0,0x5b9b1cff9479ed,0x46564973fd70de095,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ai:JrG 1048575 4193 16849 16850 = ![61869851,582997209018,0,0x87bd4d27a2be0dd,0x17aa28f9aa5681cef25,0,0,0]:=by
 apply udB 1048575 4193 16849 4194 6328 0 4193 0 4194 0 0 (by decide) _ _ ab
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aj:JrG 1048575 4193 16849 21042 = ![70660475,743401190250,12290757456,0xad161cfa3b358ed,0x2217fb93ea04ca3a9fd,0xd3c8541c09771a5c8,0xd3c8638afd80,25770644597040]:=by
 apply udB 1048575 4193 16849 16850 2096 1 4192 2 4192 2 (-2) (by decide) _ _ ai
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:JrG 1048575 4193 16849 21043 = ![70660475,743401190250,12290757456,0xad161cfa3b358ed,0x2217fb93ea04ca3a9fd,0xd3c8541c09771a5c8,0xd3c8638afd80,25770644597040]:=by
 rw[show (21043:ℕ)=21042+1 by decide,JrM,aj]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1290,11160558986,208,111,428214,13246686740,(if q=1 then 24405148574 else 42188071537),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5664 33629 36271788440 337617000 q (448305060*q)
   (0x526ec3943d57c000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem qLe:Jcl 5664 4194=97056504225/\JQS 5664 4194=521046221981720:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLf:Jcl 5663 4193=97000668513/\JQS 5663 4193=520643750641735:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLg:Jcl 5664 4193=97039379760/\JQS 5664 4193=520912774405240:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLh:Jcl 5662 4193=96961965653/\JQS 5662 4193=520374821869392:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLi:Jcl 7724 4194=194624789955/\JQS 7724 4194=0x49fbfd3f90da8:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLj:Jcl 7722 4193=194476755243/\JQS 7722 4193=0x49e8c7c392700:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLk:Jcl 6610 4194=137441785810/\JQS 6610 4194=820537887359240:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLl:Jcl 6607 4193=137277105833/\JQS 6607 4193=819234172327767:=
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
 25370589439-4120*(n₀+n₁)-2228*n₃-4120*E+0*N
def localCost (q T H m k:ℕ):ℤ:=
 (Jcl m 4194:ℤ)*(T+1)-q*(JQS m 4194) -
  ((Jcl (m-k) 4193:ℤ)*((T:ℤ)-H+1)-q*(JQS (m-k) 4193))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=448128912*q
 (W+1)*((T+1)*70694103-q*743931717288-h*12299552274) -
  (T+1)*0xad35bc2b1a5292c+q*0x2220494df866f845041+h*0xd3fc02ae693530cd9 -
  tau*((T+1)*12299552274-q*0xd3fc1221218c-h*25795234906770)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=448128912*q
 (W-WF+2)*((T-H+1)*70660475-q*743401190250-h*12290757456) -
  (T-H+1)*0xad161cfa3b358ed+q*0x2217fb93ea04ca3a9fd+h*0xd3c8541c09771a5c8 -
  tau*((T-H+1)*12290757456-q*0xd3c8638afd80-h*25770644597040)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N:ℤ):ℤ:=
 let T:ℕ:=448128912*q
 n₀*localCost q T H 5664 0 +
 n₁*localCost q T H 5664 1 +
 (E-N)*localCost q T H 5664 2 +
 N*localCost q T H 5664 2 +
 nᵣ*localCost q T H 7724 2 +
 n₃*localCost q T H 6610 3 +
 nᵣ*((feeRows 7724 4194 2060 16853)*((T:ℤ)+4194*H+1)-468713723010*q) +
 N*(0*((T:ℤ)+1)+0*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E N
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*21047+4194*tau<=affineWeight n₀ n₁ n₃ E N/\
 1048575*21042+4193*tau<=affineWeight n₀ n₁ n₃ E N-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N/\
 0 < rawMargin q (40*q) 0 t n₀ n₁ n₃ E tau N/\
 0 < rawMargin q (40*q) (35*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] Jcl JQS in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N:ℤ)
  (ak:0<=n₀) (al:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
  (ec:E+3*n₃<=279038) (zt:tau<=t) (tc:t<=425000) (hp:t+2*(n₀+n₁)<=530000)
  (row:0 < -2796812527882+10000000*t+21911789*n₀+10954728*n₁-10848918*n₃+41*E-1244774*tau):
  udx q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;linarith only[ec,zt,tc,hp,ak,al,hv,he,hz,ht]
 ·unfold affineWeight;linarith only[ec,zt,tc,hp,ak,al,hv,he,hz,ht]
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    qLe.1,qLe.2,qLf.1,qLf.2,qLg.1,qLg.2,qLh.1,qLh.2,qLi.1,qLi.2,qLj.1,qLj.2,qLk.1,qLk.2,qLl.1,qLl.2] <;>
   linarith only[row,ec,zt,tc,hp,ak,al,hv,he,hz,ht]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=40*q) (hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau N:ℤ) (pass:udx q t n₀ n₁ n₃ E tau N):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau N:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N:=c0
 have p1:0 < rawMargin q (40*q) 0 t n₀ n₁ n₃ E tau N:=c1
 have p2:0 < rawMargin q (40*q) (35*q) t n₀ n₁ n₃ E tau N:=c2
 have eq:35*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N =
   (40*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N +
   ((H:ℤ)-5*q-h)*rawMargin q (40*q) 0 t n₀ n₁ n₃ E tau N +
   (h:ℤ)*rawMargin q (40*q) (35*q) t n₀ n₁ n₃ E tau N:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl|rfl<;>decide
 have a:0<=40*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=35*(q:ℤ)) bad
 rcases (show 0<40*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e|e | e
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
theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have ak:(∑ i∈Az,ucU.charge (k i)) =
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
 rw[ak]
 ring
noncomputable def excTwo {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2/\exceptional f i
theorem ue9 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=(uc1.exceptions f).card:=rfl
theorem ud4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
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
  (Fintype.card (ud2 ↥(E) w₀ J₀ T H (fun _=> b)):ℤ) -
   Fintype.card (ud7 ↥(E) w₀ J₀ T H (fun _=> b) (fun _=>1))<=
   ((E).card:ℤ)*(cost*((T:ℤ)+1)+extra*H):=by
 have single:
   (∑ i:Fin b,(((ugH w₀ J₀ T H i.val).card:ℤ)-(ugN w₀ J₀ T H 1 i.val).card))<=
    cost*((T:ℤ)+1)+extra*H:=by
  have c: (∑ j∈Finset.range b,((w₀:ℤ)+2*j+1))=cost:=by rw[u87,cs]
  have d: (∑ j∈Finset.range b,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=extra:=by rw[u86,es]
  rw[← c,← d,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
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
  (Fintype.card (ud2 ↥(udc f) 4194 21047 T H (fun _=> 0)):ℤ) -
   Fintype.card (ud7 ↥(udc f) 4194 21047 T H (fun _=> 0) (fun _=>1))<=
   ((udc f).card:ℤ)*(0*((T:ℤ)+1)+0*H):=by
 exact u82 4194 21047 (by decide) (udc f) T H ht 0 _ _ (by norm_num) (by norm_num)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(5664*A+2060*(regular f).card+946*(three f).card+0*(udc f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 5664+(if i∈regular f then 2060 else 0)+(if i∈three f then 946 else 0)+(if i∈udc f then 0 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 2060 else 0)+(if i∈udc f then 0 else 0)
theorem uf1 (nr n₀ n₁ n₃ E N:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(5664*1476900+2060*nr+946*n₃+0*N)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E N:=by
 have po:1<=2*(5664*1476900+2060*nr+946*n₃+0*N):=by omega
 zify [po];unfold affineWeight;omega
theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*5664 else 0) +
    (if i∈regular f then 2*2060 else 0) +
    (if i∈three f then 2*946 else 0) +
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
 unfold weight;have hA:A=1476900:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476900<=a)=>
  (by omega:2*(5664*1476900+2060*r+946*t+0*e)-1 <
   a*(2*5664)+r*(2*2060)+t*(2*946)+e*(2*0)))
  Az.card (regular f).card (three f).card (udc f).card many
theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (5664+r+t+e) k 4194<=l+2*r):
  (2*5664:ℤ)+2*(t:ℤ)+2*(e:ℤ)+4194*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5666000) (h2:ne<=279038/\nt<=93013)
  (h3:w+2*2060*nr<=2*(5664*1476900+2060*nr+946*nt+0*ne)-1+4194*(wf-1048574)):
  w<=36271788440:=by
 have up:wf-1048574<=4617426:=Nat.sub_le_sub_right h1 1048574
 have top:w+2*2060*nr<=2*(5664*1476900+2060*nr+946*nt+0*ne)+4194*4617426:=
  h3.trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left 4194 up))
 linarith only [top,h2.1,h2.2]
theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  (hi:f.WF<=5666000) (charge:(udc f).card<=279038/\(three f).card<=93013)
  (wt:ubm Q wY+2*2060*(regular f).card<=weight f+4194*(f.WF-(wY-1))):
  ubm Q wY<=36271788440:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476900:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (ao:(udc f).card<=279038)
  (wt:ubm Q wY+2*2060*(regular f).card<=weight f+4194*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 4194<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 4120 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(5664:ℤ)*((Az.card:ℤ)-(A:ℤ))<=337617000:=by
 classical
 have site (i:I):
   (11328:ℤ)+(if i∈three f then (1892:ℤ) else 0)+(if i∈udc f then (0:ℤ) else 0)+4194*(2*(f.k i:ℤ)-1)<=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 2060 else 0) (if i∈three f then 946 else 0)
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
 have wI:(ubm Q wY:ℤ)+4120*((regular f).card:ℤ)<=
   2*(5664*1476900+2060*((regular f).card:ℤ)+946*((three f).card:ℤ)+0*((udc f).card:ℤ))-1+4194*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have am:=f.lower;rw[hw] at h am
  have al:1<=2*(5664*1476900+2060*(regular f).card+946*(three f).card+0*(udc f).card):=
   (fun r t e=> (by omega:1<=2*(5664*1476900+2060*r+946*t+0*e))) _ _ _
  have hW:(weight f:ℤ)=2*(5664*1476900+2060*((regular f).card:ℤ)+946*((three f).card:ℤ)+0*((udc f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476900:=rfl;rw[hA];zify [al]
  push_cast [Nat.cast_sub am] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=80500:=by omega
 have aq:((udc f).card:ℤ)<=279038:=by exact_mod_cast ao
 have ak:(0:ℤ)<=((Az ∩ udc f).card:ℤ):=by positivity
 change _-_+2*(5664:ℤ)*((Az.card:ℤ)-(1476900:ℕ))<=(337617000:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,aq,ak]
theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 5664 0 +
   (count f.k 1:ℤ)*localCost q T H 5664 1 +
   ((exceptionalCount f:ℤ)-(udc f).card)*localCost q T H 5664 2 +
   ((udc f).card:ℤ)*localCost q T H 5664 2 +
   ((regular f).card:ℤ)*localCost q T H 7724 2 +
   (count f.k 3:ℤ)*localCost q T H 6610 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let ak:=excTwo f
 let al:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have am: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 5664 0 else 0) +
   (if i∈s1 then localCost q T H 5664 1 else 0) +
   (if i∈ak then localCost q T H 5664 2 else 0) +
   (if i∈udc f then localCost q T H 5664 2 - localCost q T H 5664 2 else 0) +
   (if i∈al then localCost q T H 7724 2 else 0) +
   (if i∈s3 then localCost q T H 6610 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉excTwo f):i∉udc f:=fun hi=>ne (uoc f hi)
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,ak,al,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,ak,al,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈udc f <;> simp[s0,s1,ak,al,s3,hki,nr,he,nt,primaryDepth,hx] <;> ring
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,ak,al,s3,hki,hr,he,thin he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,ak,al,s3,hki,nr,ne,thin ne,ht,primaryDepth]
 simp only[am,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,ak,al,s3]
 rw[ud4];unfold count;ring
theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
theorem uex (S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2/\
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=7724/\missDepth f i=2060:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ udc f:=fun he=> fibre.2 (Finset.mem_filter.mp (uoc f he)).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈udc f):f.k i=2/\exceptional f i/\missDepth f i=0:=by
 have fibre:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i<=9728:=by
 unfold primaryDepth;split_ifs<;>omega
theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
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
 have ak:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs ak
theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=448128912*q:=by
 rcases hq with rfl|rfl<;>omega
theorem ugy {wf r t e:ℕ} (h:wf<=5666000):
 wf<=2*(5664*1476900+2060*r+946*t+0*e)-1:=by omega
theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(16853+4194)+h*4194<=448128912*q+1:=by
 rcases hq with rfl|rfl<;>omega
theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(16853+4194-5)+h*4193<=448128912*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=9728):
  q*(4194+2*pd)<=448128912*q+1:=by
 rcases hq with rfl|rfl<;>omega
theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=9728):
  q*(4193+2*(pd-k))<=448128912*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=448128912*q+4194*H):d<=448305060*q:=by
 rcases hq with rfl|rfl<;>omega
theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (yR4 w W₁ s q T J d h₀) =
 Fintype.card (yR4 w W₂ s q T J d h₀):=by cases h;rfl
theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.YMH (a j) s v J q T)) =
  n*Fintype.card (ubo.YMH b s v J q T):=by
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
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5666000) (n3:(three f).card<=93013)
  (d:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (av:(udc f).card<=279038)
  (smallH:mixed q f.F<=40*q)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card):
  YNB u₀ u₁ q S P Az (0x526ec3943d57c000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=YPr d
 let T:=448128912*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have ak:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have aA:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) ak
 obtain ⟨part,h3⟩:=ugn f kcap
 have al:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (udc f).card:=by
  unfold weight;have hA:A=1476900:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 have roomS:1048575*(16853+4194)+4194*d.natDegree<=weight f:=by
  have:=pass.1;rw[← al] at this;exact_mod_cast this
 have am:f.WF<=weight f:=by
  unfold weight;have hA:A=1476900:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(16853+4194-5)+4193*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[← al] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub am];linarith only[this]
 have sr:q*(16853+4194)+h*4194<=T+1:=ugw hq height ak
 have cr:q*(16853+4194-5)+h*4193<=T-H+1:=ugv hq height ak
 have lowG:JrJ 1048575 (weight f) 4194 q T 16853 d.natDegree h 1<=
   2*(Fintype.card (yR4 wY (weight f) 4194 q T 16853 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 4194 q T 16853 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have aw:2*(Fintype.card (yR4 wY (weight f-f.WF) 4193 q (T-H) 16849 d.natDegree h):ℤ)<=
   JrJ 1048575 (weight f-f.WF) 4193 q (T-H) 16849 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 4193 q (T-H) 16849 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:JrJ 1048575 (weight f) 4194 q T 16853 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:JrJ 1048575 (weight f-f.WF) 4193 q (T-H) 16849 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub am,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq aA smallH ak _ _ _ _ _ _ _ pass
 have aB:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (YMB (primaryDepth f i) 4194 q T):ℤ) -
    Fintype.card (YMB (primaryDepth f i-f.k i) 4193 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(4194+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(4193+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 4194 q T r1
  have b:=udb (primaryDepth f i-f.k i) 4193 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:JrJ 1048575 (weight f-f.WF) 4193 q (T-H) 16849 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*((feeRows 7724 4194 2060 16853)*((T:ℤ)+4194*H+1)-468713723010*q)+
    ((udc f).card:ℤ)*(0*((T:ℤ)+1)+0*H)) <
   JrJ 1048575 (weight f) 4194 q T 16853 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← al,← aB] at pos
  have aq:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[aq] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.YMH 7724 4194 2060 16853 q (T+4194*H)):ℤ) =
   (feeRows 7724 4194 2060 16853:ℤ)*((T:ℤ)+4194*H+1)-468713723010*q:=by
  have hc:q*(16853+4*4194)<=T+4194*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 7724 4194 2060 16853 q (T+4194*H) (by decide) (by decide) hc
  have tm:ubo.usd 7724 4194 2060 16853=2812282338060:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.YMH 7724 4194 2060 16853 q (T+4194*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=tail_debt f T H hT
 have num_surp:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 4194 q T)) +
    (regular f).card*Fintype.card (ubo.YMH 7724 4194 2060 16853 q (T+4194*H)) +
    Fintype.card (ud2 ↥(udc f) 4194 21047 T H (fun _=> 0)) +
    Fintype.card (yR4 wY (weight f-f.WF) 4193 q (T-H) 16849 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 4194 q T 16853 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 4193 q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 4194 21047 T H (fun _=> 0) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,aw,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)->I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r<=5/\∃ L:YN4 K,L≠0/\Bounds L 0 1 H/\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:YN4 K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 4194 q T)) +
    (∑ j,Fintype.card (ubo.YMH (primaryDepth f (r j)) 4194 2060 16853 q (T+4194*H))) +
    Fintype.card (ud2 ↥(udc f) 4194 21047 T H (fun _=> 0)) +
    Fintype.card (yR4 wY (weight f-wdeg wY f.F) 4193 q (T-mixed q f.F) 16849 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 4194 q T 16853 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 4193 q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 4194 21047 T H (fun _=> 0) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.YMH (primaryDepth f (r j)) 4194 2060 16853 q (T+4194*H))) =
    (regular f).card*Fintype.card (ubo.YMH 7724 4194 2060 16853 q (T+4194*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (yR4 wY (weight f-wdeg wY f.F) 4193 q (T-mixed q f.F) 16849 d.natDegree h) =
    Fintype.card (yR4 wY (weight f-f.WF) 4193 q (T-H) 16849 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(2060:ℕ)=2060:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\2060=missDepth f i)\/(∃ j,e j=i/\0=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈udc f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=K8m
  (J:=16853) (JB:=21047) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 2060 f.k (primaryDepth f) (missDepth f)
  (fun _=> 2060) (fun _=> 0) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=>1) (fun _=> by decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=448305060*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge: (udc f).card<=279038/\(three f).card<=93013:=⟨av,n3⟩
 have qw:ubm Q wY<=36271788440:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have ao:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z ao
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:Jsy (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z ao))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(5664:ℤ)*((Az z).card-(A:ℤ))<=337617000:=by
  have ao:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z ao) av wt ordQ (gap z ao)
 let cost:=0x526ec3943d57c000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 5664 33629 (448305060*q) 36271788440 337617000
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.ut2
namespace ProximityPrize.SubmissionBinaryLower.ut2B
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
private theorem a7:JrG 1048575 3080 17483 3081 = ![4747821,9748859120,0,0x24513927625298,0x147bdfe07ab0ddc36,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem a8:JrG 1048575 3080 17483 17483 = ![49113182,465891321842,0,0x6c79418fb9ceb56,0x13774bb2f6a1fabfc86,0,0,0]:=by
 apply udB 1048575 3080 17483 3081 7201 0 3080 0 3081 0 0 (by decide) _ _ a7
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem a9:JrG 1048575 3080 17483 17484 = ![49116262,465945169482,0,0x6c7c7735d9eeae2,0x137826e3ced5e230a8a,0,0,0]:=by
 rw[show (17484:ℕ)=17483+1 by decide,JrM,a8]
 decide +kernel
theorem ufc:JrG 1048575 3080 17483 20564 = ![53859462,553742591502,4872056420,0x80ed98224399072,0x19407c0bb1c88d6497c,0x544b44719e76a7dc2,92682346698480,7504184307620]:=by
 apply udB 1048575 3080 17483 17484 1540 1 3080 2 3078 2 (-2) (by decide) _ _ a9
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ab:JrG 1048575 3079 17479 3080 = ![4744740,9739369640,0,0x24482c63bb8504,0x147511c75bc347f96,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ai:JrG 1048575 3079 17479 17480 = ![49089540,465581744840,0,0x6c66cdcbeee7cc4,0x13731df43eb3f0fcef6,0,0,0]:=by
 apply udB 1048575 3079 17479 3080 7200 0 3079 0 3080 0 0 (by decide) _ _ ab
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aj:JrG 1048575 3079 17479 20558 = ![53829660,553301615540,4867313220,0x80d34f61d393368,0x1939cba0be9b68bb43c,0x543128be9783fadca,92570212710360,7494444937980]:=by
 apply udB 1048575 3079 17479 17480 1539 1 3078 2 3078 2 (-2) (by decide) _ _ ai
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:JrG 1048575 3079 17479 20559 = ![53829660,553301615540,4867313220,0x80d34f61d393368,0x1939cba0be9b68bb43c,0x543128be9783fadca,92570212710360,7494444937980]:=by
 rw[show (20559:ℕ)=20558+1 by decide,JrM,aj]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,948,10915363819,188,139,428186,9733805824,(if q=1 then 20647072491 else 36428351803),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5961 29803 32063852666 247940000 q (610131519*q)
   (0x526ec3943d57c000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem qLe:Jcl 5961 3080=86065663981/\JQS 5961 3080=438773553086770:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLf:Jcl 5960 3079=86011770580/\JQS 5960 3079=438408640591550:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLg:Jcl 5961 3079=86043742719/\JQS 5961 3079=438627459575250:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLh:Jcl 5959 3079=85979804600/\JQS 5959 3079=438189895023130:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLi:Jcl 7461 3080=140972881231/\JQS 7461 3080=856727698687770:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLj:Jcl 7459 3079=140853030350/\JQS 7459 3079=855760399602130:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLk:Jcl 7222 3080=131295933273/\JQS 7222 3080=777356439149932:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem qLl:Jcl 7219 3079=131142073430/\JQS 7219 3079=776137107943090:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ut2B
namespace ProximityPrize.SubmissionBinaryLower.ut2B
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
 23899057799-3000*(n₀+n₁)-478*n₃-3000*E+0*N
def localCost (q T H m k:ℕ):ℤ:=
 (Jcl m 3080:ℤ)*(T+1)-q*(JQS m 3080) -
  ((Jcl (m-k) 3079:ℤ)*((T:ℤ)-H+1)-q*(JQS (m-k) 3079))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=610002159*q
 (W+1)*((T+1)*53859462-q*553742591502-h*4872056420) -
  (T+1)*0x80ed98224399072+q*0x19407c0bb1c88d6497c+h*0x544b44719e76a7dc2 -
  tau*((T+1)*4872056420-q*92682346698480-h*7504184307620)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=610002159*q
 (W-WF+2)*((T-H+1)*53829660-q*553301615540-h*4867313220) -
  (T-H+1)*0x80d34f61d393368+q*0x1939cba0be9b68bb43c+h*0x543128be9783fadca -
  tau*((T-H+1)*4867313220-q*92570212710360-h*7494444937980)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N:ℤ):ℤ:=
 let T:ℕ:=610002159*q
 n₀*localCost q T H 5961 0 +
 n₁*localCost q T H 5961 1 +
 (E-N)*localCost q T H 5961 2 +
 N*localCost q T H 5961 2 +
 nᵣ*localCost q T H 7461 2 +
 n₃*localCost q T H 7222 3 +
 nᵣ*((feeRows 7461 3080 1500 17483)*((T:ℤ)+3080*H+1)-280432279750*q) +
 N*(0*((T:ℤ)+1)+0*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E N
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*20563+3080*tau<=affineWeight n₀ n₁ n₃ E N/\
 1048575*20558+3079*tau<=affineWeight n₀ n₁ n₃ E N-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N/\
 0 < rawMargin q (40*q) 0 t n₀ n₁ n₃ E tau N/\
 0 < rawMargin q (40*q) (35*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] Jcl JQS in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N:ℤ)
  (ak:0<=n₀) (al:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
  (ec:E+3*n₃<=279038) (zt:tau<=t) (tc:t<=425000) (hp:t+2*(n₀+n₁)<=530000)
  (row:0 < -2889989529000+10000000*t+23755874*n₀+11876803*n₁-11302425*n₃+20*E-881190*tau):
  udx q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;linarith only[ec,zt,tc,hp,ak,al,hv,he,hz,ht]
 ·unfold affineWeight;linarith only[ec,zt,tc,hp,ak,al,hv,he,hz,ht]
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    qLe.1,qLe.2,qLf.1,qLf.2,qLg.1,qLg.2,qLh.1,qLh.2,qLi.1,qLi.2,qLj.1,qLj.2,qLk.1,qLk.2,qLl.1,qLl.2] <;>
   linarith only[row,ec,zt,tc,hp,ak,al,hv,he,hz,ht]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=40*q) (hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau N:ℤ) (pass:udx q t n₀ n₁ n₃ E tau N):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau N:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N:=c0
 have p1:0 < rawMargin q (40*q) 0 t n₀ n₁ n₃ E tau N:=c1
 have p2:0 < rawMargin q (40*q) (35*q) t n₀ n₁ n₃ E tau N:=c2
 have eq:35*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N =
   (40*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N +
   ((H:ℤ)-5*q-h)*rawMargin q (40*q) 0 t n₀ n₁ n₃ E tau N +
   (h:ℤ)*rawMargin q (40*q) (35*q) t n₀ n₁ n₃ E tau N:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl|rfl<;>decide
 have a:0<=40*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=35*(q:ℤ)) bad
 rcases (show 0<40*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e|e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
end ProximityPrize.SubmissionBinaryLower.ut2B
namespace ProximityPrize.SubmissionBinaryLower.ut2B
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
theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have ak:(∑ i∈Az,ucU.charge (k i)) =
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
 rw[ak]
 ring
noncomputable def excTwo {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2/\exceptional f i
theorem ue9 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=(uc1.exceptions f).card:=rfl
theorem ud4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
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
  (Fintype.card (ud2 ↥(E) w₀ J₀ T H (fun _=> b)):ℤ) -
   Fintype.card (ud7 ↥(E) w₀ J₀ T H (fun _=> b) (fun _=>1))<=
   ((E).card:ℤ)*(cost*((T:ℤ)+1)+extra*H):=by
 have single:
   (∑ i:Fin b,(((ugH w₀ J₀ T H i.val).card:ℤ)-(ugN w₀ J₀ T H 1 i.val).card))<=
    cost*((T:ℤ)+1)+extra*H:=by
  have c: (∑ j∈Finset.range b,((w₀:ℤ)+2*j+1))=cost:=by rw[u87,cs]
  have d: (∑ j∈Finset.range b,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=extra:=by rw[u86,es]
  rw[← c,← d,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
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
  (Fintype.card (ud2 ↥(udc f) 3080 20563 T H (fun _=> 0)):ℤ) -
   Fintype.card (ud7 ↥(udc f) 3080 20563 T H (fun _=> 0) (fun _=>1))<=
   ((udc f).card:ℤ)*(0*((T:ℤ)+1)+0*H):=by
 exact u82 3080 20563 (by decide) (udc f) T H ht 0 _ _ (by norm_num) (by norm_num)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(5961*A+1500*(regular f).card+1261*(three f).card+0*(udc f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 5961+(if i∈regular f then 1500 else 0)+(if i∈three f then 1261 else 0)+(if i∈udc f then 0 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1500 else 0)+(if i∈udc f then 0 else 0)
theorem uf1 (nr n₀ n₁ n₃ E N:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(5961*1476900+1500*nr+1261*n₃+0*N)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E N:=by
 have po:1<=2*(5961*1476900+1500*nr+1261*n₃+0*N):=by omega
 zify [po];unfold affineWeight;omega
theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*5961 else 0) +
    (if i∈regular f then 2*1500 else 0) +
    (if i∈three f then 2*1261 else 0) +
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
 unfold weight;have hA:A=1476900:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476900<=a)=>
  (by omega:2*(5961*1476900+1500*r+1261*t+0*e)-1 <
   a*(2*5961)+r*(2*1500)+t*(2*1261)+e*(2*0)))
  Az.card (regular f).card (three f).card (udc f).card many
theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (5961+r+t+e) k 3080<=l+2*r):
  (2*5961:ℤ)+2*(t:ℤ)+2*(e:ℤ)+3080*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5666000) (h2:ne<=279038/\nt<=93013)
  (h3:w+2*1500*nr<=2*(5961*1476900+1500*nr+1261*nt+0*ne)-1+3080*(wf-1048574)):
  w<=32063852666:=by
 have up:wf-1048574<=4617426:=Nat.sub_le_sub_right h1 1048574
 have top:w+2*1500*nr<=2*(5961*1476900+1500*nr+1261*nt+0*ne)+3080*4617426:=
  h3.trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left 3080 up))
 linarith only [top,h2.1,h2.2]
theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  (hi:f.WF<=5666000) (charge:(udc f).card<=279038/\(three f).card<=93013)
  (wt:ubm Q wY+2*1500*(regular f).card<=weight f+3080*(f.WF-(wY-1))):
  ubm Q wY<=32063852666:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476900:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (ao:(udc f).card<=279038)
  (wt:ubm Q wY+2*1500*(regular f).card<=weight f+3080*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 3080<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 3000 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(5961:ℤ)*((Az.card:ℤ)-(A:ℤ))<=247940000:=by
 classical
 have site (i:I):
   (11922:ℤ)+(if i∈three f then (2522:ℤ) else 0)+(if i∈udc f then (0:ℤ) else 0)+3080*(2*(f.k i:ℤ)-1)<=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1500 else 0) (if i∈three f then 1261 else 0)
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
 have wI:(ubm Q wY:ℤ)+3000*((regular f).card:ℤ)<=
   2*(5961*1476900+1500*((regular f).card:ℤ)+1261*((three f).card:ℤ)+0*((udc f).card:ℤ))-1+3080*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have am:=f.lower;rw[hw] at h am
  have al:1<=2*(5961*1476900+1500*(regular f).card+1261*(three f).card+0*(udc f).card):=
   (fun r t e=> (by omega:1<=2*(5961*1476900+1500*r+1261*t+0*e))) _ _ _
  have hW:(weight f:ℤ)=2*(5961*1476900+1500*((regular f).card:ℤ)+1261*((three f).card:ℤ)+0*((udc f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476900:=rfl;rw[hA];zify [al]
  push_cast [Nat.cast_sub am] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=80500:=by omega
 have aq:((udc f).card:ℤ)<=279038:=by exact_mod_cast ao
 have ak:(0:ℤ)<=((Az ∩ udc f).card:ℤ):=by positivity
 change _-_+2*(5961:ℤ)*((Az.card:ℤ)-(1476900:ℕ))<=(247940000:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,aq,ak]
theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 5961 0 +
   (count f.k 1:ℤ)*localCost q T H 5961 1 +
   ((exceptionalCount f:ℤ)-(udc f).card)*localCost q T H 5961 2 +
   ((udc f).card:ℤ)*localCost q T H 5961 2 +
   ((regular f).card:ℤ)*localCost q T H 7461 2 +
   (count f.k 3:ℤ)*localCost q T H 7222 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let ak:=excTwo f
 let al:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have am: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 5961 0 else 0) +
   (if i∈s1 then localCost q T H 5961 1 else 0) +
   (if i∈ak then localCost q T H 5961 2 else 0) +
   (if i∈udc f then localCost q T H 5961 2 - localCost q T H 5961 2 else 0) +
   (if i∈al then localCost q T H 7461 2 else 0) +
   (if i∈s3 then localCost q T H 7222 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉excTwo f):i∉udc f:=fun hi=>ne (uoc f hi)
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,ak,al,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,ak,al,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈udc f <;> simp[s0,s1,ak,al,s3,hki,nr,he,nt,primaryDepth,hx] <;> ring
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,ak,al,s3,hki,hr,he,thin he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,ak,al,s3,hki,nr,ne,thin ne,ht,primaryDepth]
 simp only[am,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,ak,al,s3]
 rw[ud4];unfold count;ring
theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
theorem uex (S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2/\
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=7461/\missDepth f i=1500:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ udc f:=fun he=> fibre.2 (Finset.mem_filter.mp (uoc f he)).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈udc f):f.k i=2/\exceptional f i/\missDepth f i=0:=by
 have fibre:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i<=9728:=by
 unfold primaryDepth;split_ifs<;>omega
theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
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
 have ak:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs ak
theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=610002159*q:=by
 rcases hq with rfl|rfl<;>omega
theorem ugy {wf r t e:ℕ} (h:wf<=5666000):
 wf<=2*(5961*1476900+1500*r+1261*t+0*e)-1:=by omega
theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(17483+3080)+h*3080<=610002159*q+1:=by
 rcases hq with rfl|rfl<;>omega
theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(17483+3080-5)+h*3079<=610002159*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=9728):
  q*(3080+2*pd)<=610002159*q+1:=by
 rcases hq with rfl|rfl<;>omega
theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=9728):
  q*(3079+2*(pd-k))<=610002159*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=610002159*q+3080*H):d<=610131519*q:=by
 rcases hq with rfl|rfl<;>omega
theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (yR4 w W₁ s q T J d h₀) =
 Fintype.card (yR4 w W₂ s q T J d h₀):=by cases h;rfl
theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.YMH (a j) s v J q T)) =
  n*Fintype.card (ubo.YMH b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
end ProximityPrize.SubmissionBinaryLower.ut2B
namespace ProximityPrize.SubmissionBinaryLower.ut2B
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
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5666000) (n3:(three f).card<=93013)
  (d:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (av:(udc f).card<=279038)
  (smallH:mixed q f.F<=40*q)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card):
  YNB u₀ u₁ q S P Az (0x526ec3943d57c000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=YPr d
 let T:=610002159*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have ak:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have aA:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) ak
 obtain ⟨part,h3⟩:=ugn f kcap
 have al:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (udc f).card:=by
  unfold weight;have hA:A=1476900:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 have roomS:1048575*(17483+3080)+3080*d.natDegree<=weight f:=by
  have:=pass.1;rw[← al] at this;exact_mod_cast this
 have am:f.WF<=weight f:=by
  unfold weight;have hA:A=1476900:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(17483+3080-5)+3079*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[← al] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub am];linarith only[this]
 have sr:q*(17483+3080)+h*3080<=T+1:=ugw hq height ak
 have cr:q*(17483+3080-5)+h*3079<=T-H+1:=ugv hq height ak
 have lowG:JrJ 1048575 (weight f) 3080 q T 17483 d.natDegree h 1<=
   2*(Fintype.card (yR4 wY (weight f) 3080 q T 17483 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 3080 q T 17483 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have aw:2*(Fintype.card (yR4 wY (weight f-f.WF) 3079 q (T-H) 17479 d.natDegree h):ℤ)<=
   JrJ 1048575 (weight f-f.WF) 3079 q (T-H) 17479 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 3079 q (T-H) 17479 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:JrJ 1048575 (weight f) 3080 q T 17483 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:JrJ 1048575 (weight f-f.WF) 3079 q (T-H) 17479 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub am,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq aA smallH ak _ _ _ _ _ _ _ pass
 have aB:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (YMB (primaryDepth f i) 3080 q T):ℤ) -
    Fintype.card (YMB (primaryDepth f i-f.k i) 3079 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(3080+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(3079+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 3080 q T r1
  have b:=udb (primaryDepth f i-f.k i) 3079 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:JrJ 1048575 (weight f-f.WF) 3079 q (T-H) 17479 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*((feeRows 7461 3080 1500 17483)*((T:ℤ)+3080*H+1)-280432279750*q)+
    ((udc f).card:ℤ)*(0*((T:ℤ)+1)+0*H)) <
   JrJ 1048575 (weight f) 3080 q T 17483 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← al,← aB] at pos
  have aq:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[aq] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.YMH 7461 3080 1500 17483 q (T+3080*H)):ℤ) =
   (feeRows 7461 3080 1500 17483:ℤ)*((T:ℤ)+3080*H+1)-280432279750*q:=by
  have hc:q*(17483+4*3080)<=T+3080*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 7461 3080 1500 17483 q (T+3080*H) (by decide) (by decide) hc
  have tm:ubo.usd 7461 3080 1500 17483=1682593678500:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.YMH 7461 3080 1500 17483 q (T+3080*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=tail_debt f T H hT
 have num_surp:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 3080 q T)) +
    (regular f).card*Fintype.card (ubo.YMH 7461 3080 1500 17483 q (T+3080*H)) +
    Fintype.card (ud2 ↥(udc f) 3080 20563 T H (fun _=> 0)) +
    Fintype.card (yR4 wY (weight f-f.WF) 3079 q (T-H) 17479 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 3080 q T 17483 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 3079 q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 3080 20563 T H (fun _=> 0) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,aw,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)->I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r<=5/\∃ L:YN4 K,L≠0/\Bounds L 0 1 H/\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:YN4 K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 3080 q T)) +
    (∑ j,Fintype.card (ubo.YMH (primaryDepth f (r j)) 3080 1500 17483 q (T+3080*H))) +
    Fintype.card (ud2 ↥(udc f) 3080 20563 T H (fun _=> 0)) +
    Fintype.card (yR4 wY (weight f-wdeg wY f.F) 3079 q (T-mixed q f.F) 17479 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 3080 q T 17483 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 3079 q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 3080 20563 T H (fun _=> 0) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.YMH (primaryDepth f (r j)) 3080 1500 17483 q (T+3080*H))) =
    (regular f).card*Fintype.card (ubo.YMH 7461 3080 1500 17483 q (T+3080*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (yR4 wY (weight f-wdeg wY f.F) 3079 q (T-mixed q f.F) 17479 d.natDegree h) =
    Fintype.card (yR4 wY (weight f-f.WF) 3079 q (T-H) 17479 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(1500:ℕ)=1500:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\1500=missDepth f i)\/(∃ j,e j=i/\0=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈udc f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=K8m
  (J:=17483) (JB:=20563) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1500 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1500) (fun _=> 0) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=>1) (fun _=> by decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=610131519*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge: (udc f).card<=279038/\(three f).card<=93013:=⟨av,n3⟩
 have qw:ubm Q wY<=32063852666:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have ao:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z ao
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:Jsy (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z ao))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(5961:ℤ)*((Az z).card-(A:ℤ))<=247940000:=by
  have ao:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z ao) av wt ordQ (gap z ao)
 let cost:=0x526ec3943d57c000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 5961 29803 (610131519*q) 32063852666 247940000
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.ut2B
