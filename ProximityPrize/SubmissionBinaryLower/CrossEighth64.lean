import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u52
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
set_option maxRecDepth 60000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem uDb1:affineMoments 1048575 1816 11067 1817 = ![1651653,1999601232,0,2096730862043784,2856271616819144754,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbb:affineMoments 1048575 1816 11067 11067 = ![18454278,110233712482,0,115588298813428534,859538024504749071754,0,0,0]:=by
 apply udB 1048575 1816 11067 1817 4625 0 1816 0 1817 0 0 (by decide) _ _ uDb1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbc:affineMoments 1048575 1816 11067 11068 = ![18456094,110253810154,0,115609372728197914,859771249519501800214,0,0,0]:=by
 rw[show (11068:ℕ)=11067+1 by decide,momentsNext,uDbb]
 decide +kernel
theorem ufc:affineMoments 1048575 1816 11067 12884 = ![20105022,129501471574,998975244,135791987305371946,1095676323429423474364,12544078384336662006,11962978084368,907319059020]:=by
 apply udB 1048575 1816 11067 11068 908 1 1816 2 1814 2 (-2) (by decide) _ _ uDbc
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeh:affineMoments 1048575 1815 11063 1816 = ![1649836,1996301560,0,2093270910126220,2849988344136848530,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeM:affineMoments 1048575 1815 11063 11064 = ![18439580,110113860360,0,115462624896339820,858367178556302656450,0,0,0]:=by
 apply udB 1048575 1815 11063 1816 4624 0 1815 0 1816 0 0 (by decide) _ _ uBeh
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeQ:affineMoments 1048575 1815 11063 12878 = ![20086692,129333186732,997326316,135615528053854200,1093837413101432058180,12518666913547815790,11938743791368,905322757460]:=by
 apply udB 1048575 1815 11063 11064 907 1 1814 2 1814 2 (-2) (by decide) _ _ uBeM
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1815 11063 12879 = ![20086692,129333186732,997326316,135615528053854200,1093837413101432058180,12518666913547815790,11938743791368,905322757460]:=by
 rw[show (12879:ℕ)=12878+1 by decide,momentsNext,uBeQ]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1572,10973028709,115,84,427921,16157756038,(if q=1 then 27128687595 else 46179583354),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 3712 18331 19717157399 510458303 q (367338888*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4P:rankKerD 3712 1816=19910154172∧localMoment 3712 1816=62398331069738:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4N:rankKerD 3711 1815=19889634236∧localMoment 3711 1815=62313210019630:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4O:rankKerD 3712 1815=19901464488∧localMoment 3712 1815=62363229535042:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4h:rankKerD 4320 1816=27778956140∧localMoment 4320 1816=98092502286730:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4g:rankKerD 4318 1815=27738414351∧localMoment 4318 1815=97902283321308:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4t:rankKerD 4502 1816=30395596257∧localMoment 4502 1816=110959660392168:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4s:rankKerD 4500 1815=30352457510∧localMoment 4500 1815=110750700519470:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4x:rankKerD 4626 1816=32247287327∧localMoment 4626 1816=120344233659316:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4w:rankKerD 4623 1815=32187199556∧localMoment 4623 1815=120044268891918:=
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
private theorem ufr:(∑ i∈Finset.range 608,((1816:ℤ)+2*i+1))=1473792:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 608,((1816:ℤ)+2*i+1)*(2*(i:ℤ)+12883+5*i+1))=22381621520:=by
 decide +kernel
/-- Thin exceptional sites use one fewer column of the residual fibre.
    Keep the old height allowance for both kinds of sites. -/
noncomputable def upz {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈udc f then 1 else 2
private theorem uoc {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):udc f ⊆ excTwo f:=by
 intro i hi
 obtain ⟨k,ex,_⟩:=ukj.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩
theorem uAGX {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {p:K[X]} {a:Finset I}
    (d:NativeAt f z p a):ucl.urW d.D=udc f:=by
 ext i
 rw[ukj,ucl.urW,Finset.mem_filter]
 simp only [Finset.mem_univ,true_and,d.orders,d.slopeFibre i,d.oddStable i 3 (.inl rfl),d.oddStable i 5 (.inr rfl)]
theorem uAmp {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
    ((udc f).card:ℤ)≤(exceptionalCount f:ℤ):=by
 rw[← ud4]
 exact Int.ofNat_le.mpr (Finset.card_le_card (uoc f))
private theorem tail_debt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (ht:H≤T):
  (Fintype.card (ud2 ↥(excTwo f) 1816 12883 T H (fun _=> 608)):ℤ) -
   Fintype.card (ud7 ↥(excTwo f) 1816 12883 T H (fun _=> 608) (fun i=>upz f i)) ≤
   (exceptionalCount f:ℤ)*(2947584*((T:ℤ)+1)+22381621520*H) -
    ((udc f).card:ℤ)*1473792*((T:ℤ)+1):=by
 have single (db:ℕ) (one:ℤ) (hd:db=1∧one=1∨db=2∧one=0):
   (∑ i:Fin 608,(((ugH 1816 12883 T H i.val).card:ℤ)-(ugN 1816 12883 T H db i.val).card)) ≤
    2947584*((T:ℤ)+1)+22381621520*H-1473792*(one*((T:ℤ)+1)):=by
  have hsum:(∑ i∈Finset.range 608,((1816:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12883+5*(i:ℤ)+1)*H)) =
    2947584*((T:ℤ)+1)+22381621520*H:=by
   have hsplit:(∑ i∈Finset.range 608,((1816:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12883+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 608,((1816:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 608,((1816:ℤ)+2*i+1)*(2*(i:ℤ)+12883+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← ufr,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db≤12883+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((1816:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  have nt:0≤((1816:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> nlinarith only[nn,nt]
 have point (i:↥(excTwo f)):
    (∑ j:Fin 608,(((ugH 1816 12883 T H j.val).card:ℤ)-(ugN 1816 12883 T H (upz f i) j.val).card)) ≤
    2947584*((T:ℤ)+1)+22381621520*H-1473792*((if i.val∈udc f then (1:ℤ) else 0)*((T:ℤ)+1)):=by
  apply single
  unfold upz
  split <;> simp
 have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _ => point i
 have cnt:(∑ i:↥(excTwo f),if i.val∈udc f then (1:ℤ) else 0)=((udc f).card:ℤ):=by
  have eq:(excTwo f).filter (·∈udc f)=udc f:=
   (Finset.filter_mem_eq_inter).trans (Finset.inter_eq_right.mpr (uoc f))
  rw[←Finset.attach_eq_univ]
  simpa only[←Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one] using
   (Finset.sum_attach (excTwo f) (fun i=>if i∈udc f then (1:ℤ) else 0))
 rw[Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,cnt,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,ud4,nsmul_eq_mul] at all
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,
   Nat.cast_sum]
 simp only[Finset.sum_sub_distrib] at all
 linarith only[all]
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(3712*A+790*(regular f).card+914*(three f).card+608*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 3712+(if i∈regular f then 790 else 0)+(if i∈three f then 914 else 0)+(if i∈excTwo f then 608 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 790 else 0)+(if i∈excTwo f then 608 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (14275630079:ℤ)-1580*(n₀+n₁)+248*n₃-364*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 1816:ℤ)*(T+1)-q*(localMoment m 1816) -
  ((rankKerD (m-k) 1815:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 1815))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=367262616*q
 (W+1)*((T+1)*20105022-q*129501471574-h*998975244) -
  (T+1)*135791987305371946+q*1095676323429423474364+h*12544078384336662006 -
  tau*((T+1)*998975244-q*11962978084368-h*907319059020)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=367262616*q
 (W-WF+2)*((T-H+1)*20086692-q*129333186732-h*997326316) -
  (T-H+1)*135615528053854200+q*1093837413101432058180+h*12518666913547815790 -
  tau*((T-H+1)*997326316-q*11938743791368-h*905322757460)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=367262616*q
 n₀*localCost q T H 3712 0 +
 n₁*localCost q T H 3712 1 +
 nₑ*localCost q T H 4320 2 +
 nᵣ*localCost q T H 4502 2 +
 n₃*localCost q T H 4626 3 +
 nᵣ*(feeRows 4502 1816 790 11067)*((T:ℤ)+1816*H+1) +
 nₑ*(2947584*((T:ℤ)+1)+22381621520*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*(groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E-N*1473792*((367262616:ℤ)*q+1))
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*(11067+1816)+1816*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(11067+1816-5)+1815*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau N:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (small:0≤N) (sub:N≤E)
  (row:292968*1000000≤1000000*t+2355321*n₀+1177491*n₁-1093916*n₃-82106*tau+146691*N):
  udx q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,small,sub,row]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,small,sub,row]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    uA4P.1,uA4P.2,
    uA4N.1,uA4N.2,
    uA4O.1,uA4O.2,
    uA4h.1,uA4h.2,
    uA4g.1,uA4g.2,
    uA4t.1,uA4t.2,
    uA4s.1,uA4s.2,
    uA4x.1,uA4x.2,
    uA4w.1,uA4w.2] <;>
   linarith only[small,sub,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugr (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau N:ℤ) (pass:udx q t n₀ n₁ n₃ E tau N):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau N:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=by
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
  ((2*(3712*1476580+790*nr+914*n₃+608*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(3712*1476580+790*nr+914*n₃+608*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*3712 else 0) +
    (if i∈regular f then 2*790 else 0) +
    (if i∈three f then 2*914 else 0) +
    (if i∈excTwo f then 2*608 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476580:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476580≤a)=>
  (by omega:2*(3712*1476580+790*r+914*t+608*e)-1 <
   a*(2*3712)+r*(2*790)+t*(2*914)+e*(2*608)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (3712+r+t+e) k 1816≤l+2*r):
  (2*3712:ℤ)+2*(t:ℤ)+2*(e:ℤ)+1816*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf≤5673535) (h2:ne+3*nt≤292844)
  (h3:w+2*790*nr≤2*(3712*1476580+790*nr+914*nt+608*ne)-1+1816*(wf-1048574)):
  w≤19717157399:=by
 have up : wf-1048574≤4624961 := Nat.sub_le_sub_right h1 1048574
 have aux:∀ (y v z:ℕ),0<z→y≤z-1+v→y+1≤z+v:=by intros;omega
 have step:=aux _ _ (2*(3712*1476580+790*nr+914*nt+608*ne)) (Nat.mul_pos (by decide) (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _) _)) h3
 linarith only[step,h2,up,Nat.zero_le nt]
private theorem ufw {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5673535) (charge:(excTwo f).card+3*(three f).card≤292844)
  (wt:ubm Q wY+2*790*(regular f).card≤weight f+1816*(f.WF-(wY-1))):
  ubm Q wY≤19717157399:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476580:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤292844)
  (wt:ubm Q wY+2*790*(regular f).card≤weight f+1816*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 1816≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 1580 else 0))
  (gapHi:G_val f.WF f.k Az<85001):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3712:ℤ)*((Az.card:ℤ)-(A:ℤ))≤510458303:=by
 classical
 have site (i:I):
   (7424:ℤ)+(if i∈three f then (1828:ℤ) else 0)+(if i∈excTwo f then (1216:ℤ) else 0)+1816*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 790 else 0) (if i∈three f then 914 else 0)
   (if i∈excTwo f then 608 else 0)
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
 have wI:(ubm Q wY:ℤ)+1580*((regular f).card:ℤ) ≤
   2*(3712*1476580+790*((regular f).card:ℤ)+914*((three f).card:ℤ)+608*((excTwo f).card:ℤ))-1+1816*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(3712*1476580+790*(regular f).card+914*(three f).card+608*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(3712*1476580+790*r+914*t+608*e))) _ _ _
  have hW:(weight f:ℤ)=2*(3712*1476580+790*((regular f).card:ℤ)+914*((three f).card:ℤ)+608*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476580:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤85000:=by omega
 have hEC:((excTwo f).card:ℤ)≤292844:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(3712:ℤ)*((Az.card:ℤ)-(1476580:ℕ))≤(510458303:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 3712 0 +
   (count f.k 1:ℤ)*localCost q T H 3712 1 +
   (exceptionalCount f:ℤ)*localCost q T H 4320 2 +
   ((regular f).card:ℤ)*localCost q T H 4502 2 +
   (count f.k 3:ℤ)*localCost q T H 4626 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 3712 0 else 0) +
   (if i∈s1 then localCost q T H 3712 1 else 0) +
   (if i∈s2e then localCost q T H 4320 2 else 0) +
   (if i∈s2r then localCost q T H 4502 2 else 0) +
   (if i∈s3 then localCost q T H 4626 3 else 0):=by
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=4502∧missDepth f i=790:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=608:=by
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
  primaryDepth f i≤6024:=by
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
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤367262616*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf≤5673535):
  wf≤2*(3712*1476580+790*r+914*t+608*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(11067+1816)+h*1816≤367262616*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(11067+1816-5)+h*1815≤367262616*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤6024):
  q*(1816+2*pd)≤367262616*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤6024):
  q*(1815+2*(pd-k))≤367262616*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤367262616*q+1816*H):d≤367338888*q:=by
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=367262616*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤292844:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  omega
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476580:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(11067+1816)+1816*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1476580:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(11067+1816-5)+1815*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(11067+1816)+h*1816≤T+1:=ugw hq height hseed
 have cr:q*(11067+1816-5)+h*1815≤T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 1816 q T 11067 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 1816 q T 11067 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 1816 q T 11067 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 1815 q (T-H) 11063 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 1815 q (T-H) 11063 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 1815 q (T-H) 11063 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 1816 q T 11067 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 1815 q (T-H) 11063 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 1816 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 1815 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(1816+2*primaryDepth f i)≤T+1:=ugp hq hd
  have r2:q*(1815+2*(primaryDepth f i-f.k i))≤T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 1816 q T r1
  have b:=udb (primaryDepth f i-f.k i) 1815 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 1815 q (T-H) 11063 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 4502 1816 790 11067)*((T:ℤ)+1816*H+1) +
    (exceptionalCount f:ℤ)*(2947584*((T:ℤ)+1)+22381621520*H)-
    ((udc f).card:ℤ)*1473792*((T:ℤ)+1)) <
   rectangleDimension 1048575 (weight f) 1816 q T 11067 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 4502 1816 790 11067 (T+1816*H)):ℤ) =
   (feeRows 4502 1816 790 11067:ℤ)*((T:ℤ)+1816*H+1):=by
  rw[ubo.card_tests 4502 1816 790 11067 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=tail_debt f T H hT
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1816 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 4502 1816 790 11067 (T+1816*H)) +
    Fintype.card (ud2 ↥(excTwo f) 1816 12883 T H (fun _=> 608)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 1815 q (T-H) 11063 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1816 q T 11067 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1815 q (T-H))) +
    Fintype.card (ud7 ↥(excTwo f) 1816 12883 T H (fun _=> 608) (fun i=>upz f i)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(excTwo f)→I:=Subtype.val
 have emem (i:↥(excTwo f)):e i∈excTwo f:=i.property
 have eonto (i:I) (hi:i∈excTwo f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(excTwo f)):∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 (upz f (e i)) H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Fibre K)^r*L:=by
  unfold upz
  split
  ·rename_i hi
   exact uxN f le_rfl _ hi
  exact ⟨3,by decide,exc_tail f le_rfl (e i) (emem i)⟩
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1816 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 1816 790 11067 (T+1816*H))) +
    Fintype.card (ud2 ↥(excTwo f) 1816 12883 T H (fun _=> 608)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1815 q (T-mixed q f.F) 11063 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1816 q T 11067 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1815 q (T-H))) +
    Fintype.card (ud7 ↥(excTwo f) 1816 12883 T H (fun _=> 608) (fun i=>upz f i)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 1816 790 11067 (T+1816*H))) =
    (regular f).card*Fintype.card (ubo.Tests 4502 1816 790 11067 (T+1816*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1815 q (T-mixed q f.F) 11063 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 1815 q (T-H) 11063 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(790:ℕ)=790:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧790=missDepth f i)∨(∃ j,e j=i∧608=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uti
  (J:=11067) (JB:=12883) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 790 f.k (primaryDepth f) (missDepth f)
  (fun _=> 790) (fun _=> 608) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun i=>upz f (e i)) (fun i=> by unfold upz;split <;> decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤367338888*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤292844:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY≤19717157399:=ufw hi hcharge wt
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
    2*(3712:ℤ)*((Az z).card-(A:ℤ))≤510458303:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 3712 18331 (367338888*q) 19717157399 510458303
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end ProximityPrize.SubmissionBinaryLower.u52

namespace ProximityPrize.SubmissionBinaryLower.uAC4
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
set_option maxRecDepth 60000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem uDbv:affineMoments 1048575 1656 11347 1657 = ![1373653,1516512912,0,1590176768443944,1975397090599489434,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbd:affineMoments 1048575 1656 11347 11347 = ![17425138,105875245062,0,111018121046012274,845119751329451120394,0,0,0]:=by
 apply udB 1048575 1656 11347 1657 4845 0 1656 0 1657 0 0 (by decide) _ _ uDbv
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbe:affineMoments 1048575 1656 11347 11348 = ![17426794,105894035694,0,111037824431591334,845343325645616714214,0,0,0]:=by
 rw[show (11348:ℕ)=11347+1 by decide,momentsNext,uDbd]
 decide +kernel
theorem ufc:affineMoments 1048575 1656 11347 13004 = ![18797962,122210249034,757570044,128146596320812086,1049148200427313686564,9671640154709099406,9223604506608,627457217340]:=by
 apply udB 1048575 1656 11347 11348 828 1 1656 2 1654 2 (-2) (by decide) _ _ uDbe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBea:affineMoments 1048575 1655 11343 1656 = ![1371996,1513768920,0,1587299488404540,1970632314854236410,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeN:affineMoments 1048575 1655 11343 11344 = ![17410480,105755898100,0,110892976825485940,843940471520197161550,0,0,0]:=by
 apply udB 1048575 1655 11343 1656 4844 0 1655 0 1656 0 0 (by decide) _ _ uBea
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeP:affineMoments 1048575 1655 11343 12998 = ![18779992,122046471592,756198876,127974863413831600,1047350877819196051960,9650566727394069030,9203507298888,625943448420]:=by
 apply udB 1048575 1655 11343 11344 827 1 1654 2 1654 2 (-2) (by decide) _ _ uBeN
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1655 11343 12999 = ![18779992,122046471592,756198876,127974863413831600,1047350877819196051960,9650566727394069030,9203507298888,625943448420]:=by
 rw[show (12999:ℕ)=12998+1 by decide,momentsNext,uBeP]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1716,10889304010,113,78,427927,17635103009,(if q=1 then 28522309867 else 48228153476),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 3776 17971 19226491743 557184167 q (336563941*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4S:rankKerD 3776 1656=19201151052∧localMoment 3776 1656=59774209825906:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4Q:rankKerD 3775 1655=19180639820∧localMoment 3775 1655=59690357790790:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4R:rankKerD 3776 1655=19191771816∧localMoment 3776 1655=59737555479530:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4n:rankKerD 4487 1656=27958765572∧localMoment 4487 1656=100081867775398:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4m:rankKerD 4485 1655=27917719125∧localMoment 4485 1655=99887614647670:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4r:rankKerD 4525 1656=28473971035∧localMoment 4525 1656=102638091326710:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4q:rankKerD 4523 1655=28432393386∧localMoment 4523 1655=102440027779838:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA47:rankKerD 4843 1656=32972956330∧localMoment 4843 1656=125761789652382:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA46:rankKerD 4840 1655=32912161940∧localMoment 4840 1655=125452464028610:=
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
private theorem ufr:(∑ i∈Finset.range 711,((1656:ℤ)+2*i+1))=1682937:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 711,((1656:ℤ)+2*i+1)*(2*(i:ℤ)+13003+5*i+1))=26486340033:=by
 decide +kernel
/-- Thin exceptional sites use one fewer column of the residual fibre.
    Keep the old height allowance for both kinds of sites. -/
noncomputable def upz {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈udc f then 1 else 2
private theorem uoc {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):udc f ⊆ excTwo f:=by
 intro i hi
 obtain ⟨k,ex,_⟩:=ukj.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩
theorem uAGX {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {p:K[X]} {a:Finset I}
    (d:NativeAt f z p a):ucl.urW d.D=udc f:=by
 ext i
 rw[ukj,ucl.urW,Finset.mem_filter]
 simp only [Finset.mem_univ,true_and,d.orders,d.slopeFibre i,d.oddStable i 3 (.inl rfl),d.oddStable i 5 (.inr rfl)]
theorem uAmp {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
    ((udc f).card:ℤ)≤(exceptionalCount f:ℤ):=by
 rw[← ud4]
 exact Int.ofNat_le.mpr (Finset.card_le_card (uoc f))
private theorem tail_debt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (ht:H≤T):
  (Fintype.card (ud2 ↥(excTwo f) 1656 13003 T H (fun _=> 711)):ℤ) -
   Fintype.card (ud7 ↥(excTwo f) 1656 13003 T H (fun _=> 711) (fun i=>upz f i)) ≤
   (exceptionalCount f:ℤ)*(3365874*((T:ℤ)+1)+26486340033*H) -
    ((udc f).card:ℤ)*1682937*((T:ℤ)+1):=by
 have single (db:ℕ) (one:ℤ) (hd:db=1∧one=1∨db=2∧one=0):
   (∑ i:Fin 711,(((ugH 1656 13003 T H i.val).card:ℤ)-(ugN 1656 13003 T H db i.val).card)) ≤
    3365874*((T:ℤ)+1)+26486340033*H-1682937*(one*((T:ℤ)+1)):=by
  have hsum:(∑ i∈Finset.range 711,((1656:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(13003+5*(i:ℤ)+1)*H)) =
    3365874*((T:ℤ)+1)+26486340033*H:=by
   have hsplit:(∑ i∈Finset.range 711,((1656:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(13003+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 711,((1656:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 711,((1656:ℤ)+2*i+1)*(2*(i:ℤ)+13003+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← ufr,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db≤13003+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((1656:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  have nt:0≤((1656:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> nlinarith only[nn,nt]
 have point (i:↥(excTwo f)):
    (∑ j:Fin 711,(((ugH 1656 13003 T H j.val).card:ℤ)-(ugN 1656 13003 T H (upz f i) j.val).card)) ≤
    3365874*((T:ℤ)+1)+26486340033*H-1682937*((if i.val∈udc f then (1:ℤ) else 0)*((T:ℤ)+1)):=by
  apply single
  unfold upz
  split <;> simp
 have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _ => point i
 have cnt:(∑ i:↥(excTwo f),if i.val∈udc f then (1:ℤ) else 0)=((udc f).card:ℤ):=by
  have eq:(excTwo f).filter (·∈udc f)=udc f:=
   (Finset.filter_mem_eq_inter).trans (Finset.inter_eq_right.mpr (uoc f))
  rw[←Finset.attach_eq_univ]
  simpa only[←Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one] using
   (Finset.sum_attach (excTwo f) (fun i=>if i∈udc f then (1:ℤ) else 0))
 rw[Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,cnt,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,ud4,nsmul_eq_mul] at all
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,
   Nat.cast_sum]
 simp only[Finset.sum_sub_distrib] at all
 linarith only[all]
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(3776*A+749*(regular f).card+1067*(three f).card+711*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 3776+(if i∈regular f then 749 else 0)+(if i∈three f then 1067 else 0)+(if i∈excTwo f then 711 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 749 else 0)+(if i∈excTwo f then 711 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (14292665855:ℤ)-1498*(n₀+n₁)+636*n₃-76*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 1656:ℤ)*(T+1)-q*(localMoment m 1656) -
  ((rankKerD (m-k) 1655:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 1655))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=336494389*q
 (W+1)*((T+1)*18797962-q*122210249034-h*757570044) -
  (T+1)*128146596320812086+q*1049148200427313686564+h*9671640154709099406 -
  tau*((T+1)*757570044-q*9223604506608-h*627457217340)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=336494389*q
 (W-WF+2)*((T-H+1)*18779992-q*122046471592-h*756198876) -
  (T-H+1)*127974863413831600+q*1047350877819196051960+h*9650566727394069030 -
  tau*((T-H+1)*756198876-q*9203507298888-h*625943448420)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=336494389*q
 n₀*localCost q T H 3776 0 +
 n₁*localCost q T H 3776 1 +
 nₑ*localCost q T H 4487 2 +
 nᵣ*localCost q T H 4525 2 +
 n₃*localCost q T H 4843 3 +
 nᵣ*(feeRows 4525 1656 749 11347)*((T:ℤ)+1656*H+1) +
 nₑ*(3365874*((T:ℤ)+1)+26486340033*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*(groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E-N*1682937*((336494389:ℤ)*q+1))
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*(11347+1656)+1656*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(11347+1656-5)+1655*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau N:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (small:0≤N) (sub:N≤E)
  (row:297944*1000000≤1000000*t+2370798*n₀+1185232*n₁-1062815*n₃-72994*tau+179412*N):
  udx q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,small,sub,row]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,small,sub,row]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    uA4S.1,uA4S.2,
    uA4Q.1,uA4Q.2,
    uA4R.1,uA4R.2,
    uA4n.1,uA4n.2,
    uA4m.1,uA4m.2,
    uA4r.1,uA4r.2,
    uA4q.1,uA4q.2,
    uA47.1,uA47.2,
    uA46.1,uA46.2] <;>
   linarith only[small,sub,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugr (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau N:ℤ) (pass:udx q t n₀ n₁ n₃ E tau N):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau N:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=by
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
  ((2*(3776*1476580+749*nr+1067*n₃+711*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(3776*1476580+749*nr+1067*n₃+711*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*3776 else 0) +
    (if i∈regular f then 2*749 else 0) +
    (if i∈three f then 2*1067 else 0) +
    (if i∈excTwo f then 2*711 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476580:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476580≤a)=>
  (by omega:2*(3776*1476580+749*r+1067*t+711*e)-1 <
   a*(2*3776)+r*(2*749)+t*(2*1067)+e*(2*711)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (3776+r+t+e) k 1656≤l+2*r):
  (2*3776:ℤ)+2*(t:ℤ)+2*(e:ℤ)+1656*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf≤5673535) (h2:ne+3*nt≤292844)
  (h3:w+2*749*nr≤2*(3776*1476580+749*nr+1067*nt+711*ne)-1+1656*(wf-1048574)):
  w≤19226491743:=by
 have up : wf-1048574≤4624961 := Nat.sub_le_sub_right h1 1048574
 have aux:∀ (y v z:ℕ),0<z→y≤z-1+v→y+1≤z+v:=by intros;omega
 have step:=aux _ _ (2*(3776*1476580+749*nr+1067*nt+711*ne)) (Nat.mul_pos (by decide) (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _) _)) h3
 linarith only[step,h2,up,Nat.zero_le nt]
private theorem ufw {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5673535) (charge:(excTwo f).card+3*(three f).card≤292844)
  (wt:ubm Q wY+2*749*(regular f).card≤weight f+1656*(f.WF-(wY-1))):
  ubm Q wY≤19226491743:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476580:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤292844)
  (wt:ubm Q wY+2*749*(regular f).card≤weight f+1656*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 1656≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 1498 else 0))
  (gapHi:G_val f.WF f.k Az<85001):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3776:ℤ)*((Az.card:ℤ)-(A:ℤ))≤557184167:=by
 classical
 have site (i:I):
   (7552:ℤ)+(if i∈three f then (2134:ℤ) else 0)+(if i∈excTwo f then (1422:ℤ) else 0)+1656*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 749 else 0) (if i∈three f then 1067 else 0)
   (if i∈excTwo f then 711 else 0)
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
 have wI:(ubm Q wY:ℤ)+1498*((regular f).card:ℤ) ≤
   2*(3776*1476580+749*((regular f).card:ℤ)+1067*((three f).card:ℤ)+711*((excTwo f).card:ℤ))-1+1656*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(3776*1476580+749*(regular f).card+1067*(three f).card+711*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(3776*1476580+749*r+1067*t+711*e))) _ _ _
  have hW:(weight f:ℤ)=2*(3776*1476580+749*((regular f).card:ℤ)+1067*((three f).card:ℤ)+711*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476580:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤85000:=by omega
 have hEC:((excTwo f).card:ℤ)≤292844:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(3776:ℤ)*((Az.card:ℤ)-(1476580:ℕ))≤(557184167:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 3776 0 +
   (count f.k 1:ℤ)*localCost q T H 3776 1 +
   (exceptionalCount f:ℤ)*localCost q T H 4487 2 +
   ((regular f).card:ℤ)*localCost q T H 4525 2 +
   (count f.k 3:ℤ)*localCost q T H 4843 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 3776 0 else 0) +
   (if i∈s1 then localCost q T H 3776 1 else 0) +
   (if i∈s2e then localCost q T H 4487 2 else 0) +
   (if i∈s2r then localCost q T H 4525 2 else 0) +
   (if i∈s3 then localCost q T H 4843 3 else 0):=by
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
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=4525∧missDepth f i=749:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=711:=by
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
  primaryDepth f i≤6303:=by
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
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤336494389*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf≤5673535):
  wf≤2*(3776*1476580+749*r+1067*t+711*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(11347+1656)+h*1656≤336494389*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(11347+1656-5)+h*1655≤336494389*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤6303):
  q*(1656+2*pd)≤336494389*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤6303):
  q*(1655+2*(pd-k))≤336494389*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤336494389*q+1656*H):d≤336563941*q:=by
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=336494389*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤292844:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  omega
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476580:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(11347+1656)+1656*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1476580:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(11347+1656-5)+1655*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(11347+1656)+h*1656≤T+1:=ugw hq height hseed
 have cr:q*(11347+1656-5)+h*1655≤T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 1656 q T 11347 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 1656 q T 11347 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 1656 q T 11347 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 1655 q (T-H) 11343 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 1655 q (T-H) 11343 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 1655 q (T-H) 11343 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 1656 q T 11347 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 1655 q (T-H) 11343 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 1656 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 1655 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(1656+2*primaryDepth f i)≤T+1:=ugp hq hd
  have r2:q*(1655+2*(primaryDepth f i-f.k i))≤T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 1656 q T r1
  have b:=udb (primaryDepth f i-f.k i) 1655 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 1655 q (T-H) 11343 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 4525 1656 749 11347)*((T:ℤ)+1656*H+1) +
    (exceptionalCount f:ℤ)*(3365874*((T:ℤ)+1)+26486340033*H)-
    ((udc f).card:ℤ)*1682937*((T:ℤ)+1)) <
   rectangleDimension 1048575 (weight f) 1656 q T 11347 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 4525 1656 749 11347 (T+1656*H)):ℤ) =
   (feeRows 4525 1656 749 11347:ℤ)*((T:ℤ)+1656*H+1):=by
  rw[ubo.card_tests 4525 1656 749 11347 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=tail_debt f T H hT
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1656 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 4525 1656 749 11347 (T+1656*H)) +
    Fintype.card (ud2 ↥(excTwo f) 1656 13003 T H (fun _=> 711)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 1655 q (T-H) 11343 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1656 q T 11347 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1655 q (T-H))) +
    Fintype.card (ud7 ↥(excTwo f) 1656 13003 T H (fun _=> 711) (fun i=>upz f i)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(excTwo f)→I:=Subtype.val
 have emem (i:↥(excTwo f)):e i∈excTwo f:=i.property
 have eonto (i:I) (hi:i∈excTwo f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(excTwo f)):∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 (upz f (e i)) H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Fibre K)^r*L:=by
  unfold upz
  split
  ·rename_i hi
   exact uxN f le_rfl _ hi
  exact ⟨3,by decide,exc_tail f le_rfl (e i) (emem i)⟩
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1656 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 1656 749 11347 (T+1656*H))) +
    Fintype.card (ud2 ↥(excTwo f) 1656 13003 T H (fun _=> 711)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1655 q (T-mixed q f.F) 11343 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1656 q T 11347 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1655 q (T-H))) +
    Fintype.card (ud7 ↥(excTwo f) 1656 13003 T H (fun _=> 711) (fun i=>upz f i)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 1656 749 11347 (T+1656*H))) =
    (regular f).card*Fintype.card (ubo.Tests 4525 1656 749 11347 (T+1656*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1655 q (T-mixed q f.F) 11343 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 1655 q (T-H) 11343 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(749:ℕ)=749:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧749=missDepth f i)∨(∃ j,e j=i∧711=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uti
  (J:=11347) (JB:=13003) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 749 f.k (primaryDepth f) (missDepth f)
  (fun _=> 749) (fun _=> 711) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun i=>upz f (e i)) (fun i=> by unfold upz;split <;> decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤336563941*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤292844:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY≤19226491743:=ufw hi hcharge wt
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
    2*(3776:ℤ)*((Az z).card-(A:ℤ))≤557184167:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 3776 17971 (336563941*q) 19226491743 557184167
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end ProximityPrize.SubmissionBinaryLower.uAC4
