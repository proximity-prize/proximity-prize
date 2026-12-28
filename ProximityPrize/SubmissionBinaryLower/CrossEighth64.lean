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
private theorem uDb1:affineMoments 1048575 1832 11157 1833 = ![1680861,2052891568,0,2152609749469816,2958223948208894638,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbb:affineMoments 1048575 1832 11157 11157 = ![18767091,113019414634,0,118509316026684478,888435175159008411130,0,0,0]:=by
 apply udB 1048575 1832 11157 1833 4662 0 1832 0 1833 0 0 (by decide) _ _ uDb1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbc:affineMoments 1048575 1832 11157 11158 = ![18768923,113039854258,0,118530748503743082,888674297305551255958,0,0,0]:=by
 rw[show (11158:ℕ)=11157+1 by decide,momentsNext,uDbb]
 decide +kernel
theorem ufc:affineMoments 1048575 1832 11157 12990 = ![20447035,132788155654,1025605812,139238321590519354,1132692558830280008904,12983868595565886242,12382395159736,939711115252]:=by
 apply udB 1048575 1832 11157 11158 916 1 1832 2 1830 2 (-2) (by decide) _ _ uDbc
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeh:affineMoments 1048575 1831 11153 1832 = ![1679028,2049533512,0,2149088577578644,2951773161304267534,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeM:affineMoments 1048575 1831 11153 11154 = ![18752271,112897566020,0,118381548638367923,887235049309612911446,0,0,0]:=by
 apply udB 1048575 1831 11153 1832 4661 0 1831 0 1832 0 0 (by decide) _ _ uBeh
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeQ:affineMoments 1048575 1831 11153 12984 = ![20428551,132617044560,1023927700,139058898802269303,1130807328386167902756,12957792698562900170,12357527219840,937661581740]:=by
 apply udB 1048575 1831 11153 11154 915 1 1830 2 1830 2 (-2) (by decide) _ _ uBeM
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1831 11153 12985 = ![20428551,132617044560,1023927700,139058898802269303,1130807328386167902756,12957792698562900170,12357527219840,937661581740]:=by
 rw[show (12985:ℕ)=12984+1 by decide,momentsNext,uBeQ]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1854,11446746841,111,73,428332,19028504746,(if q=1 then 30473154435 else 51433142939),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 3744 18485 19852935491 485324820 q (311913923*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4P:rankKerD 3744 1832=20432481524/\localMoment 3744 1832=64590200758902:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4N:rankKerD 3743 1831=20411604980/\localMoment 3743 1831=64502848845682:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4O:rankKerD 3744 1831=20423642056/\localMoment 3744 1831=64554183042974:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4h:rankKerD 4357 1832=28504396255/\localMoment 4357 1832=101521274969346:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4g:rankKerD 4355 1831=28463151950/\localMoment 4355 1831=101326091038810:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4t:rankKerD 4534 1832=31091350729/\localMoment 4534 1832=114343278811172:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4s:rankKerD 4532 1831=31047560102/\localMoment 4532 1831=114129571333738:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4x:rankKerD 4668 1832=33126203642/\localMoment 4668 1832=124740644804594:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4w:rankKerD 4665 1831=33065029255/\localMoment 4665 1831=124432498046810:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i)) =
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
 rw[hsum]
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
private theorem ufr:(∑ i∈Finset.range 613,((1832:ℤ)+2*i+1))=1498785:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 613,((1832:ℤ)+2*i+1)*(2*(i:ℤ)+12989+5*i+1))=22948351368:=by
 decide +kernel
noncomputable def upz {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈udc f then 1 else 2
private theorem uoc {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):udc f ⊆ excTwo f:=by
 intro i hi
 obtain ⟨k,ex,_⟩:=ukj.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩
theorem uAGX {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {p:K[X]} {a:Finset I}
    (d:NativeAt f z p a):ucl.urW d.D=udc f:=by
 ext i
 rw[ukj,ucl.urW,Finset.mem_filter]
 simp only [Finset.mem_univ,true_and,d.orders,d.slopeFibre i,d.oddStable i 3 (.inl rfl),d.oddStable i 5 (.inr rfl)]
theorem uAmp {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
    ((udc f).card:ℤ)<=(exceptionalCount f:ℤ):=by
 rw[← ud4]
 exact Int.ofNat_le.mpr (Finset.card_le_card (uoc f))
private theorem tail_debt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 ↥(excTwo f) 1832 12989 T H (fun _=> 613)):ℤ) -
   Fintype.card (ud7 ↥(excTwo f) 1832 12989 T H (fun _=> 613) (fun i=>upz f i)) <=
   (exceptionalCount f:ℤ)*(2997570*((T:ℤ)+1)+22948351368*H) -
    ((udc f).card:ℤ)*1498785*((T:ℤ)+1):=by
 have single (db:ℕ) (one:ℤ) (hd:db=1/\one=1\/db=2/\one=0):
   (∑ i:Fin 613,(((ugH 1832 12989 T H i.val).card:ℤ)-(ugN 1832 12989 T H db i.val).card)) <=
    2997570*((T:ℤ)+1)+22948351368*H-1498785*(one*((T:ℤ)+1)):=by
  have hsum:(∑ i∈Finset.range 613,((1832:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12989+5*(i:ℤ)+1)*H)) =
    2997570*((T:ℤ)+1)+22948351368*H:=by
   have hsplit:(∑ i∈Finset.range 613,((1832:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12989+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 613,((1832:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 613,((1832:ℤ)+2*i+1)*(2*(i:ℤ)+12989+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← ufr,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db<=12989+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1832:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  have nt:0<=((1832:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> nlinarith only[nn,nt]
 have point (i:↥(excTwo f)):
    (∑ j:Fin 613,(((ugH 1832 12989 T H j.val).card:ℤ)-(ugN 1832 12989 T H (upz f i) j.val).card)) <=
    2997570*((T:ℤ)+1)+22948351368*H-1498785*((if i.val∈udc f then (1:ℤ) else 0)*((T:ℤ)+1)):=by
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
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(3744*A+790*(regular f).card+924*(three f).card+613*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 3744+(if i∈regular f then 790 else 0)+(if i∈three f then 924 else 0)+(if i∈excTwo f then 613 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 790 else 0)+(if i∈excTwo f then 613 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (14373126399:ℤ)-1580*(n₀+n₁)+268*n₃-354*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 1832:ℤ)*(T+1)-q*(localMoment m 1832) -
  ((rankKerD (m-k) 1831:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 1831))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=311836979*q
 (W+1)*((T+1)*20447035-q*132788155654-h*1025605812) -
  (T+1)*139238321590519354+q*1132692558830280008904+h*12983868595565886242 -
  tau*((T+1)*1025605812-q*12382395159736-h*939711115252)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=311836979*q
 (W-WF+2)*((T-H+1)*20428551-q*132617044560-h*1023927700) -
  (T-H+1)*139058898802269303+q*1130807328386167902756+h*12957792698562900170 -
  tau*((T-H+1)*1023927700-q*12357527219840-h*937661581740)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=311836979*q
 n₀*localCost q T H 3744 0 +
 n₁*localCost q T H 3744 1 +
 nₑ*localCost q T H 4357 2 +
 nᵣ*localCost q T H 4534 2 +
 n₃*localCost q T H 4668 3 +
 nᵣ*(feeRows 4534 1832 790 11157)*((T:ℤ)+1832*H+1) +
 nₑ*(2997570*((T:ℤ)+1)+22948351368*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*(groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E-N*1498785*((311836979:ℤ)*q+1))
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*(11157+1832)+1832*tau<=affineWeight n₀ n₁ n₃ E /\
 1048575*(11157+1832-5)+1831*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874) /\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=522962) (ec:E+3*n₃<=275570)
  (tight42:1000*t+1317*(n₀+n₁)<=319855000+1145*n₃) (upper:t<=421126) (ht:tau<=t)
  (small:0<=N) (sub:N<=E)
  (row:290345*1000000<=1000000*t+2355321*n₀+1177491*n₁-1093916*n₃-82106*tau+146691*N):
  udx q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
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
   linarith only[small,sub,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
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
  ((2*(3744*1476980+790*nr+924*n₃+613*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(3744*1476980+790*nr+924*n₃+613*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*3744 else 0) +
    (if i∈regular f then 2*790 else 0) +
    (if i∈three f then 2*924 else 0) +
    (if i∈excTwo f then 2*613 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476980:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476980<=a)=>
  (by omega:2*(3744*1476980+790*r+924*t+613*e)-1 <
   a*(2*3744)+r*(2*790)+t*(2*924)+e*(2*613)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (3744+r+t+e) k 1832<=l+2*r):
  (2*3744:ℤ)+2*(t:ℤ)+2*(e:ℤ)+1832*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5664000) (h2:ne+3*nt<=275570)
  (h3:w+2*790*nr<=2*(3744*1476980+790*nr+924*nt+613*ne)-1+1832*(wf-1048574)):
  w<=19852935491:=by
 have up : wf-1048574<=4615426 := Nat.sub_le_sub_right h1 1048574
 have aux:∀ (y v z:ℕ),0<z->y≤z-1+v->y+1≤z+v:=by intros;omega
 have step:=aux _ _ (2*(3744*1476980+790*nr+924*nt+613*ne)) (Nat.mul_pos (by decide) (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _) _)) h3
 linarith only[step,h2,up,Nat.zero_le nt]
private theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF<=5664000) (charge:(excTwo f).card+3*(three f).card<=275570)
  (wt:ubm Q wY+2*790*(regular f).card<=weight f+1832*(f.WF-(wY-1))):
  ubm Q wY<=19852935491:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476980:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤275570)
  (wt:ubm Q wY+2*790*(regular f).card<=weight f+1832*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 1832≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 1580 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3744:ℤ)*((Az.card:ℤ)-(A:ℤ))<=485324820:=by
 classical
 have site (i:I):
   (7488:ℤ)+(if i∈three f then (1848:ℤ) else 0)+(if i∈excTwo f then (1226:ℤ) else 0)+1832*(2*(f.k i:ℤ)-1) <=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 790 else 0) (if i∈three f then 924 else 0)
   (if i∈excTwo f then 613 else 0)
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
 have wI:(ubm Q wY:ℤ)+1580*((regular f).card:ℤ) <=
   2*(3744*1476980+790*((regular f).card:ℤ)+924*((three f).card:ℤ)+613*((excTwo f).card:ℤ))-1+1832*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(3744*1476980+790*(regular f).card+924*(three f).card+613*(excTwo f).card):=
   (fun r t e=> (by omega:1<=2*(3744*1476980+790*r+924*t+613*e))) _ _ _
  have hW:(weight f:ℤ)=2*(3744*1476980+790*((regular f).card:ℤ)+924*((three f).card:ℤ)+613*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476980:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=80500:=by omega
 have hEC:((excTwo f).card:ℤ)<=275570:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(3744:ℤ)*((Az.card:ℤ)-(1476980:ℕ))<=(485324820:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 3744 0 +
   (count f.k 1:ℤ)*localCost q T H 3744 1 +
   (exceptionalCount f:ℤ)*localCost q T H 4357 2 +
   ((regular f).card:ℤ)*localCost q T H 4534 2 +
   (count f.k 3:ℤ)*localCost q T H 4668 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 3744 0 else 0) +
   (if i∈s1 then localCost q T H 3744 1 else 0) +
   (if i∈s2e then localCost q T H 4357 2 else 0) +
   (if i∈s2r then localCost q T H 4534 2 else 0) +
   (if i∈s3 then localCost q T H 4668 3 else 0):=by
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
private theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 /\
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=4534/\missDepth f i=790:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=613:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 2 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i<=6071:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 /\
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
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=311836979*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5664000):
  wf<=2*(3744*1476980+790*r+924*t+613*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(11157+1832)+h*1832<=311836979*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(11157+1832-5)+h*1831<=311836979*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=6071):
  q*(1832+2*pd)<=311836979*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=6071):
  q*(1831+2*(pd-k))<=311836979*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=311836979*q+1832*H):d<=311913923*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.Tests (a j) s v J T)) =
  n*Fintype.card (ubo.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5664000) (n3:(three f).card≤91857)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=311836979*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card<=275570:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  omega
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476980:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(11157+1832)+1832*d.natDegree<=weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476980:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(11157+1832-5)+1831*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(11157+1832)+h*1832<=T+1:=ugw hq height hseed
 have cr:q*(11157+1832-5)+h*1831<=T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 1832 q T 11157 d.natDegree h 1 <=
   2*(Fintype.card (GradedSlots wY (weight f) 1832 q T 11157 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 1832 q T 11157 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 1831 q (T-H) 11153 d.natDegree h):ℤ) <=
   rectangleDimension 1048575 (weight f-f.WF) 1831 q (T-H) 11153 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 1831 q (T-H) 11153 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 1832 q T 11157 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 1831 q (T-H) 11153 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 1832 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 1831 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(1832+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(1831+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 1832 q T r1
  have b:=udb (primaryDepth f i-f.k i) 1831 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 1831 q (T-H) 11153 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 4534 1832 790 11157)*((T:ℤ)+1832*H+1) +
    (exceptionalCount f:ℤ)*(2997570*((T:ℤ)+1)+22948351368*H)-
    ((udc f).card:ℤ)*1498785*((T:ℤ)+1)) <
   rectangleDimension 1048575 (weight f) 1832 q T 11157 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 4534 1832 790 11157 (T+1832*H)):ℤ) =
   (feeRows 4534 1832 790 11157:ℤ)*((T:ℤ)+1832*H+1):=by
  rw[ubo.card_tests 4534 1832 790 11157 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=tail_debt f T H hT
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1832 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 4534 1832 790 11157 (T+1832*H)) +
    Fintype.card (ud2 ↥(excTwo f) 1832 12989 T H (fun _=> 613)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 1831 q (T-H) 11153 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1832 q T 11157 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1831 q (T-H))) +
    Fintype.card (ud7 ↥(excTwo f) 1832 12989 T H (fun _=> 613) (fun i=>upz f i)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(excTwo f)->I:=Subtype.val
 have emem (i:↥(excTwo f)):e i∈excTwo f:=i.property
 have eonto (i:I) (hi:i∈excTwo f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(excTwo f)):∃ r:ℕ,r≤5/\∃ L:Fibre K,L≠0/\Bounds L 0 (upz f (e i)) H /\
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
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1832 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 1832 790 11157 (T+1832*H))) +
    Fintype.card (ud2 ↥(excTwo f) 1832 12989 T H (fun _=> 613)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1831 q (T-mixed q f.F) 11153 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1832 q T 11157 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1831 q (T-H))) +
    Fintype.card (ud7 ↥(excTwo f) 1832 12989 T H (fun _=> 613) (fun i=>upz f i)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 1832 790 11157 (T+1832*H))) =
    (regular f).card*Fintype.card (ubo.Tests 4534 1832 790 11157 (T+1832*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1831 q (T-mixed q f.F) 11153 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 1831 q (T-H) 11153 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(790:ℕ)=790:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\790=missDepth f i)\/(∃ j,e j=i/\613=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uti
  (J:=11157) (JB:=12989) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 790 f.k (primaryDepth f) (missDepth f)
  (fun _=> 790) (fun _=> 613) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun i=>upz f (e i)) (fun i=> by unfold upz;split <;> decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤311913923*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=275570:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=19852935491:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(3744:ℤ)*((Az z).card-(A:ℤ))<=485324820:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 3744 18485 (311913923*q) 19852935491 485324820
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
private theorem uDbv:affineMoments 1048575 1652 11315 1653 = ![1367031,1505556808,0,1578688477170196,1956389695333165393,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbd:affineMoments 1048575 1652 11315 11315 = ![17333486,105024070216,0,110125600489662372,835965236954828494183,0,0,0]:=by
 apply udB 1048575 1652 11315 1653 4831 0 1652 0 1653 0 0 (by decide) _ _ uDbv
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbe:affineMoments 1048575 1652 11315 11316 = ![17335138,105042762596,0,110145200850657146,836187015039484361993,0,0,0]:=by
 rw[show (11316:ℕ)=11315+1 by decide,momentsNext,uDbd]
 decide +kernel
theorem ufc:affineMoments 1048575 1652 11315 12968 = ![18699690,121234763778,752095302,127123726987245918,1037873970891494413920,9574932616508096747,9131376914632,621418572502]:=by
 apply udB 1048575 1652 11315 11316 826 1 1652 2 1650 2 (-2) (by decide) _ _ uDbe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBea:affineMoments 1048575 1651 11311 1652 = ![1365378,1502826052,0,1575825076062874,1951659356703869449,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeN:affineMoments 1048575 1651 11311 11312 = ![17318868,104905373902,0,110001138522257794,834795639726575736139,0,0,0]:=by
 apply udB 1048575 1651 11311 1652 4830 0 1651 0 1652 0 0 (by decide) _ _ uBea
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeP:affineMoments 1048575 1651 11311 12962 = ![18681768,121071866552,750730750,126952917052632944,1036091224787290390264,9554018103641332475,9111431259700,619915746450]:=by
 apply udB 1048575 1651 11311 11312 825 1 1650 2 1650 2 (-2) (by decide) _ _ uBeN
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1651 11311 12963 = ![18681768,121071866552,750730750,126952917052632944,1036091224787290390264,9554018103641332475,9111431259700,619915746450]:=by
 rw[show (12963:ℕ)=12962+1 by decide,momentsNext,uBeP]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,2002,10748897388,114,69,428336,20554737840,(if q=1 then 31301538076 else 52326792327),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 3768 17923 19146514431 524295400 q (288753102*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4S:rankKerD 3768 1652=19074799502/\localMoment 3768 1652=59251401716369:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4Q:rankKerD 3767 1651=19054376942/\localMoment 3767 1651=59168096180263:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4R:rankKerD 3768 1651=19065458920/\localMoment 3768 1651=59214980510957:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4n:rankKerD 4478 1652=27781380047/\localMoment 4478 1652=99240251162099:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4m:rankKerD 4476 1651=27740506102/\localMoment 4476 1651=99047220089201:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4r:rankKerD 4509 1652=28199486099/\localMoment 4509 1652=101309026120827:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4q:rankKerD 4507 1651=28158179952/\localMoment 4507 1651=101112903113943:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA47:rankKerD 4836 1652=32803282148/\localMoment 4836 1652=124913985856933:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA46:rankKerD 4833 1651=32742696925/\localMoment 4833 1651=124606227358787:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i)) =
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
 rw[hsum]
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
private theorem ufr:(∑ i∈Finset.range 710,((1652:ℤ)+2*i+1))=1677020:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 710,((1652:ℤ)+2*i+1)*(2*(i:ℤ)+12967+5*i+1))=26326682495:=by
 decide +kernel
noncomputable def upz {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈udc f then 1 else 2
private theorem uoc {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):udc f ⊆ excTwo f:=by
 intro i hi
 obtain ⟨k,ex,_⟩:=ukj.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩
theorem uAGX {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {p:K[X]} {a:Finset I}
    (d:NativeAt f z p a):ucl.urW d.D=udc f:=by
 ext i
 rw[ukj,ucl.urW,Finset.mem_filter]
 simp only [Finset.mem_univ,true_and,d.orders,d.slopeFibre i,d.oddStable i 3 (.inl rfl),d.oddStable i 5 (.inr rfl)]
theorem uAmp {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
    ((udc f).card:ℤ)<=(exceptionalCount f:ℤ):=by
 rw[← ud4]
 exact Int.ofNat_le.mpr (Finset.card_le_card (uoc f))
private theorem tail_debt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 ↥(excTwo f) 1652 12967 T H (fun _=> 710)):ℤ) -
   Fintype.card (ud7 ↥(excTwo f) 1652 12967 T H (fun _=> 710) (fun i=>upz f i)) <=
   (exceptionalCount f:ℤ)*(3354040*((T:ℤ)+1)+26326682495*H) -
    ((udc f).card:ℤ)*1677020*((T:ℤ)+1):=by
 have single (db:ℕ) (one:ℤ) (hd:db=1/\one=1\/db=2/\one=0):
   (∑ i:Fin 710,(((ugH 1652 12967 T H i.val).card:ℤ)-(ugN 1652 12967 T H db i.val).card)) <=
    3354040*((T:ℤ)+1)+26326682495*H-1677020*(one*((T:ℤ)+1)):=by
  have hsum:(∑ i∈Finset.range 710,((1652:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12967+5*(i:ℤ)+1)*H)) =
    3354040*((T:ℤ)+1)+26326682495*H:=by
   have hsplit:(∑ i∈Finset.range 710,((1652:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12967+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 710,((1652:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 710,((1652:ℤ)+2*i+1)*(2*(i:ℤ)+12967+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← ufr,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db<=12967+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1652:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  have nt:0<=((1652:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> nlinarith only[nn,nt]
 have point (i:↥(excTwo f)):
    (∑ j:Fin 710,(((ugH 1652 12967 T H j.val).card:ℤ)-(ugN 1652 12967 T H (upz f i) j.val).card)) <=
    3354040*((T:ℤ)+1)+26326682495*H-1677020*((if i.val∈udc f then (1:ℤ) else 0)*((T:ℤ)+1)):=by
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
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(3768*A+741*(regular f).card+1068*(three f).card+710*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 3768+(if i∈regular f then 741 else 0)+(if i∈three f then 1068 else 0)+(if i∈excTwo f then 710 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 741 else 0)+(if i∈excTwo f then 710 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (14238500543:ℤ)-1482*(n₀+n₁)+654*n₃-62*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 1652:ℤ)*(T+1)-q*(localMoment m 1652) -
  ((rankKerD (m-k) 1651:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 1651))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=288683718*q
 (W+1)*((T+1)*18699690-q*121234763778-h*752095302) -
  (T+1)*127123726987245918+q*1037873970891494413920+h*9574932616508096747 -
  tau*((T+1)*752095302-q*9131376914632-h*621418572502)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=288683718*q
 (W-WF+2)*((T-H+1)*18681768-q*121071866552-h*750730750) -
  (T-H+1)*126952917052632944+q*1036091224787290390264+h*9554018103641332475 -
  tau*((T-H+1)*750730750-q*9111431259700-h*619915746450)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=288683718*q
 n₀*localCost q T H 3768 0 +
 n₁*localCost q T H 3768 1 +
 nₑ*localCost q T H 4478 2 +
 nᵣ*localCost q T H 4509 2 +
 n₃*localCost q T H 4836 3 +
 nᵣ*(feeRows 4509 1652 741 11315)*((T:ℤ)+1652*H+1) +
 nₑ*(3354040*((T:ℤ)+1)+26326682495*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*(groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E-N*1677020*((288683718:ℤ)*q+1))
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*(11315+1652)+1652*tau<=affineWeight n₀ n₁ n₃ E /\
 1048575*(11315+1652-5)+1651*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874) /\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=522962) (ec:E+3*n₃<=275570)
  (tight42:1000*t+1317*(n₀+n₁)<=319855000+1145*n₃) (upper:t<=421126) (ht:tau<=t)
  (small:0<=N) (sub:N<=E)
  (row:295132*1000000<=1000000*t+2370798*n₀+1185232*n₁-1062815*n₃-72994*tau+179412*N):
  udx q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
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
   linarith only[small,sub,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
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
  ((2*(3768*1476980+741*nr+1068*n₃+710*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(3768*1476980+741*nr+1068*n₃+710*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*3768 else 0) +
    (if i∈regular f then 2*741 else 0) +
    (if i∈three f then 2*1068 else 0) +
    (if i∈excTwo f then 2*710 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476980:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476980<=a)=>
  (by omega:2*(3768*1476980+741*r+1068*t+710*e)-1 <
   a*(2*3768)+r*(2*741)+t*(2*1068)+e*(2*710)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (3768+r+t+e) k 1652<=l+2*r):
  (2*3768:ℤ)+2*(t:ℤ)+2*(e:ℤ)+1652*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5664000) (h2:ne+3*nt<=275570)
  (h3:w+2*741*nr<=2*(3768*1476980+741*nr+1068*nt+710*ne)-1+1652*(wf-1048574)):
  w<=19146514431:=by
 have up : wf-1048574<=4615426 := Nat.sub_le_sub_right h1 1048574
 have aux:∀ (y v z:ℕ),0<z->y≤z-1+v->y+1≤z+v:=by intros;omega
 have step:=aux _ _ (2*(3768*1476980+741*nr+1068*nt+710*ne)) (Nat.mul_pos (by decide) (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _) _)) h3
 linarith only[step,h2,up,Nat.zero_le nt]
private theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF<=5664000) (charge:(excTwo f).card+3*(three f).card<=275570)
  (wt:ubm Q wY+2*741*(regular f).card<=weight f+1652*(f.WF-(wY-1))):
  ubm Q wY<=19146514431:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476980:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤275570)
  (wt:ubm Q wY+2*741*(regular f).card<=weight f+1652*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 1652≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 1482 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3768:ℤ)*((Az.card:ℤ)-(A:ℤ))<=524295400:=by
 classical
 have site (i:I):
   (7536:ℤ)+(if i∈three f then (2136:ℤ) else 0)+(if i∈excTwo f then (1420:ℤ) else 0)+1652*(2*(f.k i:ℤ)-1) <=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 741 else 0) (if i∈three f then 1068 else 0)
   (if i∈excTwo f then 710 else 0)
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
 have wI:(ubm Q wY:ℤ)+1482*((regular f).card:ℤ) <=
   2*(3768*1476980+741*((regular f).card:ℤ)+1068*((three f).card:ℤ)+710*((excTwo f).card:ℤ))-1+1652*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(3768*1476980+741*(regular f).card+1068*(three f).card+710*(excTwo f).card):=
   (fun r t e=> (by omega:1<=2*(3768*1476980+741*r+1068*t+710*e))) _ _ _
  have hW:(weight f:ℤ)=2*(3768*1476980+741*((regular f).card:ℤ)+1068*((three f).card:ℤ)+710*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476980:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=80500:=by omega
 have hEC:((excTwo f).card:ℤ)<=275570:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(3768:ℤ)*((Az.card:ℤ)-(1476980:ℕ))<=(524295400:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 3768 0 +
   (count f.k 1:ℤ)*localCost q T H 3768 1 +
   (exceptionalCount f:ℤ)*localCost q T H 4478 2 +
   ((regular f).card:ℤ)*localCost q T H 4509 2 +
   (count f.k 3:ℤ)*localCost q T H 4836 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 3768 0 else 0) +
   (if i∈s1 then localCost q T H 3768 1 else 0) +
   (if i∈s2e then localCost q T H 4478 2 else 0) +
   (if i∈s2r then localCost q T H 4509 2 else 0) +
   (if i∈s3 then localCost q T H 4836 3 else 0):=by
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
private theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 /\
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=4509/\missDepth f i=741:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=710:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 2 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i<=6287:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 /\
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
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=288683718*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5664000):
  wf<=2*(3768*1476980+741*r+1068*t+710*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(11315+1652)+h*1652<=288683718*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(11315+1652-5)+h*1651<=288683718*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=6287):
  q*(1652+2*pd)<=288683718*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=6287):
  q*(1651+2*(pd-k))<=288683718*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=288683718*q+1652*H):d<=288753102*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.Tests (a j) s v J T)) =
  n*Fintype.card (ubo.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5664000) (n3:(three f).card≤91857)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=288683718*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card<=275570:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  omega
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476980:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(11315+1652)+1652*d.natDegree<=weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476980:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(11315+1652-5)+1651*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(11315+1652)+h*1652<=T+1:=ugw hq height hseed
 have cr:q*(11315+1652-5)+h*1651<=T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 1652 q T 11315 d.natDegree h 1 <=
   2*(Fintype.card (GradedSlots wY (weight f) 1652 q T 11315 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 1652 q T 11315 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 1651 q (T-H) 11311 d.natDegree h):ℤ) <=
   rectangleDimension 1048575 (weight f-f.WF) 1651 q (T-H) 11311 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 1651 q (T-H) 11311 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 1652 q T 11315 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 1651 q (T-H) 11311 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 1652 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 1651 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(1652+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(1651+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 1652 q T r1
  have b:=udb (primaryDepth f i-f.k i) 1651 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 1651 q (T-H) 11311 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 4509 1652 741 11315)*((T:ℤ)+1652*H+1) +
    (exceptionalCount f:ℤ)*(3354040*((T:ℤ)+1)+26326682495*H)-
    ((udc f).card:ℤ)*1677020*((T:ℤ)+1)) <
   rectangleDimension 1048575 (weight f) 1652 q T 11315 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 4509 1652 741 11315 (T+1652*H)):ℤ) =
   (feeRows 4509 1652 741 11315:ℤ)*((T:ℤ)+1652*H+1):=by
  rw[ubo.card_tests 4509 1652 741 11315 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=tail_debt f T H hT
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1652 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 4509 1652 741 11315 (T+1652*H)) +
    Fintype.card (ud2 ↥(excTwo f) 1652 12967 T H (fun _=> 710)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 1651 q (T-H) 11311 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1652 q T 11315 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1651 q (T-H))) +
    Fintype.card (ud7 ↥(excTwo f) 1652 12967 T H (fun _=> 710) (fun i=>upz f i)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(excTwo f)->I:=Subtype.val
 have emem (i:↥(excTwo f)):e i∈excTwo f:=i.property
 have eonto (i:I) (hi:i∈excTwo f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(excTwo f)):∃ r:ℕ,r≤5/\∃ L:Fibre K,L≠0/\Bounds L 0 (upz f (e i)) H /\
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
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1652 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 1652 741 11315 (T+1652*H))) +
    Fintype.card (ud2 ↥(excTwo f) 1652 12967 T H (fun _=> 710)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1651 q (T-mixed q f.F) 11311 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1652 q T 11315 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1651 q (T-H))) +
    Fintype.card (ud7 ↥(excTwo f) 1652 12967 T H (fun _=> 710) (fun i=>upz f i)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 1652 741 11315 (T+1652*H))) =
    (regular f).card*Fintype.card (ubo.Tests 4509 1652 741 11315 (T+1652*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1651 q (T-mixed q f.F) 11311 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 1651 q (T-H) 11311 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(741:ℕ)=741:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\741=missDepth f i)\/(∃ j,e j=i/\710=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uti
  (J:=11315) (JB:=12967) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 741 f.k (primaryDepth f) (missDepth f)
  (fun _=> 741) (fun _=> 710) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun i=>upz f (e i)) (fun i=> by unfold upz;split <;> decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤288753102*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=275570:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=19146514431:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(3768:ℤ)*((Az z).card-(A:ℤ))<=524295400:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 3768 17923 (288753102*q) 19146514431 524295400
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end ProximityPrize.SubmissionBinaryLower.uAC4
