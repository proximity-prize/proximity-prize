import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u52
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 60000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem nVu:oN 1048575 1816 11065 1817 = ![1651653,1999601232,0,2096730862043784,2856271616819144754,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem nVA:oN 1048575 1816 11065 11065 = ![18450645,110193511520,0,115546145092997240,859071572504562717330,0,0,0]:=by
 apply Iq 1048575 1816 11065 1817 4624 0 1816 0 1817 0 0 (by decide) _ _ nVu
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem nVB:oN 1048575 1816 11065 11066 = ![18452461,110213605560,0,115567215199342220,859304713231269921030,0,0,0]:=by
 rw[show (11066:ℕ)=11065+1 by decide,Xp,nVA]
 decide+kernel
theorem Vi:oN 1048575 1816 11065 12882 = ![20101389,129457969124,998975244,135746371727161052,1095129063594989004516,12541983383403707406,11960980133880,907319059020]:=by
 apply Iq 1048575 1816 11065 11066 908 1 1816 2 1814 2 (-2) (by decide) _ _ nVB
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem nSS:oN 1048575 1815 11061 1816 = ![1649836,1996301560,0,2093270910126220,2849988344136848530,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem nSm:oN 1048575 1815 11061 11062 = ![18435949,110073692422,0,115420505804045695,857901236091047125120,0,0,0]:=by
 apply Iq 1048575 1815 11061 1816 4623 0 1815 0 1816 0 0 (by decide) _ _ nSS
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem nSq:oN 1048575 1815 11061 12876 = ![20083061,129289724570,997326316,135569954720629275,1093290865928042319890,12516575370664216390,11936749138736,905322757460]:=by
 apply Iq 1048575 1815 11061 11062 907 1 1814 2 1814 2 (-2) (by decide) _ _ nSm
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem VA:oN 1048575 1815 11061 12877 = ![20083061,129289724570,997326316,135569954720629275,1093290865928042319890,12516575370664216390,11936749138736,905322757460]:=by
 rw[show (12877:ℕ)=12876+1 by decide,Xp,nSq]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,1601,2104701748,600,144,427702,16452423674,(if q=1 then 18551452618 else 28879567435),0,0⟩
theorem aqQ(q:ℕ)(hq:q=1\/q=2):
  uhe.ail 3712 18331 19731603583 520537023 q (360769008*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem hAf:rankKerD 3712 1816=19910154172/\tH 3712 1816=62398331069738:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAd:rankKerD 3711 1815=19889634236/\tH 3711 1815=62313210019630:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAe:rankKerD 3712 1815=19901464488/\tH 3712 1815=62363229535042:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAk:rankKerD 4320 1816=27778956140/\tH 4320 1816=98092502286730:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAj:rankKerD 4318 1815=27738414351/\tH 4318 1815=97902283321308:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAq:rankKerD 4503 1816=30410305820/\tH 4503 1816=111033312056302:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAp:rankKerD 4501 1815=30367152621/\tH 4501 1815=110824246256990:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAs:rankKerD 4626 1816=32247287327/\tH 4626 1816=120344233659316:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAr:rankKerD 4623 1815=32187199556/\tH 4623 1815=120044268891918:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private theorem aWv(wf:ℕ)(k:I→ℕ)(Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i)) =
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
noncomputable def OL {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=>f.k i=2/\exceptional f i
private theorem ue9{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):
 (OL f).card=(uc1.exceptions f).card:=rfl
private theorem ud4{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):
  (OL f).card=tM f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=OL f:=by unfold B OL;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:tM f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 608,((1816:ℤ)+2*i+1))=1473792:=by
 decide+kernel
private theorem uf7:
  (∑ i∈Finset.range 608,((1816:ℤ)+2*i+1)*(2*(i:ℤ)+12881+5*i+1))=22378673936:=by
 decide+kernel
noncomputable def upz {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈PB f then 1 else 2
private theorem uoc{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):PB f⊆OL f:=by
 intro i hi
 obtain⟨k,ex,_⟩:=ukj.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩
theorem di3{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}{z:K}{p:K[X]}{a:Finset I}
  (d:Hz f z p a):ucl.urW d.D=PB f:=by
 ext i
 rw[ukj,ucl.urW,Finset.mem_filter]
 simp only[Finset.mem_univ,true_and,d.orders,d.slopeFibre i,d.oddStable i 3 (.inl rfl),d.oddStable i 5 (.inr rfl)]
theorem fwu{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):
  ((PB f).card:ℤ)<=(tM f:ℤ):=by
 rw[<- ud4]
 exact Int.ofNat_le.mpr (Finset.card_le_card (uoc f))
private theorem aO0{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(T H:ℕ)(ht:H<=T):
  (Fintype.card (ud2 ↥(OL f) 1816 12881 T H (fun _=>608)):ℤ) -
   Fintype.card (ud7 ↥(OL f) 1816 12881 T H (fun _=>608) (fun i=>upz f i)) <=
   (tM f:ℤ)*(2947584*((T:ℤ)+1)+22378673936*H) -
    ((PB f).card:ℤ)*1473792*((T:ℤ)+1):=by
 have single (db:ℕ)(one:ℤ)(hd:db=1/\one=1\/db=2/\one=0):
   (∑ i:Fin 608,(((ugH 1816 12881 T H i.val).card:ℤ)-(ugN 1816 12881 T H db i.val).card)) <=
    2947584*((T:ℤ)+1)+22378673936*H-1473792*(one*((T:ℤ)+1)):=by
  have hsum:(∑ i∈Finset.range 608,((1816:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12881+5*(i:ℤ)+1)*H)) =
    2947584*((T:ℤ)+1)+22378673936*H:=by
   have hsplit:(∑ i∈Finset.range 608,((1816:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12881+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 608,((1816:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 608,((1816:ℤ)+2*i+1)*(2*(i:ℤ)+12881+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- ufr,<- Fin.sum_univ_eq_sum_range,<- Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,<- Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[ar8,ar8]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db<=12881+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1816:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  have nt:0<=((1816:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>norm_num<;>nlinarith only[nn,nt]
 have DJ (i:↥(OL f)):
    (∑ j:Fin 608,(((ugH 1816 12881 T H j.val).card:ℤ)-(ugN 1816 12881 T H (upz f i) j.val).card)) <=
    2947584*((T:ℤ)+1)+22378673936*H-1473792*((if i.val∈PB f then (1:ℤ) else 0)*((T:ℤ)+1)):=by
  apply single
  unfold upz
  split<;>simp
 have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>DJ i
 have cnt:(∑ i:↥(OL f),if i.val∈PB f then (1:ℤ) else 0)=((PB f).card:ℤ):=by
  have eq:(OL f).filter (·∈PB f)=PB f:=
   (Finset.filter_mem_eq_inter).trans (Finset.inter_eq_right.mpr (uoc f))
  rw[<-Finset.attach_eq_univ]
  simpa only[<-Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one] using
   (Finset.sum_attach (OL f) (fun i=>if i∈PB f then (1:ℤ) else 0))
 rw[Finset.sum_sub_distrib,<- Finset.mul_sum,<- Finset.sum_mul,cnt,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,ud4,nsmul_eq_mul] at all
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,
   Nat.cast_sum]
 simp only[Finset.sum_sub_distrib] at all
 linarith only[all]
noncomputable def weight {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 2*(3712*A+791*(regular f).card+914*(three f).card+608*(OL f).card)-1
noncomputable def Ie {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 3712+(if i∈regular f then 791 else 0)+(if i∈three f then 914 else 0)+(if i∈OL f then 608 else 0)
noncomputable def abZ {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 (if i∈regular f then 791 else 0)+(if i∈OL f then 608 else 0)
def OO(n₀ n₁ n₃ E:ℤ):ℤ:=
 (14278643967:ℤ)-1582*(n₀+n₁)+246*n₃-366*E
def LU(q T H m k:ℕ):ℤ:=
 (rankKerD m 1816:ℤ)*(T+1)-q*(tH m 1816) -
  ((rankKerD (m-k) 1815:ℤ)*((T:ℤ)-H+1)-q*(tH (m-k) 1815))
def afL(q h:ℕ)(W tau:ℤ):ℤ:=
 let T:ℤ:=360692736*q
 (W+1)*((T+1)*20101389-q*129457969124-h*998975244) -
  (T+1)*135746371727161052+q*1095129063594989004516+h*12541983383403707406 -
  tau*((T+1)*998975244-q*11960980133880-h*907319059020)
def afK(q H h:ℕ)(W WF tau:ℤ):ℤ:=
 let T:ℤ:=360692736*q
 (W-WF+2)*((T-H+1)*20083061-q*129289724570-h*997326316) -
  (T-H+1)*135569954720629275+q*1093290865928042319890+h*12516575370664216390 -
  tau*((T-H+1)*997326316-q*11936749138736-h*905322757460)
def aye(q H:ℕ)(n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=360692736*q
 n₀*LU q T H 3712 0 +
 n₁*LU q T H 3712 1 +
 nₑ*LU q T H 4320 2 +
 nᵣ*LU q T H 4503 2 +
 n₃*LU q T H 4626 3 +
 nᵣ*(MY 4503 1816 791 11065)*((T:ℤ)+1816*H+1) +
 nₑ*(2947584*((T:ℤ)+1)+22378673936*H)
def KX(q H h:ℕ)(t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=OO n₀ n₁ n₃ E
 afL q h W tau-afK q H h W (t+5242874) tau -
  2*(aye q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E-N*1473792*((360692736:ℤ)*q+1))
def MC(q:ℕ)(t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*(11065+1816)+1816*tau<=OO n₀ n₁ n₃ E /\
 1048575*(11065+1816-5)+1815*tau<=OO n₀ n₁ n₃ E-(t+5242874) /\
 0 < KX q (5*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < KX q (42*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < KX q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD tH in
theorem abt(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau N:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=537680)(ec:E+3*n₃<=299639)
  (tight42:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(upper:t<=434716)(ht:tau<=t)
  (small:0<=N)(sub:N<=E)
  (row:294074*1000000<=1000000*t+2355321*n₀+1177491*n₁-1093916*n₃-82106*tau+146691*N):
  MC q t n₀ n₁ n₃ E tau N:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·unfold OO
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,small,sub,row]
 ·unfold OO
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,small,sub,row]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[KX,OO,afL,afK,aye,
    LU,MY,uf4.cbS,
    hAf.1,hAf.2,
    hAd.1,hAd.2,
    hAe.1,hAe.2,
    hAk.1,hAk.2,
    hAj.1,hAj.2,
    hAq.1,hAq.2,
    hAp.1,hAp.2,
    hAs.1,hAs.2,
    hAr.1,hAr.2]<;>
   linarith only[small,sub,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugr(q H h:ℕ)(hq:q=1\/q=2)
  (hlo:5*q<=H)(hhi:H<=42*q)(hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau N:ℤ)(pass:MC q t n₀ n₁ n₃ E tau N):
  0 < KX q H h t n₀ n₁ n₃ E tau N:=by
 obtain⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < KX q (5*q) 0 t n₀ n₁ n₃ E tau N:=c0
 have p1:0 < KX q (42*q) 0 t n₀ n₁ n₃ E tau N:=c1
 have p2:0 < KX q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=c2
 have eq:37*(q:ℤ)*KX q H h t n₀ n₁ n₃ E tau N =
   (42*(q:ℤ)-H)*KX q (5*q) 0 t n₀ n₁ n₃ E tau N +
   ((H:ℤ)-5*q-h)*KX q (42*q) 0 t n₀ n₁ n₃ E tau N +
   (h:ℤ)*KX q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=by
  unfold KX afL afK aye LU;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! jR
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) jR
 rcases(show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1(nr n₀ n₁ n₃ E:ℕ)(part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(3712*1476421+791*nr+914*n₃+608*E)-1:ℕ):ℤ) =
   OO n₀ n₁ n₃ E:=by
 have pos:1<=2*(3712*1476421+791*nr+914*n₃+608*E):=by omega
 zify [pos];unfold OO;omega
private theorem ugs{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (Az:Finset I)(many:A<=Az.card)(forced:three f⊆Az):
  weight f < ∑ i:I,if i∈Az then 2*Ie f i else 2*abZ f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*Ie f i else 2*abZ f i) =
    (if i∈Az then 2*3712 else 0) +
    (if i∈regular f then 2*791 else 0) +
    (if i∈three f then 2*914 else 0) +
    (if i∈OL f then 2*608 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈OL f<;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,Ie]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈OL f<;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,abZ]
 have hsum (S:Finset I)(c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476421:=rfl;rw[hA] at many ⊢
 exact(fun a r t e (ha:1476421<=a)=>
  (by omega:2*(3712*1476421+791*r+914*t+608*e)-1 <
   a*(2*3712)+r*(2*791)+t*(2*914)+e*(2*608)))
  Az.card (regular f).card (three f).card (OL f).card many
private theorem aHh(k r t e l:ℕ)(hk:k<=3)
  (eq:UL (3712+r+t+e) k 1816<=l+2*r):
  (2*3712:ℤ)+2*(t:ℤ)+2*(e:ℤ)+1816*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[UL] at eq<;>omega
private theorem ugl(w wf nr nt ne:ℕ)(h1:wf<=5677590)(h2:ne+3*nt<=299639)
  (h3:w+2*791*nr<=2*(3712*1476421+791*nr+914*nt+608*ne)-1+1816*(wf-1048574)):
  w<=19731603583:=by
 have up:wf-1048574<=4629016:=Nat.sub_le_sub_right h1 1048574
 have aux:∀ (y v z:ℕ),0<z->y<=z-1+v->y+1<=z+v:=by intros;omega
 have step:=aux _ _ (2*(3712*1476421+791*nr+914*nt+608*ne)) (Nat.mul_pos (by decide) (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _) _)) h3
 linarith only[step,h2,up,Nat.zero_le nt]
private theorem ufw{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}{Q:BiPoly (Polynomial K)}
  (hi:f.WF<=5677590)(charge:(OL f).card+3*(three f).card<=299639)
  (wt:tG Q wY+2*791*(regular f).card<=weight f+1816*(f.WF-(wY-1))):
  tG Q wY<=19731603583:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476421:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}{Q:BiPoly (Polynomial K)}
  {Az:Finset I}(kcap: ∀ i,f.k i<=3)(forced:three f⊆Az)(hexc:(OL f).card<=299639)
  (wt:tG Q wY+2*791*(regular f).card<=weight f+1816*(f.WF-(wY-1)))
  (ordQ: ∀ i,UL (Ie f i) (f.k i) 1816<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 1582 else 0))
  (gapHi:G_val f.WF f.k Az<86001):
  (tG Q wY:ℤ) -
   (∑ i∈Az,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3712:ℤ)*((Az.card:ℤ)-(A:ℤ))<=520537023:=by
 classical
 have site (i:I):
   (7424:ℤ)+(if i∈three f then (1828:ℤ) else 0)+(if i∈OL f then (1216:ℤ) else 0)+1816*(2*(f.k i:ℤ)-1) <=
    Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=aHh (f.k i) (if i∈regular f then 791 else 0) (if i∈three f then 914 else 0)
   (if i∈OL f then 608 else 0)
   (Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [Ie,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (aWv f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(tG Q wY:ℤ)+1582*((regular f).card:ℤ) <=
   2*(3712*1476421+791*((regular f).card:ℤ)+914*((three f).card:ℤ)+608*((OL f).card:ℤ))-1+1816*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(3712*1476421+791*(regular f).card+914*(three f).card+608*(OL f).card):=
   (fun r t e=>(by omega:1<=2*(3712*1476421+791*r+914*t+608*e))) _ _ _
  have hW:(weight f:ℤ)=2*(3712*1476421+791*((regular f).card:ℤ)+914*((three f).card:ℤ)+608*((OL f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476421:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=86000:=by omega
 have hEC:((OL f).card:ℤ)<=299639:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az∩OL f).card:ℤ):=by positivity
 change _-_+2*(3712:ℤ)*((Az.card:ℤ)-(1476421:ℕ))<=(520537023:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm{u₀ u₁:I->K}{q:ℕ}
  (f:Model u₀ u₁ q)(T H:ℕ)(kcap: ∀ i,f.k i<=3):
  (∑ i:I,LU q T H (Ie f i) (f.k i)) =
   (count f.k 0:ℤ)*LU q T H 3712 0 +
   (count f.k 1:ℤ)*LU q T H 3712 1 +
   (tM f:ℤ)*LU q T H 4320 2 +
   ((regular f).card:ℤ)*LU q T H 4503 2 +
   (count f.k 3:ℤ)*LU q T H 4626 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=OL f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
   LU q T H (Ie f i) (f.k i) =
   (if i∈s0 then LU q T H 3712 0 else 0) +
   (if i∈s1 then LU q T H 3712 1 else 0) +
   (if i∈s2e then LU q T H 4320 2 else 0) +
   (if i∈s2r then LU q T H 4503 2 else 0) +
   (if i∈s3 then LU q T H 4626 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ OL f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,Ie]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,Ie]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈OL f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,Ie]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ OL f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,Ie]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,Ie]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg{α:Type*}(s:Finset α)(f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex(S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine⟨fun r=>(e r).val,fun r=>(e r).property, ?_⟩
 intro i hi;exact⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (i:I)(h:i∈regular f):f.k i=2 /\
  GU (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\Ie f i=4503/\abZ f i=791:=by
 have alk:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (alk.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ OL f:=fun he=>alk.2 (Finset.mem_filter.mp he).2.2
 refine⟨alk.1,alk.2, ?_, ?_⟩
 ·simp[Ie,h,nt,ne]
 ·simp[abZ,h,ne]
private theorem ax4{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (i:I)(h:i∈OL f):f.k i=2/\exceptional f i/\abZ f i=608:=by
 have alk:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 alk.2
 exact⟨alk.1,alk.2,by simp[abZ,nr,h]⟩
private theorem b0n{u₀ u₁:I->K}{q H:ℕ}(f:Model u₀ u₁ q)
  (height:mixed q f.F<=H)(i:I)(hi:i∈OL f):
  ∃ L:Nu K,L≠0/\Pl L 0 2 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Nu K)^(2+1)*L:=by
 obtain⟨k,ex,_⟩:=ax4 f i hi
 obtain⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact⟨L,n,b,e⟩
private theorem aZv{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):
  Ie f i<=6025:=by
 unfold Ie;split_ifs<;>omega
private theorem ugn{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(kcap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+tM f=2097152 /\
  (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.aUN (Finset.univ:Finset I) f.k kcap (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,ahk.ahW,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine⟨?_,h3⟩
 have hec:tM f=count f.k 2-(regular f).card:=rfl
 exact(fun a b c d r e (h1:2097152=a+b+c+d)(h2:r<=c)(h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem a5u{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q){i:I}(hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] OL regular three count tM
private theorem btD{q H:ℕ}(hq:q=1\/q=2)(hH:H<=42*q):H<=360692736*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy{wf r t e:ℕ}(h:wf<=5677590):
 wf<=2*(3712*1476421+791*r+914*t+608*e)-1:=by omega
private theorem ugw{q H h:ℕ}(hq:q=1\/q=2)(hH:H<=42*q)(hseed:h+5*q<=H):
  q*(11065+1816)+h*1816<=360692736*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv{q H h:ℕ}(hq:q=1\/q=2)(hH:H<=42*q)(hseed:h+5*q<=H):
  q*(11065+1816-5)+h*1815<=360692736*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem bmo{a b d r e:ℕ}(h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp{q pd:ℕ}(hq:q=1\/q=2)(hd:pd<=6025):
  q*(1816+2*pd)<=360692736*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq{q H pd k:ℕ}(hq:q=1\/q=2)(hH:H<=42*q)(hd:pd<=6025):
  q*(1815+2*(pd-k))<=360692736*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt{q H d:ℕ}(hq:q=1\/q=2)(hH:H<=42*q)
  (h1:d<=360692736*q+1816*H):d<=360769008*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk{W₁ W₂:ℕ}(h:W₁=W₂)(w s q T J d h₀:ℕ):
 Fintype.card (SU w W₁ s q T J d h₀) =
 Fintype.card (SU w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx{n b:ℕ}(a:Fin n→ℕ)(s v J T:ℕ)
  (abl: ∀j,a j=b):
  (∑j,Fintype.card (DG.acV (a j) s v J T)) =
  n*Fintype.card (DG.acV b s v J T):=by
 simp only[abl,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem Tr{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:Xo f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (pass:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree (PB f).card):
  PC u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=TS d
 let T:=360692736*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=btD hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(OL f).card<=299639:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  omega
 obtain⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=OO (count f.k 0) (count f.k 1) (count f.k 3) (tM f):=by
  unfold weight;have hA:A=1476421:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(11065+1816)+1816*d.natDegree<=weight f:=by
  have:=pass.1;rw[<- hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476421:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(11065+1816-5)+1815*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(11065+1816)+h*1816<=T+1:=ugw hq height hseed
 have cr:q*(11065+1816-5)+h*1815<=T-H+1:=ugv hq height hseed
 have lowG:ag4 1048575 (weight f) 1816 q T 11065 d.natDegree h 1 <=
   2*(Fintype.card (SU wY (weight f) 1816 q T 11065 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact(ufl 1048575 (weight f) 1816 q T 11065 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (SU wY (weight f-f.WF) 1815 q (T-H) 11061 d.natDegree h):ℤ) <=
   ag4 1048575 (weight f-f.WF) 1815 q (T-H) 11061 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact(ufl 1048575 (weight f-f.WF) 1815 q (T-H) 11061 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:ag4 1048575 (weight f) 1816 q T 11065 d.natDegree h 1=afL q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),Vi]
  dsimp only[afL,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:ag4 1048575 (weight f-f.WF) 1815 q (T-H) 11061 d.natDegree h 2=afK q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),VA,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[afK,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(tM f:ℤ):=
  bmo part
 have bGr (i:I):LU q T H (Ie f i) (f.k i) =
   (Fintype.card (FC (Ie f i) 1816 q T):ℤ) -
    Fintype.card (FC (Ie f i-f.k i) 1815 q (T-H)):=by
  have hd:=aZv f i
  have r1:q*(1816+2*Ie f i)<=T+1:=ugp hq hd
  have r2:q*(1815+2*(Ie f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=TB (Ie f i) 1816 q T r1
  have b:=TB (Ie f i-f.k i) 1815 q (T-H) r2
  unfold LU;zify [hT] at a b;linarith only[a,b]
 have budget:ag4 1048575 (weight f-f.WF) 1815 q (T-H) 11061 d.natDegree h 2 +
   2*((∑ i,LU q T H (Ie f i) (f.k i)) +
    ((regular f).card:ℤ)*(MY 4503 1816 791 11065)*((T:ℤ)+1816*H+1) +
    (tM f:ℤ)*(2947584*((T:ℤ)+1)+22378673936*H)-
    ((PB f).card:ℤ)*1473792*((T:ℤ)+1)) <
   ag4 1048575 (weight f) 1816 q T 11065 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold KX aye at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[bGr] at budget;rw[ugg] at budget
 have rr:(Fintype.card (DG.acV 4503 1816 791 11065 (T+1816*H)):ℤ) =
   (MY 4503 1816 791 11065:ℤ)*((T:ℤ)+1816*H+1):=by
  rw[DG.aUG 4503 1816 791 11065 _ (by decide) (by decide)]
  norm_num[uf4.cbS,MY]
 have td:=aO0 f T H hT
 have num_surp:
   (∑ i,Fintype.card (FC (Ie f i) 1816 q T)) +
    (regular f).card*Fintype.card (DG.acV 4503 1816 791 11065 (T+1816*H)) +
    Fintype.card (ud2 ↥(OL f) 1816 12881 T H (fun _=>608)) +
    Fintype.card (SU wY (weight f-f.WF) 1815 q (T-H) 11061 d.natDegree h) <
   Fintype.card (SU wY (weight f) 1816 q T 11065 d.natDegree h) +
    (∑ i,Fintype.card (FC (Ie f i-f.k i) 1815 q (T-H))) +
    Fintype.card (ud7 ↥(OL f) 1816 12881 T H (fun _=>608) (fun i=>upz f i)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(OL f)->I:=Subtype.val
 have emem (i:↥(OL f)):e i∈OL f:=i.property
 have eonto (i:I)(hi:i∈OL f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(OL f)):∃ r:ℕ,r<=5/\∃ L:Nu K,L≠0/\Pl L 0 (upz f (e i)) H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Nu K)^r*L:=by
  unfold upz
  split
  ·rename_i hi
   exact uxN f le_rfl _ hi
  exact⟨3,by decide,b0n f le_rfl (e i) (emem i)⟩
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (FC (Ie f i) 1816 q T)) +
    (∑ j,Fintype.card (DG.acV (Ie f (r j)) 1816 791 11065 (T+1816*H))) +
    Fintype.card (ud2 ↥(OL f) 1816 12881 T H (fun _=>608)) +
    Fintype.card (SU wY (weight f-wdeg wY f.F) 1815 q (T-mixed q f.F) 11061 d.natDegree h) <
   Fintype.card (SU wY (weight f) 1816 q T 11065 d.natDegree h) +
    (∑ i,Fintype.card (FC (Ie f i-f.k i) 1815 q (T-H))) +
    Fintype.card (ud7 ↥(OL f) 1816 12881 T H (fun _=>608) (fun i=>upz f i)):=by
  have tc:(∑ j,Fintype.card (DG.acV (Ie f (r j)) 1816 791 11065 (T+1816*H))) =
    (regular f).card*Fintype.card (DG.acV 4503 1816 791 11065 (T+1816*H)):=by
   exact ugx (fun j=>Ie f (r j)) _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (SU wY (weight f-wdeg wY f.F) 1815 q (T-mixed q f.F) 11061 d.natDegree h) =
    Fintype.card (SU wY (weight f-f.WF) 1815 q (T-H) 11061 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I)(hi':i∈regular f): ∃ j,r j=i/\(791:ℕ)=791:=by
  obtain⟨j,hj⟩:=ronto i hi';exact⟨j,hj,rfl⟩
 have HO (i:I)(non:abZ f i≠0):
   (∃ j,r j=i/\791=abZ f i)\/(∃ j,e j=i/\608=abZ f i):=by
  by_cases hr:i∈regular f
  ·obtain⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈OL f
  ·obtain⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(ax4 f i he).2.2.symm⟩
  ·simp[abZ,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uti
  (J:=11065) (JB:=12881) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 791 f.k (Ie f) (abZ f)
  (fun _=>791) (fun _=>608) er cover HO f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun i=>upz f (e i)) (fun i=>by unfold upz;split<;>decide) Ln er5 Lb Lf (fun j=>(ax4 f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[ahk.ahW] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=360769008*q:=fun j a=>
  ugt hq height (sc j a)
 have dDc:(OL f).card+3*(three f).card<=299639:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:tG Q wY<=19731603583:=ufw hi dDc wt
 have forced (z:K)(hz:z∈S):three f⊆Az z:=by
  obtain⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact a5u f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.aed];unfold lY.kA.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have arE (z:K)(hz:z∈S \ E):
   (tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(3712:ℤ)*((Az z).card-(A:ℤ))<=520537023:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:adN u₀ u₁ q (S \ E) P Az cost:=
  adN.lineOrder Q 3712 18331 (360769008*q) 19731603583 520537023
   (agV q) (aqQ q hq) proper (qcap.trans (by decide)) upper qw roots arE
 refine⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end ProximityPrize.SubmissionBinaryLower.u52
namespace ProximityPrize.SubmissionBinaryLower.ecd
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 60000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem nVQ:oN 1048575 1656 11345 1657 = ![1373653,1516512912,0,1590176768443944,1975397090599489434,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem nVC:oN 1048575 1656 11345 11345 = ![17421825,105837657420,0,110978707587044460,844672585923915001410,0,0,0]:=by
 apply Iq 1048575 1656 11345 1657 4844 0 1656 0 1657 0 0 (by decide) _ _ nVQ
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem nVD:oN 1048575 1656 11345 11346 = ![17423481,105856444740,0,110998407499743120,844896081433481299110,0,0,0]:=by
 rw[show (11346:ℕ)=11345+1 by decide,Xp,nVC]
 decide+kernel
theorem Vi:oN 1048575 1656 11345 13002 = ![18794649,122169915744,757570044,128104303843992672,1048632526875683791356,9670051416691324806,9222089366520,627457217340]:=by
 apply Iq 1048575 1656 11345 11346 828 1 1656 2 1654 2 (-2) (by decide) _ _ nVD
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem nSx:oN 1048575 1655 11341 1656 = ![1371996,1513768920,0,1587299488404540,1970632314854236410,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem nSn:oN 1048575 1655 11341 11342 = ![17407169,105718343082,0,110853597575225615,843493812367304737140,0,0,0]:=by
 apply Iq 1048575 1655 11341 1656 4843 0 1655 0 1656 0 0 (by decide) _ _ nSx
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem nSp:oN 1048575 1655 11341 12996 = ![18776681,122006177550,756198876,127932612091480475,1046835896861072370030,9648980864921265630,9201994901136,625943448420]:=by
 apply Iq 1048575 1655 11341 11342 827 1 1654 2 1654 2 (-2) (by decide) _ _ nSn
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem VA:oN 1048575 1655 11341 12997 = ![18776681,122006177550,756198876,127932612091480475,1046835896861072370030,9648980864921265630,9201994901136,625943448420]:=by
 rw[show (12997:ℕ)=12996+1 by decide,Xp,nSp]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,1749,2052440720,600,138,427708,17973788605,(if q=1 then 20013195763 else 31046050705),0,0⟩
theorem aqQ(q:ℕ)(hq:q=1\/q=2):
  uhe.ail 3776 17971 19241668545 568502657 q (330230164*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem hAi:rankKerD 3776 1656=19201151052/\tH 3776 1656=59774209825906:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAg:rankKerD 3775 1655=19180639820/\tH 3775 1655=59690357790790:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAh:rankKerD 3776 1655=19191771816/\tH 3776 1655=59737555479530:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAm:rankKerD 4487 1656=27958765572/\tH 4487 1656=100081867775398:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAl:rankKerD 4485 1655=27917719125/\tH 4485 1655=99887614647670:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAo:rankKerD 4526 1656=28487593677/\tH 4526 1656=102705943435656:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAn:rankKerD 4524 1655=28446002010/\tH 4524 1655=102507779004350:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAa:rankKerD 4843 1656=32972956330/\tH 4843 1656=125761789652382:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hz9:rankKerD 4840 1655=32912161940/\tH 4840 1655=125452464028610:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private theorem aWv(wf:ℕ)(k:I→ℕ)(Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i)) =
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
noncomputable def OL {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=>f.k i=2/\exceptional f i
private theorem ue9{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):
 (OL f).card=(uc1.exceptions f).card:=rfl
private theorem ud4{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):
  (OL f).card=tM f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=OL f:=by unfold B OL;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:tM f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 711,((1656:ℤ)+2*i+1))=1682937:=by
 decide+kernel
private theorem uf7:
  (∑ i∈Finset.range 711,((1656:ℤ)+2*i+1)*(2*(i:ℤ)+13001+5*i+1))=26482974159:=by
 decide+kernel
noncomputable def upz {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈PB f then 1 else 2
private theorem uoc{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):PB f⊆OL f:=by
 intro i hi
 obtain⟨k,ex,_⟩:=ukj.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩
theorem di3{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}{z:K}{p:K[X]}{a:Finset I}
  (d:Hz f z p a):ucl.urW d.D=PB f:=by
 ext i
 rw[ukj,ucl.urW,Finset.mem_filter]
 simp only[Finset.mem_univ,true_and,d.orders,d.slopeFibre i,d.oddStable i 3 (.inl rfl),d.oddStable i 5 (.inr rfl)]
theorem fwu{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):
  ((PB f).card:ℤ)<=(tM f:ℤ):=by
 rw[<- ud4]
 exact Int.ofNat_le.mpr (Finset.card_le_card (uoc f))
private theorem aO0{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(T H:ℕ)(ht:H<=T):
  (Fintype.card (ud2 ↥(OL f) 1656 13001 T H (fun _=>711)):ℤ) -
   Fintype.card (ud7 ↥(OL f) 1656 13001 T H (fun _=>711) (fun i=>upz f i)) <=
   (tM f:ℤ)*(3365874*((T:ℤ)+1)+26482974159*H) -
    ((PB f).card:ℤ)*1682937*((T:ℤ)+1):=by
 have single (db:ℕ)(one:ℤ)(hd:db=1/\one=1\/db=2/\one=0):
   (∑ i:Fin 711,(((ugH 1656 13001 T H i.val).card:ℤ)-(ugN 1656 13001 T H db i.val).card)) <=
    3365874*((T:ℤ)+1)+26482974159*H-1682937*(one*((T:ℤ)+1)):=by
  have hsum:(∑ i∈Finset.range 711,((1656:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(13001+5*(i:ℤ)+1)*H)) =
    3365874*((T:ℤ)+1)+26482974159*H:=by
   have hsplit:(∑ i∈Finset.range 711,((1656:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(13001+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 711,((1656:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 711,((1656:ℤ)+2*i+1)*(2*(i:ℤ)+13001+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- ufr,<- Fin.sum_univ_eq_sum_range,<- Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,<- Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[ar8,ar8]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db<=13001+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1656:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  have nt:0<=((1656:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>norm_num<;>nlinarith only[nn,nt]
 have DJ (i:↥(OL f)):
    (∑ j:Fin 711,(((ugH 1656 13001 T H j.val).card:ℤ)-(ugN 1656 13001 T H (upz f i) j.val).card)) <=
    3365874*((T:ℤ)+1)+26482974159*H-1682937*((if i.val∈PB f then (1:ℤ) else 0)*((T:ℤ)+1)):=by
  apply single
  unfold upz
  split<;>simp
 have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>DJ i
 have cnt:(∑ i:↥(OL f),if i.val∈PB f then (1:ℤ) else 0)=((PB f).card:ℤ):=by
  have eq:(OL f).filter (·∈PB f)=PB f:=
   (Finset.filter_mem_eq_inter).trans (Finset.inter_eq_right.mpr (uoc f))
  rw[<-Finset.attach_eq_univ]
  simpa only[<-Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one] using
   (Finset.sum_attach (OL f) (fun i=>if i∈PB f then (1:ℤ) else 0))
 rw[Finset.sum_sub_distrib,<- Finset.mul_sum,<- Finset.sum_mul,cnt,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,ud4,nsmul_eq_mul] at all
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,
   Nat.cast_sum]
 simp only[Finset.sum_sub_distrib] at all
 linarith only[all]
noncomputable def weight {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 2*(3776*A+750*(regular f).card+1067*(three f).card+711*(OL f).card)-1
noncomputable def Ie {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 3776+(if i∈regular f then 750 else 0)+(if i∈three f then 1067 else 0)+(if i∈OL f then 711 else 0)
noncomputable def abZ {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 (if i∈regular f then 750 else 0)+(if i∈OL f then 711 else 0)
def OO(n₀ n₁ n₃ E:ℤ):ℤ:=
 (14295659391:ℤ)-1500*(n₀+n₁)+634*n₃-78*E
def LU(q T H m k:ℕ):ℤ:=
 (rankKerD m 1656:ℤ)*(T+1)-q*(tH m 1656) -
  ((rankKerD (m-k) 1655:ℤ)*((T:ℤ)-H+1)-q*(tH (m-k) 1655))
def afL(q h:ℕ)(W tau:ℤ):ℤ:=
 let T:ℤ:=330160612*q
 (W+1)*((T+1)*18794649-q*122169915744-h*757570044) -
  (T+1)*128104303843992672+q*1048632526875683791356+h*9670051416691324806 -
  tau*((T+1)*757570044-q*9222089366520-h*627457217340)
def afK(q H h:ℕ)(W WF tau:ℤ):ℤ:=
 let T:ℤ:=330160612*q
 (W-WF+2)*((T-H+1)*18776681-q*122006177550-h*756198876) -
  (T-H+1)*127932612091480475+q*1046835896861072370030+h*9648980864921265630 -
  tau*((T-H+1)*756198876-q*9201994901136-h*625943448420)
def aye(q H:ℕ)(n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=330160612*q
 n₀*LU q T H 3776 0 +
 n₁*LU q T H 3776 1 +
 nₑ*LU q T H 4487 2 +
 nᵣ*LU q T H 4526 2 +
 n₃*LU q T H 4843 3 +
 nᵣ*(MY 4526 1656 750 11345)*((T:ℤ)+1656*H+1) +
 nₑ*(3365874*((T:ℤ)+1)+26482974159*H)
def KX(q H h:ℕ)(t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=OO n₀ n₁ n₃ E
 afL q h W tau-afK q H h W (t+5242874) tau -
  2*(aye q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E-N*1682937*((330160612:ℤ)*q+1))
def MC(q:ℕ)(t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*(11345+1656)+1656*tau<=OO n₀ n₁ n₃ E /\
 1048575*(11345+1656-5)+1655*tau<=OO n₀ n₁ n₃ E-(t+5242874) /\
 0 < KX q (5*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < KX q (42*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < KX q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD tH in
theorem abt(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau N:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=537680)(ec:E+3*n₃<=299639)
  (tight42:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(upper:t<=434716)(ht:tau<=t)
  (small:0<=N)(sub:N<=E)
  (row:299113*1000000<=1000000*t+2370798*n₀+1185232*n₁-1062815*n₃-72994*tau+179412*N):
  MC q t n₀ n₁ n₃ E tau N:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·unfold OO
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,small,sub,row]
 ·unfold OO
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,small,sub,row]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[KX,OO,afL,afK,aye,
    LU,MY,uf4.cbS,
    hAi.1,hAi.2,
    hAg.1,hAg.2,
    hAh.1,hAh.2,
    hAm.1,hAm.2,
    hAl.1,hAl.2,
    hAo.1,hAo.2,
    hAn.1,hAn.2,
    hAa.1,hAa.2,
    hz9.1,hz9.2]<;>
   linarith only[small,sub,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugr(q H h:ℕ)(hq:q=1\/q=2)
  (hlo:5*q<=H)(hhi:H<=42*q)(hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau N:ℤ)(pass:MC q t n₀ n₁ n₃ E tau N):
  0 < KX q H h t n₀ n₁ n₃ E tau N:=by
 obtain⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < KX q (5*q) 0 t n₀ n₁ n₃ E tau N:=c0
 have p1:0 < KX q (42*q) 0 t n₀ n₁ n₃ E tau N:=c1
 have p2:0 < KX q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=c2
 have eq:37*(q:ℤ)*KX q H h t n₀ n₁ n₃ E tau N =
   (42*(q:ℤ)-H)*KX q (5*q) 0 t n₀ n₁ n₃ E tau N +
   ((H:ℤ)-5*q-h)*KX q (42*q) 0 t n₀ n₁ n₃ E tau N +
   (h:ℤ)*KX q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=by
  unfold KX afL afK aye LU;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! jR
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) jR
 rcases(show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1(nr n₀ n₁ n₃ E:ℕ)(part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(3776*1476421+750*nr+1067*n₃+711*E)-1:ℕ):ℤ) =
   OO n₀ n₁ n₃ E:=by
 have pos:1<=2*(3776*1476421+750*nr+1067*n₃+711*E):=by omega
 zify [pos];unfold OO;omega
private theorem ugs{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (Az:Finset I)(many:A<=Az.card)(forced:three f⊆Az):
  weight f < ∑ i:I,if i∈Az then 2*Ie f i else 2*abZ f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*Ie f i else 2*abZ f i) =
    (if i∈Az then 2*3776 else 0) +
    (if i∈regular f then 2*750 else 0) +
    (if i∈three f then 2*1067 else 0) +
    (if i∈OL f then 2*711 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈OL f<;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,Ie]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈OL f<;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,abZ]
 have hsum (S:Finset I)(c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476421:=rfl;rw[hA] at many ⊢
 exact(fun a r t e (ha:1476421<=a)=>
  (by omega:2*(3776*1476421+750*r+1067*t+711*e)-1 <
   a*(2*3776)+r*(2*750)+t*(2*1067)+e*(2*711)))
  Az.card (regular f).card (three f).card (OL f).card many
private theorem aHh(k r t e l:ℕ)(hk:k<=3)
  (eq:UL (3776+r+t+e) k 1656<=l+2*r):
  (2*3776:ℤ)+2*(t:ℤ)+2*(e:ℤ)+1656*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[UL] at eq<;>omega
private theorem ugl(w wf nr nt ne:ℕ)(h1:wf<=5677590)(h2:ne+3*nt<=299639)
  (h3:w+2*750*nr<=2*(3776*1476421+750*nr+1067*nt+711*ne)-1+1656*(wf-1048574)):
  w<=19241668545:=by
 have up:wf-1048574<=4629016:=Nat.sub_le_sub_right h1 1048574
 have aux:∀ (y v z:ℕ),0<z->y<=z-1+v->y+1<=z+v:=by intros;omega
 have step:=aux _ _ (2*(3776*1476421+750*nr+1067*nt+711*ne)) (Nat.mul_pos (by decide) (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _) _)) h3
 linarith only[step,h2,up,Nat.zero_le nt]
private theorem ufw{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}{Q:BiPoly (Polynomial K)}
  (hi:f.WF<=5677590)(charge:(OL f).card+3*(three f).card<=299639)
  (wt:tG Q wY+2*750*(regular f).card<=weight f+1656*(f.WF-(wY-1))):
  tG Q wY<=19241668545:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476421:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}{Q:BiPoly (Polynomial K)}
  {Az:Finset I}(kcap: ∀ i,f.k i<=3)(forced:three f⊆Az)(hexc:(OL f).card<=299639)
  (wt:tG Q wY+2*750*(regular f).card<=weight f+1656*(f.WF-(wY-1)))
  (ordQ: ∀ i,UL (Ie f i) (f.k i) 1656<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 1500 else 0))
  (gapHi:G_val f.WF f.k Az<86001):
  (tG Q wY:ℤ) -
   (∑ i∈Az,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3776:ℤ)*((Az.card:ℤ)-(A:ℤ))<=568502657:=by
 classical
 have site (i:I):
   (7552:ℤ)+(if i∈three f then (2134:ℤ) else 0)+(if i∈OL f then (1422:ℤ) else 0)+1656*(2*(f.k i:ℤ)-1) <=
    Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=aHh (f.k i) (if i∈regular f then 750 else 0) (if i∈three f then 1067 else 0)
   (if i∈OL f then 711 else 0)
   (Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [Ie,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (aWv f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(tG Q wY:ℤ)+1500*((regular f).card:ℤ) <=
   2*(3776*1476421+750*((regular f).card:ℤ)+1067*((three f).card:ℤ)+711*((OL f).card:ℤ))-1+1656*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(3776*1476421+750*(regular f).card+1067*(three f).card+711*(OL f).card):=
   (fun r t e=>(by omega:1<=2*(3776*1476421+750*r+1067*t+711*e))) _ _ _
  have hW:(weight f:ℤ)=2*(3776*1476421+750*((regular f).card:ℤ)+1067*((three f).card:ℤ)+711*((OL f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476421:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=86000:=by omega
 have hEC:((OL f).card:ℤ)<=299639:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az∩OL f).card:ℤ):=by positivity
 change _-_+2*(3776:ℤ)*((Az.card:ℤ)-(1476421:ℕ))<=(568502657:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm{u₀ u₁:I->K}{q:ℕ}
  (f:Model u₀ u₁ q)(T H:ℕ)(kcap: ∀ i,f.k i<=3):
  (∑ i:I,LU q T H (Ie f i) (f.k i)) =
   (count f.k 0:ℤ)*LU q T H 3776 0 +
   (count f.k 1:ℤ)*LU q T H 3776 1 +
   (tM f:ℤ)*LU q T H 4487 2 +
   ((regular f).card:ℤ)*LU q T H 4526 2 +
   (count f.k 3:ℤ)*LU q T H 4843 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=OL f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
   LU q T H (Ie f i) (f.k i) =
   (if i∈s0 then LU q T H 3776 0 else 0) +
   (if i∈s1 then LU q T H 3776 1 else 0) +
   (if i∈s2e then LU q T H 4487 2 else 0) +
   (if i∈s2r then LU q T H 4526 2 else 0) +
   (if i∈s3 then LU q T H 4843 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ OL f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,Ie]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,Ie]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈OL f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,Ie]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ OL f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,Ie]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,Ie]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg{α:Type*}(s:Finset α)(f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex(S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine⟨fun r=>(e r).val,fun r=>(e r).property, ?_⟩
 intro i hi;exact⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (i:I)(h:i∈regular f):f.k i=2 /\
  GU (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\Ie f i=4526/\abZ f i=750:=by
 have alk:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (alk.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ OL f:=fun he=>alk.2 (Finset.mem_filter.mp he).2.2
 refine⟨alk.1,alk.2, ?_, ?_⟩
 ·simp[Ie,h,nt,ne]
 ·simp[abZ,h,ne]
private theorem ax4{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (i:I)(h:i∈OL f):f.k i=2/\exceptional f i/\abZ f i=711:=by
 have alk:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 alk.2
 exact⟨alk.1,alk.2,by simp[abZ,nr,h]⟩
private theorem b0n{u₀ u₁:I->K}{q H:ℕ}(f:Model u₀ u₁ q)
  (height:mixed q f.F<=H)(i:I)(hi:i∈OL f):
  ∃ L:Nu K,L≠0/\Pl L 0 2 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Nu K)^(2+1)*L:=by
 obtain⟨k,ex,_⟩:=ax4 f i hi
 obtain⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact⟨L,n,b,e⟩
private theorem aZv{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):
  Ie f i<=6304:=by
 unfold Ie;split_ifs<;>omega
private theorem ugn{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(kcap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+tM f=2097152 /\
  (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.aUN (Finset.univ:Finset I) f.k kcap (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,ahk.ahW,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine⟨?_,h3⟩
 have hec:tM f=count f.k 2-(regular f).card:=rfl
 exact(fun a b c d r e (h1:2097152=a+b+c+d)(h2:r<=c)(h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem a5u{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q){i:I}(hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] OL regular three count tM
private theorem btD{q H:ℕ}(hq:q=1\/q=2)(hH:H<=42*q):H<=330160612*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy{wf r t e:ℕ}(h:wf<=5677590):
 wf<=2*(3776*1476421+750*r+1067*t+711*e)-1:=by omega
private theorem ugw{q H h:ℕ}(hq:q=1\/q=2)(hH:H<=42*q)(hseed:h+5*q<=H):
  q*(11345+1656)+h*1656<=330160612*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv{q H h:ℕ}(hq:q=1\/q=2)(hH:H<=42*q)(hseed:h+5*q<=H):
  q*(11345+1656-5)+h*1655<=330160612*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem bmo{a b d r e:ℕ}(h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp{q pd:ℕ}(hq:q=1\/q=2)(hd:pd<=6304):
  q*(1656+2*pd)<=330160612*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq{q H pd k:ℕ}(hq:q=1\/q=2)(hH:H<=42*q)(hd:pd<=6304):
  q*(1655+2*(pd-k))<=330160612*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt{q H d:ℕ}(hq:q=1\/q=2)(hH:H<=42*q)
  (h1:d<=330160612*q+1656*H):d<=330230164*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk{W₁ W₂:ℕ}(h:W₁=W₂)(w s q T J d h₀:ℕ):
 Fintype.card (SU w W₁ s q T J d h₀) =
 Fintype.card (SU w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx{n b:ℕ}(a:Fin n→ℕ)(s v J T:ℕ)
  (abl: ∀j,a j=b):
  (∑j,Fintype.card (DG.acV (a j) s v J T)) =
  n*Fintype.card (DG.acV b s v J T):=by
 simp only[abl,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem Tr{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:Xo f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (pass:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree (PB f).card):
  PC u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=TS d
 let T:=330160612*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=btD hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(OL f).card<=299639:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  omega
 obtain⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=OO (count f.k 0) (count f.k 1) (count f.k 3) (tM f):=by
  unfold weight;have hA:A=1476421:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(11345+1656)+1656*d.natDegree<=weight f:=by
  have:=pass.1;rw[<- hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476421:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(11345+1656-5)+1655*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(11345+1656)+h*1656<=T+1:=ugw hq height hseed
 have cr:q*(11345+1656-5)+h*1655<=T-H+1:=ugv hq height hseed
 have lowG:ag4 1048575 (weight f) 1656 q T 11345 d.natDegree h 1 <=
   2*(Fintype.card (SU wY (weight f) 1656 q T 11345 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact(ufl 1048575 (weight f) 1656 q T 11345 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (SU wY (weight f-f.WF) 1655 q (T-H) 11341 d.natDegree h):ℤ) <=
   ag4 1048575 (weight f-f.WF) 1655 q (T-H) 11341 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact(ufl 1048575 (weight f-f.WF) 1655 q (T-H) 11341 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:ag4 1048575 (weight f) 1656 q T 11345 d.natDegree h 1=afL q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),Vi]
  dsimp only[afL,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:ag4 1048575 (weight f-f.WF) 1655 q (T-H) 11341 d.natDegree h 2=afK q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),VA,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[afK,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(tM f:ℤ):=
  bmo part
 have bGr (i:I):LU q T H (Ie f i) (f.k i) =
   (Fintype.card (FC (Ie f i) 1656 q T):ℤ) -
    Fintype.card (FC (Ie f i-f.k i) 1655 q (T-H)):=by
  have hd:=aZv f i
  have r1:q*(1656+2*Ie f i)<=T+1:=ugp hq hd
  have r2:q*(1655+2*(Ie f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=TB (Ie f i) 1656 q T r1
  have b:=TB (Ie f i-f.k i) 1655 q (T-H) r2
  unfold LU;zify [hT] at a b;linarith only[a,b]
 have budget:ag4 1048575 (weight f-f.WF) 1655 q (T-H) 11341 d.natDegree h 2 +
   2*((∑ i,LU q T H (Ie f i) (f.k i)) +
    ((regular f).card:ℤ)*(MY 4526 1656 750 11345)*((T:ℤ)+1656*H+1) +
    (tM f:ℤ)*(3365874*((T:ℤ)+1)+26482974159*H)-
    ((PB f).card:ℤ)*1682937*((T:ℤ)+1)) <
   ag4 1048575 (weight f) 1656 q T 11345 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold KX aye at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[bGr] at budget;rw[ugg] at budget
 have rr:(Fintype.card (DG.acV 4526 1656 750 11345 (T+1656*H)):ℤ) =
   (MY 4526 1656 750 11345:ℤ)*((T:ℤ)+1656*H+1):=by
  rw[DG.aUG 4526 1656 750 11345 _ (by decide) (by decide)]
  norm_num[uf4.cbS,MY]
 have td:=aO0 f T H hT
 have num_surp:
   (∑ i,Fintype.card (FC (Ie f i) 1656 q T)) +
    (regular f).card*Fintype.card (DG.acV 4526 1656 750 11345 (T+1656*H)) +
    Fintype.card (ud2 ↥(OL f) 1656 13001 T H (fun _=>711)) +
    Fintype.card (SU wY (weight f-f.WF) 1655 q (T-H) 11341 d.natDegree h) <
   Fintype.card (SU wY (weight f) 1656 q T 11345 d.natDegree h) +
    (∑ i,Fintype.card (FC (Ie f i-f.k i) 1655 q (T-H))) +
    Fintype.card (ud7 ↥(OL f) 1656 13001 T H (fun _=>711) (fun i=>upz f i)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(OL f)->I:=Subtype.val
 have emem (i:↥(OL f)):e i∈OL f:=i.property
 have eonto (i:I)(hi:i∈OL f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(OL f)):∃ r:ℕ,r<=5/\∃ L:Nu K,L≠0/\Pl L 0 (upz f (e i)) H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Nu K)^r*L:=by
  unfold upz
  split
  ·rename_i hi
   exact uxN f le_rfl _ hi
  exact⟨3,by decide,b0n f le_rfl (e i) (emem i)⟩
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (FC (Ie f i) 1656 q T)) +
    (∑ j,Fintype.card (DG.acV (Ie f (r j)) 1656 750 11345 (T+1656*H))) +
    Fintype.card (ud2 ↥(OL f) 1656 13001 T H (fun _=>711)) +
    Fintype.card (SU wY (weight f-wdeg wY f.F) 1655 q (T-mixed q f.F) 11341 d.natDegree h) <
   Fintype.card (SU wY (weight f) 1656 q T 11345 d.natDegree h) +
    (∑ i,Fintype.card (FC (Ie f i-f.k i) 1655 q (T-H))) +
    Fintype.card (ud7 ↥(OL f) 1656 13001 T H (fun _=>711) (fun i=>upz f i)):=by
  have tc:(∑ j,Fintype.card (DG.acV (Ie f (r j)) 1656 750 11345 (T+1656*H))) =
    (regular f).card*Fintype.card (DG.acV 4526 1656 750 11345 (T+1656*H)):=by
   exact ugx (fun j=>Ie f (r j)) _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (SU wY (weight f-wdeg wY f.F) 1655 q (T-mixed q f.F) 11341 d.natDegree h) =
    Fintype.card (SU wY (weight f-f.WF) 1655 q (T-H) 11341 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I)(hi':i∈regular f): ∃ j,r j=i/\(750:ℕ)=750:=by
  obtain⟨j,hj⟩:=ronto i hi';exact⟨j,hj,rfl⟩
 have HO (i:I)(non:abZ f i≠0):
   (∃ j,r j=i/\750=abZ f i)\/(∃ j,e j=i/\711=abZ f i):=by
  by_cases hr:i∈regular f
  ·obtain⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈OL f
  ·obtain⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(ax4 f i he).2.2.symm⟩
  ·simp[abZ,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uti
  (J:=11345) (JB:=13001) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 750 f.k (Ie f) (abZ f)
  (fun _=>750) (fun _=>711) er cover HO f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun i=>upz f (e i)) (fun i=>by unfold upz;split<;>decide) Ln er5 Lb Lf (fun j=>(ax4 f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[ahk.ahW] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=330230164*q:=fun j a=>
  ugt hq height (sc j a)
 have dDc:(OL f).card+3*(three f).card<=299639:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:tG Q wY<=19241668545:=ufw hi dDc wt
 have forced (z:K)(hz:z∈S):three f⊆Az z:=by
  obtain⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact a5u f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.aed];unfold lY.kA.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have arE (z:K)(hz:z∈S \ E):
   (tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(3776:ℤ)*((Az z).card-(A:ℤ))<=568502657:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:adN u₀ u₁ q (S \ E) P Az cost:=
  adN.lineOrder Q 3776 17971 (330230164*q) 19241668545 568502657
   (agV q) (aqQ q hq) proper (qcap.trans (by decide)) upper qw roots arE
 refine⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end ProximityPrize.SubmissionBinaryLower.ecd
