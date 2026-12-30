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
private theorem uDb1:affineMoments 1048575 1832 11148 1832 = ![1679028,2049533512,0,2149088577578644,2951773161304267534,0,0,0]:=
 uel' (by decide +kernel)
private theorem uDbb:affineMoments 1048575 1832 11148 11148 = ![18750598,112835484698,0,118316451709147202,886284352174531402178,0,0,0]:=udB_m uDb1 (by decide +kernel)
private theorem uDbc:affineMoments 1048575 1832 11148 11149 = ![18752431,112855918982,0,118337878586813474,886523219006755002434,0,0,0]:=udB_s uDbb (by decide +kernel)
theorem ufc:affineMoments 1048575 1832 11148 12981 = ![20430543,132589118286,1025606728,139029615997470846,1130168909902980433220,12974202242217047730,12373176598024,939712794280]:=udB_t uDbc (by decide +kernel)
private theorem uBeh:affineMoments 1048575 1831 11144 1831 = ![1677196,2046179120,0,2145571247664440,2945332930231360010,0,0,0]:=
 uel' (by decide +kernel)
private theorem uBeM:affineMoments 1048575 1831 11144 11145 = ![18735787,112713785904,0,118188841418320663,885086556398067617206,0,0,0]:=udB_m uBeh (by decide +kernel)
private theorem uBeQ:affineMoments 1048575 1831 11144 12975 = ![20412067,132418177009,1023926785,138850371275066918,1128286762386506739086,12948117264858856160,12348299998415,937659906375]:=udB_t uBeM (by decide +kernel)
theorem ufa:affineMoments 1048575 1831 11144 12976 = ![20412068,132418189984,1023928616,138850384880325712,1128286938914739591236,12948142176087707974,12348323755640,937663258936]:=udB_s uBeQ (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1844,10871635968,117,74,428011,18993643111,(if q=1 then 29863181927 else 50230628783),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 3742 18476 19874782479 506845887 q (312487068*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4P:rankKerD 3742 1832=20408399725/\localMoment 3742 1832=64487503741676:=
 ubt.ubs' (by decide +kernel)
theorem uA4N:rankKerD 3741 1831=20387541817/\localMoment 3741 1831=64400262707426:=
 ubt.ubs' (by decide +kernel)
theorem uA4O:rankKerD 3742 1831=20399571567/\localMoment 3742 1831=64451542069608:=
 ubt.ubs' (by decide +kernel)
theorem uA4h:rankKerD 4354 1832=28461539119/\localMoment 4354 1832=101312690596832:=
 ubt.ubs' (by decide +kernel)
theorem uA4g:rankKerD 4352 1831=28420337432/\localMoment 4352 1831=101117811900478:=
 ubt.ubs' (by decide +kernel)
theorem uA4t:rankKerD 4535 1832=31106292476/\localMoment 4535 1832=114418639084050:=
 ubt.ubs' (by decide +kernel)
theorem uA4s:rankKerD 4533 1831=31062487285/\localMoment 4533 1831=114204824056562:=
 ubt.ubs' (by decide +kernel)
theorem uA4x:rankKerD 4662 1832=33033683465/\localMoment 4662 1832=124262083344036:=
 ubt.ubs' (by decide +kernel)
theorem uA4w:rankKerD 4659 1831=32972620006/\localMoment 4659 1831=123954812710394:=
 ubt.ubs' (by decide +kernel)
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
private theorem ufr:(∑ i∈Finset.range 612,((1832:ℤ)+2*i+1))=1495728:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 612,((1832:ℤ)+2*i+1)*(2*(i:ℤ)+12980+5*i+1))=22882083198:=by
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
 rw[<- ud4]
 exact Int.ofNat_le.mpr (Finset.card_le_card (uoc f))
private theorem tail_debt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 ↥(excTwo f) 1832 12980 T H (fun _=> 612)):ℤ) -
   Fintype.card (ud7 ↥(excTwo f) 1832 12980 T H (fun _=> 612) (fun i=>upz f i)) <=
   (exceptionalCount f:ℤ)*(2991456*((T:ℤ)+1)+22882083198*H) -
    ((udc f).card:ℤ)*1495728*((T:ℤ)+1):=by
 have single (db:ℕ) (one:ℤ) (hd:db=1/\one=1\/db=2/\one=0):
   (∑ i:Fin 612,(((ugH 1832 12980 T H i.val).card:ℤ)-(ugN 1832 12980 T H db i.val).card)) <=
    2991456*((T:ℤ)+1)+22882083198*H-1495728*(one*((T:ℤ)+1)):=by
  have hsum:(∑ i∈Finset.range 612,((1832:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12980+5*(i:ℤ)+1)*H)) =
    2991456*((T:ℤ)+1)+22882083198*H:=by
   have hsplit:(∑ i∈Finset.range 612,((1832:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12980+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 612,((1832:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 612,((1832:ℤ)+2*i+1)*(2*(i:ℤ)+12980+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- ufr,<- Fin.sum_univ_eq_sum_range,<- Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,<- Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db<=12980+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1832:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  have nt:0<=((1832:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> nlinarith only[nn,nt]
 have point (i:↥(excTwo f)):
    (∑ j:Fin 612,(((ugH 1832 12980 T H j.val).card:ℤ)-(ugN 1832 12980 T H (upz f i) j.val).card)) <=
    2991456*((T:ℤ)+1)+22882083198*H-1495728*((if i.val∈udc f then (1:ℤ) else 0)*((T:ℤ)+1)):=by
  apply single
  unfold upz
  split <;> simp
 have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _ => point i
 have cnt:(∑ i:↥(excTwo f),if i.val∈udc f then (1:ℤ) else 0)=((udc f).card:ℤ):=by
  have eq:(excTwo f).filter (·∈udc f)=udc f:=
   (Finset.filter_mem_eq_inter).trans (Finset.inter_eq_right.mpr (uoc f))
  rw[<-Finset.attach_eq_univ]
  simpa only[<-Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one] using
   (Finset.sum_attach (excTwo f) (fun i=>if i∈udc f then (1:ℤ) else 0))
 rw[Finset.sum_sub_distrib,<- Finset.mul_sum,<- Finset.sum_mul,cnt,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,ud4,nsmul_eq_mul] at all
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,
   Nat.cast_sum]
 simp only[Finset.sum_sub_distrib] at all
 linarith only[all]
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(3742*A+793*(regular f).card+920*(three f).card+612*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 3742+(if i∈regular f then 793 else 0)+(if i∈three f then 920 else 0)+(if i∈excTwo f then 612 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 793 else 0)+(if i∈excTwo f then 612 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (14377406511:ℤ)-1586*(n₀+n₁)+254*n₃-362*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 1832:ℤ)*(T+1)-q*(localMoment m 1832) -
  ((rankKerD (m-k) 1831:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 1831))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=312410124*q
 (W+1)*((T+1)*20430543-q*132589118286-h*1025606728) -
  (T+1)*139029615997470846+q*1130168909902980433220+h*12974202242217047730 -
  tau*((T+1)*1025606728-q*12373176598024-h*939712794280)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=312410124*q
 (W-WF+2)*((T-H+1)*20412068-q*132418189984-h*1023928616) -
  (T-H+1)*138850384880325712+q*1128286938914739591236+h*12948142176087707974 -
  tau*((T-H+1)*1023928616-q*12348323755640-h*937663258936)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=312410124*q
 n₀*localCost q T H 3742 0 +
 n₁*localCost q T H 3742 1 +
 nₑ*localCost q T H 4354 2 +
 nᵣ*localCost q T H 4535 2 +
 n₃*localCost q T H 4662 3 +
 nᵣ*(feeRows 4535 1832 793 11148)*((T:ℤ)+1832*H+1) +
 nₑ*(2991456*((T:ℤ)+1)+22882083198*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*(groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E-N*1495728*((312410124:ℤ)*q+1))
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*(11148+1832)+1832*tau<=affineWeight n₀ n₁ n₃ E /\
 1048575*(11148+1832-5)+1831*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874) /\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (small:0<=N) (sub:N<=E)
  (row:292573*1000000<=1000000*t+2355321*n₀+1177491*n₁-1093916*n₃-82106*tau+146691*N):
  udx q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,small,sub,row]
 .unfold affineWeight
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
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(3742*1476660+793*nr+920*n₃+612*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(3742*1476660+793*nr+920*n₃+612*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*3742 else 0) +
    (if i∈regular f then 2*793 else 0) +
    (if i∈three f then 2*920 else 0) +
    (if i∈excTwo f then 2*612 else 0):=by
  by_cases hA:i∈Az
  .by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  .have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476660:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476660<=a)=>
  (by omega:2*(3742*1476660+793*r+920*t+612*e)-1 <
   a*(2*3742)+r*(2*793)+t*(2*920)+e*(2*612)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (3742+r+t+e) k 1832<=l+2*r):
  (2*3742:ℤ)+2*(t:ℤ)+2*(e:ℤ)+1832*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5671510) (h2:ne+3*nt<=289412)
  (h3:w+2*793*nr<=2*(3742*1476660+793*nr+920*nt+612*ne)-1+1832*(wf-1048574)):
  w<=19874782479:=by
 have up : wf-1048574<=4622936 := Nat.sub_le_sub_right h1 1048574
 have aux:∀ (y v z:ℕ),0<z->y<=z-1+v->y+1<=z+v:=by intros;omega
 have step:=aux _ _ (2*(3742*1476660+793*nr+920*nt+612*ne)) (Nat.mul_pos (by decide) (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _) _)) h3
 linarith only[step,h2,up,Nat.zero_le nt]
private theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF<=5671510) (charge:(excTwo f).card+3*(three f).card<=289412)
  (wt:ubm Q wY+2*793*(regular f).card<=weight f+1832*(f.WF-(wY-1))):
  ubm Q wY<=19874782479:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476660:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (hexc:(excTwo f).card<=289412)
  (wt:ubm Q wY+2*793*(regular f).card<=weight f+1832*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 1832<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 1586 else 0))
  (gapHi:G_val f.WF f.k Az<83301):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3742:ℤ)*((Az.card:ℤ)-(A:ℤ))<=506845887:=by
 classical
 have site (i:I):
   (7484:ℤ)+(if i∈three f then (1840:ℤ) else 0)+(if i∈excTwo f then (1224:ℤ) else 0)+1832*(2*(f.k i:ℤ)-1) <=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 793 else 0) (if i∈three f then 920 else 0)
   (if i∈excTwo f then 612 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+1586*((regular f).card:ℤ) <=
   2*(3742*1476660+793*((regular f).card:ℤ)+920*((three f).card:ℤ)+612*((excTwo f).card:ℤ))-1+1832*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(3742*1476660+793*(regular f).card+920*(three f).card+612*(excTwo f).card):=
   (fun r t e=> (by omega:1<=2*(3742*1476660+793*r+920*t+612*e))) _ _ _
  have hW:(weight f:ℤ)=2*(3742*1476660+793*((regular f).card:ℤ)+920*((three f).card:ℤ)+612*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476660:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=83300:=by omega
 have hEC:((excTwo f).card:ℤ)<=289412:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(3742:ℤ)*((Az.card:ℤ)-(1476660:ℕ))<=(506845887:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 3742 0 +
   (count f.k 1:ℤ)*localCost q T H 3742 1 +
   (exceptionalCount f:ℤ)*localCost q T H 4354 2 +
   ((regular f).card:ℤ)*localCost q T H 4535 2 +
   (count f.k 3:ℤ)*localCost q T H 4662 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 3742 0 else 0) +
   (if i∈s1 then localCost q T H 3742 1 else 0) +
   (if i∈s2e then localCost q T H 4354 2 else 0) +
   (if i∈s2r then localCost q T H 4535 2 else 0) +
   (if i∈s3 then localCost q T H 4662 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  .have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   .have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   .have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  .have nr:=notreg (by decide);have ne:=notexc (by decide)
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
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 /\
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=4535/\missDepth f i=793:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 .simp[primaryDepth,h,nt,ne]
 .simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=612:=by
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
  primaryDepth f i<=6067:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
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
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=312410124*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5671510):
  wf<=2*(3742*1476660+793*r+920*t+612*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(11148+1832)+h*1832<=312410124*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(11148+1832-5)+h*1831<=312410124*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=6067):
  q*(1832+2*pd)<=312410124*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=6067):
  q*(1831+2*(pd-k))<=312410124*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=312410124*q+1832*H):d<=312487068*q:=by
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
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=312410124*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card<=289412:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  omega
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(11148+1832)+1832*d.natDegree<=weight f:=by
  have:=pass.1;rw[<- hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476660:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(11148+1832-5)+1831*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(11148+1832)+h*1832<=T+1:=ugw hq height hseed
 have cr:q*(11148+1832-5)+h*1831<=T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 1832 q T 11148 d.natDegree h 1 <=
   2*(Fintype.card (GradedSlots wY (weight f) 1832 q T 11148 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 1832 q T 11148 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 1831 q (T-H) 11144 d.natDegree h):ℤ) <=
   rectangleDimension 1048575 (weight f-f.WF) 1831 q (T-H) 11144 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 1831 q (T-H) 11144 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 1832 q T 11148 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 1831 q (T-H) 11144 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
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
 have budget:rectangleDimension 1048575 (weight f-f.WF) 1831 q (T-H) 11144 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 4535 1832 793 11148)*((T:ℤ)+1832*H+1) +
    (exceptionalCount f:ℤ)*(2991456*((T:ℤ)+1)+22882083198*H)-
    ((udc f).card:ℤ)*1495728*((T:ℤ)+1)) <
   rectangleDimension 1048575 (weight f) 1832 q T 11148 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 4535 1832 793 11148 (T+1832*H)):ℤ) =
   (feeRows 4535 1832 793 11148:ℤ)*((T:ℤ)+1832*H+1):=by
  rw[ubo.card_tests 4535 1832 793 11148 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=tail_debt f T H hT
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1832 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 4535 1832 793 11148 (T+1832*H)) +
    Fintype.card (ud2 ↥(excTwo f) 1832 12980 T H (fun _=> 612)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 1831 q (T-H) 11144 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1832 q T 11148 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1831 q (T-H))) +
    Fintype.card (ud7 ↥(excTwo f) 1832 12980 T H (fun _=> 612) (fun i=>upz f i)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(excTwo f)->I:=Subtype.val
 have emem (i:↥(excTwo f)):e i∈excTwo f:=i.property
 have eonto (i:I) (hi:i∈excTwo f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(excTwo f)):∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 (upz f (e i)) H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Fibre K)^r*L:=by
  unfold upz
  split
  .rename_i hi
   exact uxN f le_rfl _ hi
  exact ⟨3,by decide,exc_tail f le_rfl (e i) (emem i)⟩
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1832 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 1832 793 11148 (T+1832*H))) +
    Fintype.card (ud2 ↥(excTwo f) 1832 12980 T H (fun _=> 612)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1831 q (T-mixed q f.F) 11144 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1832 q T 11148 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1831 q (T-H))) +
    Fintype.card (ud7 ↥(excTwo f) 1832 12980 T H (fun _=> 612) (fun i=>upz f i)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 1832 793 11148 (T+1832*H))) =
    (regular f).card*Fintype.card (ubo.Tests 4535 1832 793 11148 (T+1832*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1831 q (T-mixed q f.F) 11144 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 1831 q (T-H) 11144 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(793:ℕ)=793:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\793=missDepth f i)\/(∃ j,e j=i/\612=missDepth f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  .simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uti
  (J:=11148) (JB:=12980) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 793 f.k (primaryDepth f) (missDepth f)
  (fun _=> 793) (fun _=> 612) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun i=>upz f (e i)) (fun i=> by unfold upz;split <;> decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=312487068*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=289412:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=19874782479:=ufw hi hcharge wt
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
    2*(3742:ℤ)*((Az z).card-(A:ℤ))<=506845887:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 3742 18476 (312487068*q) 19874782479 506845887
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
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
private theorem uDbv:affineMoments 1048575 1652 11306 1652 = ![1365378,1502826052,0,1575825076062874,1951659356703869449,0,0,0]:=
 uel' (by decide +kernel)
private theorem uDbd:affineMoments 1048575 1652 11306 11306 = ![17318613,104855856586,0,109949215894866916,833970327083715189823,0,0,0]:=udB_m uDbv (by decide +kernel)
private theorem uDbe:affineMoments 1048575 1652 11306 11307 = ![17320266,104874545404,0,109968812520835888,834191886536920387255,0,0,0]:=udB_s uDbd (by decide +kernel)
theorem ufc:affineMoments 1048575 1652 11306 12959 = ![18684818,121054266444,752096128,126934462007527010,1035573365819062601982,9567846185612389395,9124618761048,621419937880]:=udB_t uDbe (by decide +kernel)
private theorem uBea:affineMoments 1048575 1651 11302 1651 = ![1363726,1500098600,0,1572965139445700,1946937601348915175,0,0,0]:=
 uel' (by decide +kernel)
private theorem uBeN:affineMoments 1048575 1651 11302 11303 = ![17304004,104737306654,0,109824907419953124,832802994548903049949,0,0,0]:=udB_m uBea (by decide +kernel)
private theorem uBeP:affineMoments 1048575 1651 11302 12953 = ![18666904,120891532379,750729925,126763823159446399,1033793542357524727924,9546922120868683925,9104663996725,619914384375]:=udB_t uBeN (by decide +kernel)
theorem ufa:affineMoments 1048575 1651 11302 12954 = ![18666905,120891545332,750731576,126763836741636723,1033793718287635994696,9546944545064908849,9104685382128,619917110176]:=udB_s uBeP (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1995,10857085817,113,69,428016,20534058389,(if q=1 then 31389047054 else 52512150053),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 3766 17914 19169679607 547997815 q (289043861*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4S:rankKerD 3766 1652=19052627083/\localMoment 3766 1652=59157601175323:=
 ubt.ubs' (by decide +kernel)
theorem uA4Q:rankKerD 3765 1651=19032222895/\localMoment 3765 1651=59074402166675:=
 ubt.ubs' (by decide +kernel)
theorem uA4R:rankKerD 3766 1651=19043298267/\localMoment 3766 1651=59121236734371:=
 ubt.ubs' (by decide +kernel)
theorem uA4n:rankKerD 4475 1652=27741086726/\localMoment 4475 1652=99041559858775:=
 ubt.ubs' (by decide +kernel)
theorem uA4m:rankKerD 4473 1651=27700254505/\localMoment 4473 1651=98848826416067:=
 ubt.ubs' (by decide +kernel)
theorem uA4r:rankKerD 4509 1652=28199486099/\localMoment 4509 1652=101309026120827:=
 ubt.ubs' (by decide +kernel)
theorem uA4q:rankKerD 4507 1651=28158179952/\localMoment 4507 1651=101112903113943:=
 ubt.ubs' (by decide +kernel)
theorem uA47:rankKerD 4831 1652=32730227188/\localMoment 4831 1652=124527910015943:=
 ubt.ubs' (by decide +kernel)
theorem uA46:rankKerD 4828 1651=32669731590/\localMoment 4828 1651=124220863956177:=
 ubt.ubs' (by decide +kernel)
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
private theorem ufr:(∑ i∈Finset.range 709,((1652:ℤ)+2*i+1))=1673949:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 709,((1652:ℤ)+2*i+1)*(2*(i:ℤ)+12958+5*i+1))=26256550853:=by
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
 rw[<- ud4]
 exact Int.ofNat_le.mpr (Finset.card_le_card (uoc f))
private theorem tail_debt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 ↥(excTwo f) 1652 12958 T H (fun _=> 709)):ℤ) -
   Fintype.card (ud7 ↥(excTwo f) 1652 12958 T H (fun _=> 709) (fun i=>upz f i)) <=
   (exceptionalCount f:ℤ)*(3347898*((T:ℤ)+1)+26256550853*H) -
    ((udc f).card:ℤ)*1673949*((T:ℤ)+1):=by
 have single (db:ℕ) (one:ℤ) (hd:db=1/\one=1\/db=2/\one=0):
   (∑ i:Fin 709,(((ugH 1652 12958 T H i.val).card:ℤ)-(ugN 1652 12958 T H db i.val).card)) <=
    3347898*((T:ℤ)+1)+26256550853*H-1673949*(one*((T:ℤ)+1)):=by
  have hsum:(∑ i∈Finset.range 709,((1652:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12958+5*(i:ℤ)+1)*H)) =
    3347898*((T:ℤ)+1)+26256550853*H:=by
   have hsplit:(∑ i∈Finset.range 709,((1652:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(12958+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 709,((1652:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 709,((1652:ℤ)+2*i+1)*(2*(i:ℤ)+12958+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- ufr,<- Fin.sum_univ_eq_sum_range,<- Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,<- Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db<=12958+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1652:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  have nt:0<=((1652:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> nlinarith only[nn,nt]
 have point (i:↥(excTwo f)):
    (∑ j:Fin 709,(((ugH 1652 12958 T H j.val).card:ℤ)-(ugN 1652 12958 T H (upz f i) j.val).card)) <=
    3347898*((T:ℤ)+1)+26256550853*H-1673949*((if i.val∈udc f then (1:ℤ) else 0)*((T:ℤ)+1)):=by
  apply single
  unfold upz
  split <;> simp
 have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _ => point i
 have cnt:(∑ i:↥(excTwo f),if i.val∈udc f then (1:ℤ) else 0)=((udc f).card:ℤ):=by
  have eq:(excTwo f).filter (·∈udc f)=udc f:=
   (Finset.filter_mem_eq_inter).trans (Finset.inter_eq_right.mpr (uoc f))
  rw[<-Finset.attach_eq_univ]
  simpa only[<-Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one] using
   (Finset.sum_attach (excTwo f) (fun i=>if i∈udc f then (1:ℤ) else 0))
 rw[Finset.sum_sub_distrib,<- Finset.mul_sum,<- Finset.sum_mul,cnt,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,ud4,nsmul_eq_mul] at all
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,
   Nat.cast_sum]
 simp only[Finset.sum_sub_distrib] at all
 linarith only[all]
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(3766*A+743*(regular f).card+1065*(three f).card+709*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 3766+(if i∈regular f then 743 else 0)+(if i∈three f then 1065 else 0)+(if i∈excTwo f then 709 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 743 else 0)+(if i∈excTwo f then 709 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (14238570991:ℤ)-1486*(n₀+n₁)+644*n₃-68*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 1652:ℤ)*(T+1)-q*(localMoment m 1652) -
  ((rankKerD (m-k) 1651:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 1651))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=288974477*q
 (W+1)*((T+1)*18684818-q*121054266444-h*752096128) -
  (T+1)*126934462007527010+q*1035573365819062601982+h*9567846185612389395 -
  tau*((T+1)*752096128-q*9124618761048-h*621419937880)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=288974477*q
 (W-WF+2)*((T-H+1)*18666905-q*120891545332-h*750731576) -
  (T-H+1)*126763836741636723+q*1033793718287635994696+h*9546944545064908849 -
  tau*((T-H+1)*750731576-q*9104685382128-h*619917110176)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=288974477*q
 n₀*localCost q T H 3766 0 +
 n₁*localCost q T H 3766 1 +
 nₑ*localCost q T H 4475 2 +
 nᵣ*localCost q T H 4509 2 +
 n₃*localCost q T H 4831 3 +
 nᵣ*(feeRows 4509 1652 743 11306)*((T:ℤ)+1652*H+1) +
 nₑ*(3347898*((T:ℤ)+1)+26256550853*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*(groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E-N*1673949*((288974477:ℤ)*q+1))
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*(11306+1652)+1652*tau<=affineWeight n₀ n₁ n₃ E /\
 1048575*(11306+1652-5)+1651*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874) /\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N /\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (small:0<=N) (sub:N<=E)
  (row:297484*1000000<=1000000*t+2370798*n₀+1185232*n₁-1062815*n₃-72994*tau+179412*N):
  udx q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,small,sub,row]
 .unfold affineWeight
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
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(3766*1476660+743*nr+1065*n₃+709*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(3766*1476660+743*nr+1065*n₃+709*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*3766 else 0) +
    (if i∈regular f then 2*743 else 0) +
    (if i∈three f then 2*1065 else 0) +
    (if i∈excTwo f then 2*709 else 0):=by
  by_cases hA:i∈Az
  .by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  .have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476660:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476660<=a)=>
  (by omega:2*(3766*1476660+743*r+1065*t+709*e)-1 <
   a*(2*3766)+r*(2*743)+t*(2*1065)+e*(2*709)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (3766+r+t+e) k 1652<=l+2*r):
  (2*3766:ℤ)+2*(t:ℤ)+2*(e:ℤ)+1652*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5671510) (h2:ne+3*nt<=289412)
  (h3:w+2*743*nr<=2*(3766*1476660+743*nr+1065*nt+709*ne)-1+1652*(wf-1048574)):
  w<=19169679607:=by
 have up : wf-1048574<=4622936 := Nat.sub_le_sub_right h1 1048574
 have aux:∀ (y v z:ℕ),0<z->y<=z-1+v->y+1<=z+v:=by intros;omega
 have step:=aux _ _ (2*(3766*1476660+743*nr+1065*nt+709*ne)) (Nat.mul_pos (by decide) (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _) _)) h3
 linarith only[step,h2,up,Nat.zero_le nt]
private theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF<=5671510) (charge:(excTwo f).card+3*(three f).card<=289412)
  (wt:ubm Q wY+2*743*(regular f).card<=weight f+1652*(f.WF-(wY-1))):
  ubm Q wY<=19169679607:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476660:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (hexc:(excTwo f).card<=289412)
  (wt:ubm Q wY+2*743*(regular f).card<=weight f+1652*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 1652<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 1486 else 0))
  (gapHi:G_val f.WF f.k Az<83301):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3766:ℤ)*((Az.card:ℤ)-(A:ℤ))<=547997815:=by
 classical
 have site (i:I):
   (7532:ℤ)+(if i∈three f then (2130:ℤ) else 0)+(if i∈excTwo f then (1418:ℤ) else 0)+1652*(2*(f.k i:ℤ)-1) <=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 743 else 0) (if i∈three f then 1065 else 0)
   (if i∈excTwo f then 709 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+1486*((regular f).card:ℤ) <=
   2*(3766*1476660+743*((regular f).card:ℤ)+1065*((three f).card:ℤ)+709*((excTwo f).card:ℤ))-1+1652*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(3766*1476660+743*(regular f).card+1065*(three f).card+709*(excTwo f).card):=
   (fun r t e=> (by omega:1<=2*(3766*1476660+743*r+1065*t+709*e))) _ _ _
  have hW:(weight f:ℤ)=2*(3766*1476660+743*((regular f).card:ℤ)+1065*((three f).card:ℤ)+709*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476660:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=83300:=by omega
 have hEC:((excTwo f).card:ℤ)<=289412:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(3766:ℤ)*((Az.card:ℤ)-(1476660:ℕ))<=(547997815:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 3766 0 +
   (count f.k 1:ℤ)*localCost q T H 3766 1 +
   (exceptionalCount f:ℤ)*localCost q T H 4475 2 +
   ((regular f).card:ℤ)*localCost q T H 4509 2 +
   (count f.k 3:ℤ)*localCost q T H 4831 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 3766 0 else 0) +
   (if i∈s1 then localCost q T H 3766 1 else 0) +
   (if i∈s2e then localCost q T H 4475 2 else 0) +
   (if i∈s2r then localCost q T H 4509 2 else 0) +
   (if i∈s3 then localCost q T H 4831 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  .have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   .have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   .have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  .have nr:=notreg (by decide);have ne:=notexc (by decide)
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
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 /\
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=4509/\missDepth f i=743:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 .simp[primaryDepth,h,nt,ne]
 .simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=709:=by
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
  primaryDepth f i<=6283:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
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
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=288974477*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5671510):
  wf<=2*(3766*1476660+743*r+1065*t+709*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(11306+1652)+h*1652<=288974477*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(11306+1652-5)+h*1651<=288974477*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=6283):
  q*(1652+2*pd)<=288974477*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=6283):
  q*(1651+2*(pd-k))<=288974477*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=288974477*q+1652*H):d<=289043861*q:=by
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
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=288974477*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card<=289412:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  omega
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(11306+1652)+1652*d.natDegree<=weight f:=by
  have:=pass.1;rw[<- hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476660:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(11306+1652-5)+1651*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(11306+1652)+h*1652<=T+1:=ugw hq height hseed
 have cr:q*(11306+1652-5)+h*1651<=T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 1652 q T 11306 d.natDegree h 1 <=
   2*(Fintype.card (GradedSlots wY (weight f) 1652 q T 11306 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 1652 q T 11306 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 1651 q (T-H) 11302 d.natDegree h):ℤ) <=
   rectangleDimension 1048575 (weight f-f.WF) 1651 q (T-H) 11302 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 1651 q (T-H) 11302 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 1652 q T 11306 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 1651 q (T-H) 11302 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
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
 have budget:rectangleDimension 1048575 (weight f-f.WF) 1651 q (T-H) 11302 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 4509 1652 743 11306)*((T:ℤ)+1652*H+1) +
    (exceptionalCount f:ℤ)*(3347898*((T:ℤ)+1)+26256550853*H)-
    ((udc f).card:ℤ)*1673949*((T:ℤ)+1)) <
   rectangleDimension 1048575 (weight f) 1652 q T 11306 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 4509 1652 743 11306 (T+1652*H)):ℤ) =
   (feeRows 4509 1652 743 11306:ℤ)*((T:ℤ)+1652*H+1):=by
  rw[ubo.card_tests 4509 1652 743 11306 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=tail_debt f T H hT
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1652 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 4509 1652 743 11306 (T+1652*H)) +
    Fintype.card (ud2 ↥(excTwo f) 1652 12958 T H (fun _=> 709)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 1651 q (T-H) 11302 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1652 q T 11306 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1651 q (T-H))) +
    Fintype.card (ud7 ↥(excTwo f) 1652 12958 T H (fun _=> 709) (fun i=>upz f i)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(excTwo f)->I:=Subtype.val
 have emem (i:↥(excTwo f)):e i∈excTwo f:=i.property
 have eonto (i:I) (hi:i∈excTwo f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(excTwo f)):∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 (upz f (e i)) H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Fibre K)^r*L:=by
  unfold upz
  split
  .rename_i hi
   exact uxN f le_rfl _ hi
  exact ⟨3,by decide,exc_tail f le_rfl (e i) (emem i)⟩
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 1652 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 1652 743 11306 (T+1652*H))) +
    Fintype.card (ud2 ↥(excTwo f) 1652 12958 T H (fun _=> 709)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1651 q (T-mixed q f.F) 11302 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 1652 q T 11306 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1651 q (T-H))) +
    Fintype.card (ud7 ↥(excTwo f) 1652 12958 T H (fun _=> 709) (fun i=>upz f i)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 1652 743 11306 (T+1652*H))) =
    (regular f).card*Fintype.card (ubo.Tests 4509 1652 743 11306 (T+1652*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 1651 q (T-mixed q f.F) 11302 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 1651 q (T-H) 11302 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(743:ℕ)=743:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\743=missDepth f i)\/(∃ j,e j=i/\709=missDepth f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  .simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uti
  (J:=11306) (JB:=12958) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 743 f.k (primaryDepth f) (missDepth f)
  (fun _=> 743) (fun _=> 709) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun i=>upz f (e i)) (fun i=> by unfold upz;split <;> decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=289043861*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=289412:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=19169679607:=ufw hi hcharge wt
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
    2*(3766:ℤ)*((Az z).card-(A:ℤ))<=547997815:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 3766 17914 (289043861*q) 19169679607 547997815
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end ProximityPrize.SubmissionBinaryLower.uAC4
