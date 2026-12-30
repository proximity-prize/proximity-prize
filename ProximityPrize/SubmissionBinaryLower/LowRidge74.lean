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
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ueX (uj1)
private theorem Kj:PU 1048575 3386 19391 3387=![5737578,12951626072,0,13580744832634364,34491696688683125969,0,0,0]:=
 AGC (by decide+kernel)
private theorem Jrw:PU 1048575 3386 19391 19391=![59935124,630180382694,0,660791296564650022,8618232797619297692291,0,0,0]:=AGB Kj (by decide+kernel)
private theorem Jrx:PU 1048575 3386 19391 19392=![59938510,630246040620,0,660860143818674667,8619567814722089583486,0,0,0]:=AG9 Jrw (by decide+kernel)
theorem ufc:PU 1048575 3386 19391 22778=![65671008,747877854432,6472945094,784205910046433184,11154472122684132192864,143106555039577206231,136477191881184,10960313563430]:=AI6 Jrx (by decide+kernel)
private theorem K8:PU 1048575 3385 19387 3386=![5734191,12940157690,0,13568719379712905,34450978505091065795,0,0,0]:=
 AGC (by decide+kernel)
private theorem Jjv:PU 1048575 3385 19387 19388=![59908962,629801191682,0,660393686420616080,8611694452033206301190,0,0,0]:=AGB K8 (by decide+kernel)
private theorem Jjw:PU 1048575 3385 19387 22772=![65638074,747338698622,6467212596,783640564831530500,11144030986278181568540,142949302492577406810,136327224004392,10947373405740]:=AI6 Jjv (by decide+kernel)
theorem ufa:PU 1048575 3385 19387 22773=![65638074,747338698622,6467212596,783640564831530500,11144030986278181568540,142949302492577406810,136327224004392,10947373405740]:=AG9 Jjw (by decide+kernel)
def BL9 (q:ℕ):AQc:=
 ⟨true,1026,10781678134,210,133,427952,10540533099,(if q=1 then 21320114081 else 37371077666),0,0⟩
theorem B1K (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 6606 32935 35377387217 281017683 q (563420845*q)
   (5939900000000000000*q) (BL9 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem Mql:Qc 6606 3386=116396657032/\Sv 6606 3386=656353488886926:=
 ubt.O3 (by decide+kernel)
theorem Mqj:Qc 6605 3385=116330649880/\Sv 6605 3385=655859372711495:=
 ubt.O3 (by decide+kernel)
theorem Mqk:Qc 6606 3385=116369648301/\Sv 6606 3385=656154814980030:=
 ubt.O3 (by decide+kernel)
theorem Mqi:Qc 6604 3385=116291658230/\Sv 6604 3385=655564019887870:=
 ubt.O3 (by decide+kernel)
theorem Mqz:Qc 7889 3386=172023063211/\Sv 7889 3386=1113993360667349:=
 ubt.O3 (by decide+kernel)
theorem Mqy:Qc 7887 3385=171886435893/\Sv 7887 3385=1112816945986377:=
 ubt.O3 (by decide+kernel)
theorem Mqo:Qc 7717 3386=163918609917/\Sv 7717 3386=1043059049304553:=
 ubt.O3 (by decide+kernel)
theorem Mqn:Qc 7714 3385=163739906375/\Sv 7714 3385=1041536954620510:=
 ubt.O3 (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ut2
namespace ProximityPrize.SubmissionBinaryLower.ut2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def AA7 (n₀ LG Lc E N:ℤ):ℤ:=
 24890923951-2566*(n₀+LG)-344*Lc-2566*E+0*N
def tW (q T H m k:ℕ):ℤ:=
 (Qc m 3386:ℤ)*(T+1)-q*(Sv m 3386) -
  ((Qc (m-k) 3385:ℤ)*((T:ℤ)-H+1)-q*(Sv (m-k) 3385))
def AgX (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=563278633*q
 (W+1)*((T+1)*65671008-q*747877854432-h*6472945094) -
  (T+1)*784205910046433184+q*11154472122684132192864+h*143106555039577206231 -
  MW*((T+1)*6472945094-q*136477191881184-h*10960313563430)
def AgV (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=563278633*q
 (W-WF+2)*((T-H+1)*65638074-q*747338698622-h*6467212596) -
  (T-H+1)*783640564831530500+q*11144030986278181568540+h*142949302492577406810 -
  MW*((T-H+1)*6467212596-q*136327224004392-h*10947373405740)
def Baw (q H:ℕ) (n₀ LG Lc ABk E N:ℤ):ℤ:=
 let T:ℕ:=563278633*q
 n₀*tW q T H 6606 0+
 LG*tW q T H 6606 1+
 (E-N)*tW q T H 6606 2+
 N*tW q T H 6606 2+
 ABk*tW q T H 7889 2+
 Lc*tW q T H 7717 3+
 ABk*((AEF 7889 3386 1283 19391)*((T:ℤ)+3386*H+1)-305612782383*q)+
 N*(0*((T:ℤ)+1)+0*H)
def ACW (q H h:ℕ) (t n₀ LG Lc E MW N:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E N
 AgX q h W MW-AgV q H h W (t+5242874) MW -
  2*Baw q H n₀ LG Lc (2097152-n₀-LG-Lc-E) E N
def udx (q:ℕ) (t n₀ LG Lc E MW N:ℤ):Prop:=
 1048575*22777+3386*MW<=AA7 n₀ LG Lc E N/\
 1048575*22772+3385*MW<=AA7 n₀ LG Lc E N-(t+5242874)/\
 0<ACW q (5*q) 0 t n₀ LG Lc E MW N/\
 0<ACW q (37*q) 0 t n₀ LG Lc E MW N/\
 0<ACW q (37*q) (32*q) t n₀ LG Lc E MW N
attribute [local irreducible] Qc Sv in
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW N:ℤ)
  (hz:0<=MW) (ht:0<=t) (r:Ha6 t n₀ LG Lc E MW):
  udx q t n₀ LG Lc E MW N:=by
 obtain ⟨_,vK,r0,r1,r2,r3,r4,r5⟩:=r
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold AA7;linarith only[vK,ht]
 .unfold AA7;linarith only[vK,hz]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[ACW,AA7,AgX,AgV,Baw,tW,AEF,
    Mql.1,Mql.2,Mqj.1,Mqj.2,Mqk.1,Mqk.2,Mqi.1,Mqi.2,Mqz.1,Mqz.2,Mqy.1,Mqy.2,Mqo.1,Mqo.2,Mqn.1,Mqn.2]<;>
   linarith only[r0,r1,r2,r3,r4,r5]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=37*q) (AYG:h+5*q<=H)
  (t n₀ LG Lc E MW N:ℤ) (pass:udx q t n₀ LG Lc E MW N):
  0<ACW q H h t n₀ LG Lc E MW N:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0<ACW q (5*q) 0 t n₀ LG Lc E MW N:=c0
 have p1:0<ACW q (37*q) 0 t n₀ LG Lc E MW N:=c1
 have p2:0<ACW q (37*q) (32*q) t n₀ LG Lc E MW N:=c2
 have eq:32*(q:ℤ)*ACW q H h t n₀ LG Lc E MW N=
   (37*(q:ℤ)-H)*ACW q (5*q) 0 t n₀ LG Lc E MW N+
   ((H:ℤ)-5*q-h)*ACW q (37*q) 0 t n₀ LG Lc E MW N+
   (h:ℤ)*ACW q (37*q) (32*q) t n₀ LG Lc E MW N:=by
  unfold ACW AgX AgV Baw tW;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=37*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! KG
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=32*(q:ℤ)) KG
 rcases (show 0<37*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
end ProximityPrize.SubmissionBinaryLower.ut2
namespace ProximityPrize.SubmissionBinaryLower.ut2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem CWV (wf:ℕ) (k:I->ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) -∑ i∈Az,ucU.charge (k i)=VJ wf k Az:=by
 classical
 have ACa:(∑ i∈Az,ucU.charge (k i))=
   (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card+
    5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0)+
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold VJ
 rw[ACa]
 ring
noncomputable def AH6 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 Finset.univ.filter fun i:I=>f.k i=2/\yY f i
theorem ue9 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):
  (AH6 f).card=(uc1.BO0 f).card:=rfl
theorem ud4 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):
  (AH6 f).card=VF f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (yY f)
 have s:B.filter (fun i=>¬yY f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (yY f)=AH6 f:=by unfold B AH6;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:VF f=B.card-(regular f).card:=rfl
 omega
theorem uoc {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):oX f ⊆ AH6 f:=by
 intro i hi
 obtain ⟨k,ex,_⟩:=ukj.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩
theorem u87 (AQi n:ℕ):
   (∑ j∈Finset.range n,(((AQi:ℤ)+2*j+1)))=(n:ℤ)*(AQi+n):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
theorem u86 (AQi AQ5 n:ℕ):
   (∑ j∈Finset.range n,((AQi:ℤ)+2*j+1)*(AQ5+1+6*(j:ℤ)))=
     (n:ℤ)*(AQi+n)*(AQ5+1)+(n:ℤ)*(n-1)*(3*(AQi:ℤ)+1+4*n):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
theorem u82 (AQi AQ5:ℕ) (hj:1<=AQ5) {U:Type} (E:Finset U) (T H:ℕ) (ht:H<=T) (b:ℕ) (cost extra:ℤ)
 (cs:(b:ℤ)*(AQi+b)=cost) (es:(b:ℤ)*(AQi+b)*(AQ5+1)+(b:ℤ)*(b-1)*(3*(AQi:ℤ)+1+4*b)=extra):
  (Fintype.card (ud2 ↥(E) AQi AQ5 T H (fun _=>b)):ℤ) -
   Fintype.card (ud7 ↥(E) AQi AQ5 T H (fun _=>b) (fun _=>1))<=
   ((E).card:ℤ)*(cost*((T:ℤ)+1)+extra*H):=by
 have single:
   (∑ i:Fin b,(((ugH AQi AQ5 T H i.val).card:ℤ)-(ugN AQi AQ5 T H 1 i.val).card))<=
    cost*((T:ℤ)+1)+extra*H:=by
  have c:(∑ j∈Finset.range b,((AQi:ℤ)+2*j+1))=cost:=by rw[u87,cs]
  have d:(∑ j∈Finset.range b,((AQi:ℤ)+2*j+1)*(AQ5+1+6*(j:ℤ)))=extra:=by rw[u86,es]
  rw[<-c,<-d,<-Fin.sum_univ_eq_sum_range,<-Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,Finset.sum_mul,<-Finset.sum_add_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[BMC,BMC]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=AQ5+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have h0:0<=((AQi:ℤ)+2*(i:ℕ)+1)*H:=by positivity
  linarith only[h0]
 have all:=(mul_le_mul_of_nonneg_left single (Int.ofNat_zero_le (E).card))
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,
   Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_sum,Nat.cast_mul]
 rw[Finset.sum_sub_distrib,mul_sub] at all
 exact all
theorem Bcj {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 ↥(oX f) 3386 22777 T H (fun _=>0)):ℤ) -
   Fintype.card (ud7 ↥(oX f) 3386 22777 T H (fun _=>0) (fun _=>1))<=
   ((oX f).card:ℤ)*(0*((T:ℤ)+1)+0*H):=by
 exact u82 3386 22777 (by decide) (oX f) T H ht 0 _ _ (by norm_num) (by norm_num)
noncomputable def weight {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 2*(6606*A+1283*(regular f).card+1111*(three f).card+0*(oX f).card)-1
noncomputable def lH {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 6606+(if i∈regular f then 1283 else 0)+(if i∈three f then 1111 else 0)+(if i∈oX f then 0 else 0)
noncomputable def AOV {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 (if i∈regular f then 1283 else 0)+(if i∈oX f then 0 else 0)
theorem uf1 (nr n₀ LG Lc E N:ℕ) (part:n₀+LG+Lc+nr+E=2097152):
  ((2*(6606*1476660+1283*nr+1111*Lc+0*N)-1:ℕ):ℤ)=
   AA7 n₀ LG Lc E N:=by
 have po:1<=2*(6606*1476660+1283*nr+1111*Lc+0*N):=by omega
 zify [po];unfold AA7;omega
theorem ugs {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (Az:Finset I) (many:A<=Az.card) (ACC:three f ⊆ Az):
  weight f<∑ i:I,if i∈Az then 2*lH f i else 2*AOV f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*lH f i else 2*AOV f i)=
    (if i∈Az then 2*6606 else 0)+
    (if i∈regular f then 2*1283 else 0)+
    (if i∈three f then 2*1111 else 0)+
    (if i∈oX f then 2*0 else 0):=by
  by_cases hA:i∈Az
  .by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈oX f<;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,lH]
  .have nt:i ∉ three f:=fun ht=>hA (ACC ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈oX f<;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,AOV]
 have ACa (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,ACa]
 unfold weight;have hA:A=1476660:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476660<=a)=>
  (by omega:2*(6606*1476660+1283*r+1111*t+0*e)-1<
   a*(2*6606)+r*(2*1283)+t*(2*1111)+e*(2*0)))
  Az.card (regular f).card (three f).card (oX f).card many
theorem BfO (k r t e l:ℕ) (hk:k<=3)
  (eq:ALw (6606+r+t+e) k 3386<=l+2*r):
  (2*6606:ℤ)+2*(t:ℤ)+2*(e:ℤ)+3386*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[ALw] at eq<;>omega
theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5671550) (h2:ne<=289412/\ nt<=96471)
  (h3:w+2*1283*nr<=2*(6606*1476660+1283*nr+1111*nt+0*ne)-1+3386*(wf-1048574)):
  w<=35377387217:=by
 have up:wf-1048574<=4622976:=Nat.sub_le_sub_right h1 1048574
 have AGG:1<=2*(6606*1476660+1283*nr+1111*nt+0*ne):=by linarith
 have AyQ:=Nat.sub_add_cancel AGG
 have hmul:=Nat.mul_le_mul_left 3386 up
 linarith only [h3,AyQ,hmul,h2.1,h2.2]
theorem ufw {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  (hi:f.WF<=5671550) (charge:(oX f).card<=289412/\ (three f).card<=96471)
  (wt:Vi Q wY+2*1283*(regular f).card<=weight f+3386*(f.WF-(wY-1))):
  Vi Q wY<=35377387217:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476660:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
theorem ufv {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  {Az:Finset I} (US:∀ i,f.k i<=3) (ACC:three f ⊆ Az) (BBB:(oX f).card<=289412)
  (wt:Vi Q wY+2*1283*(regular f).card<=weight f+3386*(f.WF-(wY-1)))
  (A0b:∀ i,ALw (lH f i) (f.k i) 3386<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 2566 else 0))
  (BbC:VJ f.WF f.k Az<82995):
  (Vi Q wY:ℤ) -
   (∑ i∈Az,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(6606:ℤ)*((Az.card:ℤ)-(A:ℤ))<=281017683:=by
 classical
 have site (i:I):
   (13212:ℤ)+(if i∈three f then (2222:ℤ) else 0)+(if i∈oX f then (0:ℤ) else 0)+3386*(2*(f.k i:ℤ)-1)<=
    YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
  have h:=BfO (f.k i) (if i∈regular f then 1283 else 0) (if i∈three f then 1111 else 0)
   (if i∈oX f then 0 else 0)
   (YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) (US i)
   (by simpa only [lH,mul_ite,mul_zero] using A0b i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have A0e:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ACC,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<-Finset.mul_sum] at A0e
 simp only[nsmul_eq_mul] at A0e
 have cg:VJ f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) -∑ i∈Az,ucU.charge (f.k i):=
  (CWV f.WF f.k Az).symm
 have B6E:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (US i)]
 rw[B6E] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(Vi Q wY:ℤ)+2566*((regular f).card:ℤ)<=
   2*(6606*1476660+1283*((regular f).card:ℤ)+1111*((three f).card:ℤ)+0*((oX f).card:ℤ))-1+3386*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have AGG:1<=2*(6606*1476660+1283*(regular f).card+1111*(three f).card+0*(oX f).card):=
   (fun r t e=>(by omega:1<=2*(6606*1476660+1283*r+1111*t+0*e))) _ _ _
  have hW:(weight f:ℤ)=2*(6606*1476660+1283*((regular f).card:ℤ)+1111*((three f).card:ℤ)+0*((oX f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476660:=rfl;rw[hA];zify [AGG]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82994:=by omega
 have hEC:((oX f).card:ℤ)<=289412:=by exact_mod_cast BBB
 have Bx5:(0:ℤ)<=((Az ∩ oX f).card:ℤ):=by positivity
 change _-_+2*(6606:ℤ)*((Az.card:ℤ)-(1476660:ℕ))<=(281017683:ℕ)
 push_cast at A0e hG ⊢;linarith only[wI,A0e,hG,hEC,Bx5]
theorem ugm {Kc Kl:I->K} {q:ℕ}
  (f:Model Kc Kl q) (T H:ℕ) (US:∀ i,f.k i<=3):
  (∑ i:I,tW q T H (lH f i) (f.k i))=
   (count f.k 0:ℤ)*tW q T H 6606 0+
   (count f.k 1:ℤ)*tW q T H 6606 1+
   ((VF f:ℤ)-(oX f).card)*tW q T H 6606 2+
   ((oX f).card:ℤ)*tW q T H 6606 2+
   ((regular f).card:ℤ)*tW q T H 7889 2+
   (count f.k 3:ℤ)*tW q T H 7717 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=AH6 f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have AoV:∀ i:I,
   tW q T H (lH f i) (f.k i)=
   (if i∈s0 then tW q T H 6606 0 else 0)+
   (if i∈s1 then tW q T H 6606 1 else 0)+
   (if i∈s2e then tW q T H 6606 2 else 0)+
   (if i∈oX f then tW q T H 6606 2 -tW q T H 6606 2 else 0)+
   (if i∈s2r then tW q T H 7889 2 else 0)+
   (if i∈s3 then tW q T H 7717 3 else 0):=by
  intro i;have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ AH6 f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉AH6 f):i∉oX f:=fun hi=>ne (uoc f hi)
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,lH]
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,lH]
  .have nt:=notthree (by decide)
   by_cases hex:yY f i
   .have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈AH6 f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈oX f<;>simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,lH,hx]<;>ring
   .have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ AH6 f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,lH]
  .have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,lH]
 simp only[AoV,Finset.sum_add_distrib,<-Finset.sum_filter,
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
theorem ueH {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (h:i∈regular f):f.k i=2/\
  yN (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\lH f i=7889/\AOV f i=1283:=by
 have AQS:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (AQS.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ oX f:=fun he=>AQS.2 (Finset.mem_filter.mp (uoc f he)).2.2
 refine ⟨AQS.1,AQS.2,?_,?_⟩
 .simp[lH,h,nt,ne]
 .simp[AOV,h,ne]
theorem BK2 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (h:i∈oX f):f.k i=2/\yY f i/\AOV f i=0:=by
 have AQS:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 AQS.2
 exact ⟨AQS.1,AQS.2,by simp[AOV,nr,h]⟩
theorem B09 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):
  lH f i<=9728:=by
 unfold lH;split_ifs<;>omega
theorem ugn {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (US:∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+VF f=2097152/\
  (three f).card=count f.k 3:=by
 classical
 have Bzs:=ucg.Cib (Finset.univ:Finset I) f.k US (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.AsL,mul_one] at Bzs
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at Bzs
 have Ctr:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:VF f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ Bzs Ctr hec
theorem B89 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] AH6 regular three count VF
theorem DPz {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=563278633*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugy {wf r t e:ℕ} (h:wf<=5671550):
  wf<=2*(6606*1476660+1283*r+1111*t+0*e)-1:=by omega
theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(19391+3386)+h*3386<=563278633*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(19391+3386-5)+h*3385<=563278633*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem CiO {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=9728):
  q*(3386+2*pd)<=563278633*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=9728):
  q*(3385+2*(pd-k))<=563278633*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=563278633*q+3386*H):d<=563420845*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugk {AT4 B1v:ℕ} (h:AT4=B1v) (w s q T J d h₀:ℕ):
  Fintype.card (AJh w AT4 s q T J d h₀)=
  Fintype.card (AJh w B1v s q T J d h₀):=by cases h;rfl
theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
  (oY:∀j,a j=b):
  (∑j,Fintype.card (ubo.ARz (a j) s v J q T))=
  n*Fintype.card (ubo.ARz b s v J q T):=by
 simp only[oY,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
end ProximityPrize.SubmissionBinaryLower.ut2
namespace ProximityPrize.SubmissionBinaryLower.ut2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ugZ {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (BBB:(oX f).card<=289412)
  (K7:UT q f.F<=37*q)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree (oX f).card):
  AFe Kc Kl q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 classical
 let H:=UT q f.F
 let h:=AND d
 let T:=563278633*q
 have height:H<=42*q:=Wv.height
 have hT:H<=T:=DPz hq height
 have AYG:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) AYG
 obtain ⟨part,h3⟩:=ugn f US
 have A1n:(weight f:ℤ)=AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f) (oX f).card:=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 have BXQ:1048575*(19391+3386)+3386*d.natDegree<=weight f:=by
  have:=pass.1;rw[<-A1n] at this;exact_mod_cast this
 have BSF:f.WF<=weight f:=by
  unfold weight;have hA:A=1476660:=rfl;rw[hA]
  exact ugy hi
 have Bfk:1048575*(19391+3386-5)+3385*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<-A1n] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub BSF];linarith only[this]
 have sr:q*(19391+3386)+h*3386<=T+1:=ugw hq height AYG
 have cr:q*(19391+3386-5)+h*3385<=T-H+1:=ugv hq height AYG
 have A15:AhM 1048575 (weight f) 3386 q T 19391 d.natDegree h 1<=
   2*(Fintype.card (AJh wY (weight f) 3386 q T 19391 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 3386 q T 19391 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using BXQ) sr).1
 have ByK:2*(Fintype.card (AJh wY (weight f-f.WF) 3385 q (T-H) 19387 d.natDegree h):ℤ)<=
   AhM 1048575 (weight f-f.WF) 3385 q (T-H) 19387 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 3385 q (T-H) 19387 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using Bfk) cr).2
 have se:AhM 1048575 (weight f) 3386 q T 19391 d.natDegree h 1=AgX q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[AgX,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:AhM 1048575 (weight f-f.WF) 3385 q (T-H) 19387 d.natDegree h 2=AgV q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub BSF,Nat.cast_sub hT]
  dsimp only[AgV,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo K7 AYG _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(VF f:ℤ):=
  CiO part
 have BXD (i:I):tW q T H (lH f i) (f.k i)=
   (Fintype.card (sS (lH f i) 3386 q T):ℤ) -
    Fintype.card (sS (lH f i-f.k i) 3385 q (T-H)):=by
  have hd:=B09 f i
  have r1:q*(3386+2*lH f i)<=T+1:=ugp hq hd
  have r2:q*(3385+2*(lH f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (lH f i) 3386 q T r1
  have b:=udb (lH f i-f.k i) 3385 q (T-H) r2
  unfold tW;zify [hT] at a b;linarith only[a,b]
 have budget:AhM 1048575 (weight f-f.WF) 3385 q (T-H) 19387 d.natDegree h 2+
   2*((∑ i,tW q T H (lH f i) (f.k i))+
    ((regular f).card:ℤ)*((AEF 7889 3386 1283 19391)*((T:ℤ)+3386*H+1)-305612782383*q)+
    ((oX f).card:ℤ)*(0*((T:ℤ)+1)+0*H))<
   AhM 1048575 (weight f) 3386 q T 19391 d.natDegree h 1:=by
  rw[se,ce,ugm f T H US]
  unfold ACW Baw at pos;rw[<-A1n,<-hnr] at pos
  have Bx6:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[Bx6] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[BXD] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.ARz 7889 3386 1283 19391 q (T+3386*H)):ℤ)=
   (AEF 7889 3386 1283 19391:ℤ)*((T:ℤ)+3386*H+1)-305612782383*q:=by
  have hc:q*(19391+4*3386)<=T+3386*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 7889 3386 1283 19391 q (T+3386*H) (by decide) (by decide) hc
  have tm:ubo.usd 7889 3386 1283 19391=1833676694298:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.ARz 7889 3386 1283 19391 q (T+3386*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [AEF] at ct ⊢
  linarith only[ct]
 have td:=Bcj f T H hT
 have Bco:
   (∑ i,Fintype.card (sS (lH f i) 3386 q T))+
    (regular f).card*Fintype.card (ubo.ARz 7889 3386 1283 19391 q (T+3386*H))+
    Fintype.card (ud2 ↥(oX f) 3386 22777 T H (fun _=>0))+
    Fintype.card (AJh wY (weight f-f.WF) 3385 q (T-H) 19387 d.natDegree h)<
   Fintype.card (AJh wY (weight f) 3386 q T 19391 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 3385 q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 3386 22777 T H (fun _=>0) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[A15,ByK,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(oX f)->I:=Subtype.val
 have emem (i:↥(oX f)):e i∈oX f:=i.property
 have eonto (i:I) (hi:i∈oX f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have B6c (i:↥(oX f)):∃ r:ℕ,r<=5/\∃ L:AEG K,L≠0/\Bounds L 0 1 H/\
    (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=
       (Polynomial.X:AEG K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using B6c
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have Bcn:
   (∑ i,Fintype.card (sS (lH f i) 3386 q T))+
    (∑ j,Fintype.card (ubo.ARz (lH f (r j)) 3386 1283 19391 q (T+3386*H)))+
    Fintype.card (ud2 ↥(oX f) 3386 22777 T H (fun _=>0))+
    Fintype.card (AJh wY (weight f-AAE wY f.F) 3385 q (T-UT q f.F) 19387 d.natDegree h)<
   Fintype.card (AJh wY (weight f) 3386 q T 19391 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 3385 q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 3386 22777 T H (fun _=>0) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.ARz (lH f (r j)) 3386 1283 19391 q (T+3386*H)))=
    (regular f).card*Fintype.card (ubo.ARz 7889 3386 1283 19391 q (T+3386*H)):=by
   exact ugx (fun j=>lH f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (AJh wY (weight f-AAE wY f.F) 3385 q (T-UT q f.F) 19387 d.natDegree h)=
    Fintype.card (AJh wY (weight f-f.WF) 3385 q (T-H) 19387 d.natDegree h):=
   ugk (congrArg (weight f -·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact Bco
 have cover (i:I) (hi':i∈regular f):∃ j,r j=i/\(1283:ℕ)=1283:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have Ya (i:I) (non:AOV f i≠0):
   (∃ j,r j=i/\1283=AOV f i)\/(∃ j,e j=i/\0=AOV f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈oX f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 f i he).2.2.symm⟩
  .simp[AOV,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
 obtain ⟨Q,E,proper,AjB,ec,sc,wt,A0b,BRB⟩:=G2n
  (J:=19391) (JB:=22777) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) 1283 f.k (lH f) (AOV f)
  (fun _=>1283) (fun _=>0) er cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>1) (fun _=>by decide) Ln er5 Lb Lf (fun j=>(BK2 f (e j) (emem j)).2.1) Bcn
 have ByS:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.AsL] at this;exact this
 rw[Fintype.card_fin] at ec
 have ZJ:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul ByS height)
 have upper:∀ j a,((Q.coeff j).coeff a).natDegree<=563420845*q:=fun j a=>
  ugt hq height (sc j a)
 have Bc0:(oX f).card<=289412/\ (three f).card<=96471:=⟨BBB,n3⟩
 have qw:Vi Q wY<=35377387217:=ufw hi Bc0 wt
 have ACC (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<-dz.ARs];apply dz.BO1 i;rw[dz.orders];exact B89 f hi'
 have roots:∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.Azg
  have root:ABm (ZG f.F z) (P z)=0:=by
   rw[<-dz.message,<-dz.AV0];unfold ubY.Mt.F;exact dz.D.A1m
  have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
   rw[ubx.udz,<-dz.ARs,dz.BR9,dz.message,dz.Atw]
  have many:A<=(Az z).card:=dz.ARs ▸ dz.D.A5a
  exact BRB z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root SP
   (ugs f (Az z) many (ACC z hzS))
 have AsM (z:K) (hz:z∈S \ E):
   (Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(6606:ℤ)*((Az z).card-(A:ℤ))<=281017683:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv US (ACC z hzS) BBB wt A0b (O1 z hzS)
 let cost:=5939900000000000000*q
 have AOE:AaN Kc Kl q (S \ E) P Az cost:=
  AaN.lineOrder Q 6606 32935 (563420845*q) 35377387217 281017683
   (BL9 q) (B1K q hq) proper AjB upper qw roots AsM
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left ZJ cost
end ProximityPrize.SubmissionBinaryLower.ut2
namespace ProximityPrize.SubmissionBinaryLower.uAnu
open ucg (count)
open uAYd (IDt Jji)
open ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt uf8 uck ucK ucU
open ucZ BinaryWeightedMultiplicity BCHKSSubstitutionVanish ucT.Weighted
open u1T (A)
open ubx (ufs Tg)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 3600000
private abbrev m:ℕ:=1110
private abbrev s:ℕ:=799
private abbrev W:ℕ:=3278185199
private abbrev FKl:ℕ:=5*wY-1
private abbrev FKj:ℕ:=5872020
private abbrev At1 (q:ℕ):ℕ:=q*max (W/(wY-1)) (s+2*m)
private abbrev B:ℕ:=(W+s*(FKj-(wY-1)))/wY
private abbrev Daf (q:ℕ):ℕ:=(s+1)*(1902+q)+At1 q
open ueS
set_option maxRecDepth 8000
private theorem K2:udw wY W s=1570397548680550/\ BK5 wY W s=2013387879841719500:=by
 rw[Bjv,B1J];decide+kernel
private theorem K3:udw wY (W-5477874) (s-1)=1563015716549707/\ BK5 wY (W-5477874) (s-1)=2000712242009378870:=by
 rw[Bjv,B1J];decide+kernel
private theorem K4:udw wY (W-5494874) (s-1)=1562997233172207/\ BK5 wY (W-5494874) (s-1)=2000679893894278870:=by
 rw[Bjv,B1J];decide+kernel
private theorem unE:Qc m s=716208995/\ Sv m s=746240447170:=
 O3 (by decide+kernel)
private theorem u7i:Qc (m-0) (s-1)=715543874/\ Sv (m-0) (s-1)=745243112221:=
 O3 (by decide+kernel)
private theorem u7j:Qc (m-1) (s-1)=714090005/\ Sv (m-1) (s-1)=743276902390:=
 O3 (by decide+kernel)
private theorem ump:Qc (m-2) (s-1)=712637733/\ Sv (m-2) (s-1)=741314234705:=
 O3 (by decide+kernel)
private theorem umL:Qc (m-3) (s-1)=711187058/\ Sv (m-3) (s-1)=739355105972:=
 O3 (by decide+kernel)
private theorem IAH {q:ℕ} (hq:q=1\/q=2):
  max (Daf q:ℚ) (u1T.uhQ q B (Daf q))<=
   if q=1 then 3000000000000000000 else 3000000000000000000:=by
 rcases hq with rfl | rfl<;>decide+kernel
attribute [local irreducible] Polynomial.resultant in
private theorem JrQ {L:Type} [Field L] [CharP L 2]
  (F G:Wa (Polynomial L)) (d q H U D:ℕ)
  (hf:UT q F<=H) (hg:UT q G<=H+D) (hu:H<=U) (j a:ℕ):
  (((resultant F G 1 d).coeff j).coeff a).natDegree<=(d+1)*U+D:=by
 let p:=((resultant F G 1 d).coeff j).coeff a
 change p.natDegree<=_
 by_cases zero:p=0
 .rw[zero,Polynomial.natDegree_zero]
  exact Nat.zero_le _
 have ne:p.coeff p.natDegree≠0:=by
  rw[coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr zero
 have hh:=ubo.uv9 F G q H (H+D) d hf hg a j p.natDegree ne
 simp only[zero_mul,zero_add,one_mul] at hh
 have hb:p.natDegree<=(d+1)*H+D:=by
  rw[Nat.add_mul,one_mul]
  clear * - hh
  omega
 exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)
def A5Z (AUl AQi q H:ℕ):ℤ:=
 ArJ wY W s q (H+At1 q)-ArJ wY (W-AQi) (s-1) q (At1 q)-
  ((N:ℤ)-(AUl:ℤ))*(AWo m s q (H+At1 q)-AWo (m-2) (s-1) q (At1 q))-
  (AUl:ℤ)*(AWo m s q (H+At1 q)-AWo (m-3) (s-1) q (At1 q))
private def umX (q:ℕ):ℤ:=if q=1 then 2578586859 else 5155721446
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
private theorem Jrz {q H:ℕ} (AUl AQi h₀:ℕ) (AE9:ℤ) (start:0<A5Z AUl AQi q ((h₀*q+1))+(AE9:ℤ)*umX q)
  (hq:q=1\/q=2) (high:(h₀*q+1)<=H):
  0<A5Z AUl AQi q H+(AE9:ℤ)*umX q:=by
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*Qc m s
 have nonnegative:0<=slope:=by dsimp only[slope];rw[K2.1,unE.1];decide+kernel
 have Ih0:A5Z AUl AQi q H+(AE9:ℤ)*umX q=A5Z AUl AQi q ((h₀*q+1))+(AE9:ℤ)*umX q+slope*((H:ℤ)-((h₀*q+1):ℕ)):=by
  unfold A5Z slope ArJ AWo
  push_cast
  ring
 rw[Ih0]
 exact add_pos_of_pos_of_nonneg start
  (mul_nonneg nonnegative (sub_nonneg.mpr (by exact_mod_cast high)))
private theorem Joi {q j:ℕ} (hq:q=1\/q=2) (hj:j<=3):
  AWo (m-2) (s-1) q (At1 q)-AWo (m-j) (s-1) q (At1 q)<=
   (if j=3 then umX q else 0)
   -(if j=0 then 2*umX q else 0)-(if j=1 then umX q else 0):=by
 rcases hq with rfl|rfl<;>interval_cases j<;>
  simp only[AWo,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2]<;>decide+kernel
private theorem uw2 {q H WF:ℕ} (AE9:ℤ) (AQi:ℕ)
  (start:0<A5Z 0 AQi q (37*q+1)+(AE9:ℤ)*umX q)
  (hq:q=1\/q=2) (high:37*q+1<=H) (wf:AQi<=WF) (k:I->ℕ) (hk:∀ i,k i<=3)
  (short:AE9+((Finset.univ.filter fun i=>k i=3).card:ℤ)<=
   2*((Finset.univ.filter fun i=>k i=0).card:ℤ)+(Finset.univ.filter fun i=>k i=1).card):
  (∑ i,(AWo (mult m 0 (k i)) s q (H+At1 q)-
   AWo (mult m 0 (k i)-k i) (s-1) q (H+At1 q-H)))<
   ArJ wY W s q (H+At1 q)-ArJ wY (W-WF) (s-1) q (H+At1 q-H):=by
 have ht:H+At1 q-H=At1 q:=by omega
 have mi (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,mi]
 let a:=AWo m s q (H+At1 q)-AWo (m-2) (s-1) q (At1 q)
 let c:=umX q
 have cp:0<=c:=by rcases hq with rfl|rfl<;>decide+kernel
 have site (i:I):
   AWo m s q (H+At1 q)-AWo (m-k i) (s-1) q (At1 q)<=
    a+(if k i=3 then c else 0)-(if k i=0 then 2*c else 0)-(if k i=1 then c else 0):=by
  have hh:=Joi hq (hk i)
  dsimp only[a,c]
  linarith only[hh]
 have total:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i (_:i∈(Finset.univ:Finset I))=>site i)
 conv_rhs at total=>
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
   <-Finset.sum_filter,<-Finset.sum_filter,<-Finset.sum_filter]
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at total
 have JgP:=mul_le_mul_of_nonneg_right short cp
 have bound:(∑ i:I,(AWo m s q (H+At1 q)-AWo (m-k i) (s-1) q (At1 q)))<=
   (N:ℤ)*a-(AE9:ℤ)*c:=by
  linarith only[total,JgP]
 have EzP:q*((W-AQi)/(wY-1))<=At1 q+1:=
  ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W AQi))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
 have CxA:=IDt (w:=wY) (xWt:=W-WF) (yWt:=W-AQi) (d:=s-1) (q:=q) (T:=At1 q)
  (by decide) (Nat.sub_le_sub_left wf W) EzP
 have AN3:=Jrz 0 AQi 37 AE9 start hq high
 unfold A5Z at AN3
 dsimp only[a,c] at bound
 push_cast at AN3
 linarith only[bound,CxA,AN3]
private theorem K5 {q:ℕ} (hq:q=1\/q=2):
  0<A5Z 0 5477874 q (37*q+1)+(46020:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,K3.1,K3.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
private theorem K6 {q:ℕ} (hq:q=1\/q=2):
  0<A5Z 0 5494874 q (37*q+1)+(36142:ℤ)*umX q:=by
 simp only[A5Z,ArJ,AWo,K2.1,K2.2,K4.1,K4.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide+kernel
attribute [local irreducible] ubx.uhQ Polynomial.resultant in
private theorem K9 {Kc Kl:I->K} {q:ℕ} (Dte:1<=q)
  (f:Model Kc Kl q) (AAq:wYZ q f.F<=1902)
  (μ σ weight B08 Eay:ℕ) (hi:f.WF<=Eay) (hs:1<=σ)
  (wc:q*(weight/(wY-1))<=B08+1) (mc:q*(σ+2*μ)<=B08+1)
  (load:(weight:ℤ)<2*(μ:ℤ)*A)
  (budget:let H:=UT q f.F
   (∑ i,(AWo (mult μ 0 (f.k i)) σ q (H+B08) -
    AWo (mult μ 0 (f.k i)-f.k i) (σ-1) q (H+B08-H)))<
   ArJ wY weight σ q (H+B08)-ArJ wY (weight-f.WF) (σ-1) q (H+B08-H))
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀z∈S,Nonempty (yK f z (P z) (Az z)))
  (cost:ℕ)
  (RA:max (((σ+1)*(1902+q)+B08:ℕ):ℚ)
    (u1T.uhQ q ((weight+σ*(Eay-(wY-1)))/wY) ((σ+1)*(1902+q)+B08))<=(cost:ℚ)):
  AaN Kc Kl q S P Az cost:=by
 classical
 let H:=UT q f.F
 let T:=H+B08
 have hH:H<=1902+q:=(G1Z q f.F).trans (by rw[f.slope,mul_one];omega)
 have ht:H<=T:=Nat.le_add_right _ _
 have tsub:T-H=B08:=by omega
 have AW3:q*(weight/(wY-1))<=T-H+1:=by rwa [tsub]
 have ELy i:q*(σ+2*mult μ 0 (f.k i))<=T-H+1:=by
  simpa only [tsub,mult,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using mc
 have IfX:(weight:ℤ)<(2*(μ:ℤ)+3*0)*A-0*(0-(-5*(N:ℤ))):=by simpa only [mul_zero,zero_mul,add_zero,sub_zero] using load
 obtain ⟨G,proper,gW,gT,_,AwS⟩:=M4Q (W:=weight) (s:=σ) (m:=μ) (d:=0) (A:=A)
  (by decide:1<wY) hs ht (Nat.zero_le μ)
  BinaryIRSProfile.domain (Tg Kc Kl q) (ubx.ugF Kc Kl q)
  f.k f.fc f.F f.eq f.fw rfl f.slope f.invariant f.irreducible f.BCh f.ord f.ATb
  AW3 ELy budget 0 (-5*(N:ℤ)) (N:ℤ) IfX
 let R:=resultant f.F G 1 σ
 have original:=uu4 f.F G wY f.WF weight 1 σ f.fw.le gW (by simpa using f.lower)
 have Cc0:Vi R wY<=weight+σ*(f.WF-(wY-1)):=by
  simpa only [R,Nat.one_mul] using original
 have vK:=Cc0.trans
  (Nat.add_le_add_left (Nat.mul_le_mul_left σ (Nat.sub_le_sub_right hi (wY-1))) weight)
 have rb:R.natDegree<=(weight+σ*(Eay-(wY-1)))/wY:=by
  have Img:R.coeff R.natDegree≠0:=by
   rw[coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr proper
  have wr:=ukg R wY R.natDegree Img
  apply (Nat.le_div_iff_mul_le (by decide:0<wY)).mpr
  rw[Nat.mul_comm]
  exact (Nat.le_add_left _ _).trans (wr.trans vK)
 have capR j a:((R.coeff j).coeff a).natDegree<=(σ+1)*(1902+q)+B08:=
  JrQ f.F G σ q H (1902+q) B08 le_rfl gT hH j a
 have van z (hz:z∈S):triEval R z (P z)=0:=by
  obtain ⟨dz⟩:=native z hz
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.Azg
  have root:ABm (ZG f.F z) (P z)=0:=by
   rw[<-dz.message,<-dz.AV0];unfold ubY.Mt.F;exact dz.D.A1m
  have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
   rw[ubx.udz,<-dz.ARs,dz.BR9,dz.message,dz.Atw]
  have many:A<=(Az z).card:=dz.ARs ▸ dz.D.A5a
  obtain ⟨low,upper⟩:=Jji f.k (Az z)
  exact (AwS z (P z) (Az z) pd many (fun i hi=>(SP i).mp hi) root low upper).1
 exact AaN.BmN R _ _ proper rb capR van RA
attribute [local irreducible] ubx.uhQ Polynomial.resultant in
theorem KX {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (hk:∀i,f.k i<=3) (high:37*q+1<=UT q f.F)
  (FLe:ut2.GTO ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3))
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀z∈S,Nonempty (yK f z (P z) (Az z))):
  AFe Kc Kl q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 classical
 have hi:f.WF<=FKj:=Wv.upper.le
 let weight:=W
 let σ:=s
 let μ:=m
 let Eay:=FKj
 let B08:=At1 q
 have budget:
   (∑ i,(AWo (mult m 0 (f.k i)) s q (UT q f.F+At1 q)-
    AWo (mult m 0 (f.k i)-f.k i) (s-1) q (UT q f.F+At1 q-UT q f.F)))<
    ArJ wY W s q (UT q f.F+At1 q)-ArJ wY (W-f.WF) (s-1) q (UT q f.F+At1 q-UT q f.F):=by
  unfold ut2.GTO at FLe
  unfold count at FLe
  rcases FLe with ⟨ht,hr⟩|⟨ht,hr⟩
  .exact uw2 46020 5477874 (K5 hq) hq high (by omega) f.k hk (by omega)
  .exact uw2 36142 5494874 (K6 hq) hq high (by omega) f.k hk (by omega)
 have hs:1<=σ:=by decide
 have wc:q*(weight/(wY-1))<=B08+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(σ+2*μ)<=B08+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 have load:(weight:ℤ)<2*(μ:ℤ)*A:=by decide+kernel
 let cost:=3000000000000000000
 have RA:max (Daf q:ℚ) (u1T.uhQ q B (Daf q))<=(cost:ℚ):=by
  simpa only[ite_self,cost,Nat.cast_ofNat] using IAH hq
 have AOE:AaN Kc Kl q S P Az cost:=
  K9 (by omega) f Wv.AAq μ σ weight B08 Eay hi hs wc mc load budget S P Az native cost RA
 refine ⟨∅,1,fun _=>S,fun _=>cost,fun _=>Finset.Subset.refl _,?_,fun _=>AOE,?_⟩
 .simp
 .simp [cost];omega
end ProximityPrize.SubmissionBinaryLower.uAnu
