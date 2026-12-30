import ProximityPrize.SubmissionBinaryLower.SharpThin69Price
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u1U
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
  (Fintype.card (ud2 ↥(oX f) 2820 19323 T H (fun _=>1351)):ℤ) -
   Fintype.card (ud7 ↥(oX f) 2820 19323 T H (fun _=>1351) (fun _=>1))<=
   ((oX f).card:ℤ)*(5635021*((T:ℤ)+1)+134178826054*H):=by
 exact u82 2820 19323 (by decide) (oX f) T H ht 1351 _ _ (by norm_num) (by norm_num)
noncomputable def weight {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 2*(5552*A+1293*(regular f).card+2694*(three f).card+1351*(oX f).card)-1
noncomputable def lH {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 5552+(if i∈regular f then 1293 else 0)+(if i∈three f then 2694 else 0)+(if i∈oX f then 1351 else 0)
noncomputable def AOV {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 (if i∈regular f then 1293 else 0)+(if i∈oX f then 1351 else 0)
theorem uf1 (nr n₀ LG Lc E N:ℕ) (part:n₀+LG+Lc+nr+E=2097152):
  ((2*(5552*1476660+1293*nr+2694*Lc+1351*N)-1:ℕ):ℤ)=
   AA7 n₀ LG Lc E N:=by
 have po:1<=2*(5552*1476660+1293*nr+2694*Lc+1351*N):=by omega
 zify [po];unfold AA7;omega
theorem ugs {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (Az:Finset I) (many:A<=Az.card) (ACC:three f ⊆ Az):
  weight f<∑ i:I,if i∈Az then 2*lH f i else 2*AOV f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*lH f i else 2*AOV f i)=
    (if i∈Az then 2*5552 else 0)+
    (if i∈regular f then 2*1293 else 0)+
    (if i∈three f then 2*2694 else 0)+
    (if i∈oX f then 2*1351 else 0):=by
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
  (by omega:2*(5552*1476660+1293*r+2694*t+1351*e)-1<
   a*(2*5552)+r*(2*1293)+t*(2*2694)+e*(2*1351)))
  Az.card (regular f).card (three f).card (oX f).card many
theorem BfO (k r t e l:ℕ) (hk:k<=3)
  (eq:ALw (5552+r+t+e) k 2820<=l+2*r):
  (2*5552:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2820*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[ALw] at eq<;>omega
set_option maxRecDepth 16000 in
theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5671550) (h2:ne<=80000/\ nt<=96471)
  (h3:w+2*1293*nr<=2*(5552*1476660+1293*nr+2694*nt+1351*ne)-1+2820*(wf-1048574)):
  w<=30169570707:=by
 have up:wf-1048574<=4622976:=Nat.sub_le_sub_right h1 1048574
 have pos:1<=2*(5552*1476660+1293*nr+2694*nt+1351*ne):=by
  have t:1<=2*(5552*1476660:ℕ):=by decide
  linarith only [t,Nat.zero_le (1293*nr+2694*nt+1351*ne:ℕ)]
 have eo:=Nat.sub_add_cancel pos
 linarith only [eo,h3,up,h2.1,h2.2]
theorem ufw {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  (hi:f.WF<=5671550) (charge:(oX f).card<=80000/\ (three f).card<=96471)
  (wt:Vi Q wY+2*1293*(regular f).card<=weight f+2820*(f.WF-(wY-1))):
  Vi Q wY<=30169570707:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476660:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
theorem ufv {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  {Az:Finset I} (US:∀ i,f.k i<=3) (ACC:three f ⊆ Az) (BBB:(oX f).card<=80000)
  (wt:Vi Q wY+2*1293*(regular f).card<=weight f+2820*(f.WF-(wY-1)))
  (A0b:∀ i,ALw (lH f i) (f.k i) 2820<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 2586 else 0))
  (BbC:VJ f.WF f.k Az<82995):
  (Vi Q wY:ℤ) -
   (∑ i∈Az,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(5552:ℤ)*((Az.card:ℤ)-(A:ℤ))<=450203080:=by
 classical
 have site (i:I):
   (11104:ℤ)+(if i∈three f then (5388:ℤ) else 0)+(if i∈oX f then (2702:ℤ) else 0)+2820*(2*(f.k i:ℤ)-1)<=
    YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
  have h:=BfO (f.k i) (if i∈regular f then 1293 else 0) (if i∈three f then 2694 else 0)
   (if i∈oX f then 1351 else 0)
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
 have wI:(Vi Q wY:ℤ)+2586*((regular f).card:ℤ)<=
   2*(5552*1476660+1293*((regular f).card:ℤ)+2694*((three f).card:ℤ)+1351*((oX f).card:ℤ))-1+2820*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have AGG:1<=2*(5552*1476660+1293*(regular f).card+2694*(three f).card+1351*(oX f).card):=
   (fun r t e=>(by omega:1<=2*(5552*1476660+1293*r+2694*t+1351*e))) _ _ _
  have hW:(weight f:ℤ)=2*(5552*1476660+1293*((regular f).card:ℤ)+2694*((three f).card:ℤ)+1351*((oX f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476660:=rfl;rw[hA];zify [AGG]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82994:=by omega
 have hEC:((oX f).card:ℤ)<=80000:=by exact_mod_cast BBB
 have Bx5:(0:ℤ)<=((Az ∩ oX f).card:ℤ):=by positivity
 change _-_+2*(5552:ℤ)*((Az.card:ℤ)-(1476660:ℕ))<=(450203080:ℕ)
 push_cast at A0e hG ⊢;linarith only[wI,A0e,hG,hEC,Bx5]
theorem ugm {Kc Kl:I->K} {q:ℕ}
  (f:Model Kc Kl q) (T H:ℕ) (US:∀ i,f.k i<=3):
  (∑ i:I,tW q T H (lH f i) (f.k i))=
   (count f.k 0:ℤ)*tW q T H 5552 0+
   (count f.k 1:ℤ)*tW q T H 5552 1+
   ((VF f:ℤ)-(oX f).card)*tW q T H 5552 2+
   ((oX f).card:ℤ)*tW q T H 6903 2+
   ((regular f).card:ℤ)*tW q T H 6845 2+
   (count f.k 3:ℤ)*tW q T H 8246 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=AH6 f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have AoV:∀ i:I,
   tW q T H (lH f i) (f.k i)=
   (if i∈s0 then tW q T H 5552 0 else 0)+
   (if i∈s1 then tW q T H 5552 1 else 0)+
   (if i∈s2e then tW q T H 5552 2 else 0)+
   (if i∈oX f then tW q T H 6903 2 -tW q T H 5552 2 else 0)+
   (if i∈s2r then tW q T H 6845 2 else 0)+
   (if i∈s3 then tW q T H 8246 3 else 0):=by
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
  yN (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\lH f i=6845/\AOV f i=1293:=by
 have AQS:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (AQS.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ oX f:=fun he=>AQS.2 (Finset.mem_filter.mp (uoc f he)).2.2
 refine ⟨AQS.1,AQS.2,?_,?_⟩
 .simp[lH,h,nt,ne]
 .simp[AOV,h,ne]
theorem BK2 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (h:i∈oX f):f.k i=2/\yY f i/\AOV f i=1351:=by
 have AQS:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 AQS.2
 exact ⟨AQS.1,AQS.2,by simp[AOV,nr,h]⟩
theorem B09 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):
  lH f i<=10890:=by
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
theorem DPz {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=351607829*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugy {wf r t e:ℕ} (h:wf<=5671550):
  wf<=2*(5552*1476660+1293*r+2694*t+1351*e)-1:=by omega
theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(16503+2820)+h*2820<=351607829*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(16503+2820-5)+h*2819<=351607829*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem CiO {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=10890):
  q*(2820+2*pd)<=351607829*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=10890):
  q*(2819+2*(pd-k))<=351607829*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=351607829*q+2820*H):d<=351726269*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugk {AT4 B1v:ℕ} (h:AT4=B1v) (w s q T J d h₀:ℕ):
  Fintype.card (AJh w AT4 s q T J d h₀)=
  Fintype.card (AJh w B1v s q T J d h₀):=by cases h;rfl
theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
  (oY:∀j,a j=b):
  (∑j,Fintype.card (ubo.ARz (a j) s v J q T))=
  n*Fintype.card (ubo.ARz b s v J q T):=by
 simp only[oY,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
end ProximityPrize.SubmissionBinaryLower.u1U
