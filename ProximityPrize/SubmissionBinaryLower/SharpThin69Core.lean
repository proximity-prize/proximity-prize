import ProximityPrize.SubmissionBinaryLower.SharpThin69Price
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u1U
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem aWv(wf:ℕ)(k:I→ℕ)(Az:Finset I):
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
theorem ue9{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):
 (OL f).card=(uc1.exceptions f).card:=rfl
theorem ud4{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):
  (OL f).card=tM f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=OL f:=by unfold B OL;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:tM f=B.card-(regular f).card:=rfl
 omega
theorem uoc{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):PB f⊆OL f:=by
 intro i hi
 obtain⟨k,ex,_⟩:=ukj.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩
theorem u87(w₀ n:ℕ):
  (∑ j∈Finset.range n,(((w₀:ℤ)+2*j+1)))=(n:ℤ)*(w₀+n):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
theorem u86(w₀ J₀ n:ℕ):
  (∑ j∈Finset.range n,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=
   (n:ℤ)*(w₀+n)*(J₀+1)+(n:ℤ)*(n-1)*(3*(w₀:ℤ)+1+4*n):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
theorem u82(w₀ J₀:ℕ)(hj:1<=J₀){U:Type}(E:Finset U)(T H:ℕ)(ht:H<=T)(b:ℕ)(cost extra:ℤ)
 (cs:(b:ℤ)*(w₀+b)=cost)(es:(b:ℤ)*(w₀+b)*(J₀+1)+(b:ℤ)*(b-1)*(3*(w₀:ℤ)+1+4*b)=extra):
  (Fintype.card (ud2 ↥(E) w₀ J₀ T H (fun _=>b)):ℤ) -
   Fintype.card (ud7 ↥(E) w₀ J₀ T H (fun _=>b) (fun _=>1)) <=
   ((E).card:ℤ)*(cost*((T:ℤ)+1)+extra*H):=by
 have single:
   (∑ i:Fin b,(((ugH w₀ J₀ T H i.val).card:ℤ)-(ugN w₀ J₀ T H 1 i.val).card)) <=
    cost*((T:ℤ)+1)+extra*H:=by
  have c:(∑ j∈Finset.range b,((w₀:ℤ)+2*j+1))=cost:=by rw[u87,cs]
  have d:(∑ j∈Finset.range b,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=extra:=by rw[u86,es]
  rw[<- c,<- d,<- Fin.sum_univ_eq_sum_range,<- Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,Finset.sum_mul,<- Finset.sum_add_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[ar8,ar8]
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
theorem aO0{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(T H:ℕ)(ht:H<=T):
  (Fintype.card (ud2 ↥(PB f) 2820 19323 T H (fun _=>1351)):ℤ) -
   Fintype.card (ud7 ↥(PB f) 2820 19323 T H (fun _=>1351) (fun _=>1)) <=
   ((PB f).card:ℤ)*(5635021*((T:ℤ)+1)+134178826054*H):=by
 exact u82 2820 19323 (by decide) (PB f) T H ht 1351 _ _ (by norm_num) (by norm_num)
noncomputable def weight {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 2*(5552*A+1301*(regular f).card+2694*(three f).card+1351*(PB f).card)-1
noncomputable def Ie {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 5552+(if i∈regular f then 1301 else 0)+(if i∈three f then 2694 else 0)+(if i∈PB f then 1351 else 0)
noncomputable def abZ {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 (if i∈regular f then 1301 else 0)+(if i∈PB f then 1351 else 0)
theorem uf1(nr n₀ n₁ n₃ E N:ℕ)(part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(5552*1476421+1301*nr+2694*n₃+1351*N)-1:ℕ):ℤ) =
   OO n₀ n₁ n₃ E N:=by
 have po:1<=2*(5552*1476421+1301*nr+2694*n₃+1351*N):=by omega
 zify [po];unfold OO;omega
theorem ugs{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (Az:Finset I)(many:A<=Az.card)(forced:three f⊆Az):
  weight f < ∑ i:I,if i∈Az then 2*Ie f i else 2*abZ f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*Ie f i else 2*abZ f i) =
    (if i∈Az then 2*5552 else 0) +
    (if i∈regular f then 2*1301 else 0) +
    (if i∈three f then 2*2694 else 0) +
    (if i∈PB f then 2*1351 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈PB f<;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,Ie]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈PB f<;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,abZ]
 have hsum (S:Finset I)(c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476421:=rfl;rw[hA] at many ⊢
 exact(fun a r t e (ha:1476421<=a)=>
  (by omega:2*(5552*1476421+1301*r+2694*t+1351*e)-1 <
   a*(2*5552)+r*(2*1301)+t*(2*2694)+e*(2*1351)))
  Az.card (regular f).card (three f).card (PB f).card many
theorem aHh(k r t e l:ℕ)(hk:k<=3)
  (eq:UL (5552+r+t+e) k 2820<=l+2*r):
  (2*5552:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2820*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[UL] at eq<;>omega
theorem ugl(w wf nr nt ne:ℕ)(h1:wf<=5677590)(h2:ne<=80000/\nt<=99880)
  (h3:w+2*1301*nr<=2*(5552*1476421+1301*nr+2694*nt+1351*ne)-1+2820*(wf-1048574)):
  w<=30202317344:=by
 have up:wf-1048574<=4629016:=Nat.sub_le_sub_right h1 1048574
 have top:w+2*1301*nr<=2*(5552*1476421+1301*nr+2694*nt+1351*ne)+2820*4629016 :=
  h3.trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left 2820 up))
 linarith only[top,h2.1,h2.2]
theorem ufw{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}{Q:BiPoly (Polynomial K)}
  (hi:f.WF<=5677590)(charge:(PB f).card<=80000/\(three f).card<=99880)
  (wt:tG Q wY+2*1301*(regular f).card<=weight f+2820*(f.WF-(wY-1))):
  tG Q wY<=30202317344:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476421:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
theorem ufv{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}{Q:BiPoly (Polynomial K)}
  {Az:Finset I}(kcap: ∀ i,f.k i<=3)(forced:three f⊆Az)(hexc:(PB f).card<=80000)
  (wt:tG Q wY+2*1301*(regular f).card<=weight f+2820*(f.WF-(wY-1)))
  (ordQ: ∀ i,UL (Ie f i) (f.k i) 2820<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2602 else 0))
  (gapHi:G_val f.WF f.k Az<86001):
  (tG Q wY:ℤ) -
   (∑ i∈Az,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(5552:ℤ)*((Az.card:ℤ)-(A:ℤ))<=458679999:=by
 classical
 have site (i:I):
   (11104:ℤ)+(if i∈three f then (5388:ℤ) else 0)+(if i∈PB f then (2702:ℤ) else 0)+2820*(2*(f.k i:ℤ)-1) <=
    Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=aHh (f.k i) (if i∈regular f then 1301 else 0) (if i∈three f then 2694 else 0)
   (if i∈PB f then 1351 else 0)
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
 have wI:(tG Q wY:ℤ)+2602*((regular f).card:ℤ) <=
   2*(5552*1476421+1301*((regular f).card:ℤ)+2694*((three f).card:ℤ)+1351*((PB f).card:ℤ))-1+2820*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(5552*1476421+1301*(regular f).card+2694*(three f).card+1351*(PB f).card):=
   (fun r t e=>(by omega:1<=2*(5552*1476421+1301*r+2694*t+1351*e))) _ _ _
  have hW:(weight f:ℤ)=2*(5552*1476421+1301*((regular f).card:ℤ)+2694*((three f).card:ℤ)+1351*((PB f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476421:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=86000:=by omega
 have hEC:((PB f).card:ℤ)<=80000:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az∩PB f).card:ℤ):=by positivity
 change _-_+2*(5552:ℤ)*((Az.card:ℤ)-(1476421:ℕ))<=(458679999:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
theorem ugm{u₀ u₁:I->K}{q:ℕ}
  (f:Model u₀ u₁ q)(T H:ℕ)(kcap: ∀ i,f.k i<=3):
  (∑ i:I,LU q T H (Ie f i) (f.k i)) =
   (count f.k 0:ℤ)*LU q T H 5552 0 +
   (count f.k 1:ℤ)*LU q T H 5552 1 +
   ((tM f:ℤ)-(PB f).card)*LU q T H 5552 2 +
   ((PB f).card:ℤ)*LU q T H 6903 2 +
   ((regular f).card:ℤ)*LU q T H 6853 2 +
   (count f.k 3:ℤ)*LU q T H 8246 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=OL f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
   LU q T H (Ie f i) (f.k i) =
   (if i∈s0 then LU q T H 5552 0 else 0) +
   (if i∈s1 then LU q T H 5552 1 else 0) +
   (if i∈s2e then LU q T H 5552 2 else 0) +
   (if i∈PB f then LU q T H 6903 2-LU q T H 5552 2 else 0) +
   (if i∈s2r then LU q T H 6853 2 else 0) +
   (if i∈s3 then LU q T H 8246 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ OL f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉OL f):i∉PB f:=fun hi=>ne (uoc f hi)
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,Ie]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,Ie]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈OL f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈PB f<;>simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,Ie,hx]<;>ring
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ OL f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,Ie]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,Ie]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];unfold count;ring
theorem ugg{α:Type*}(s:Finset α)(f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
theorem uex(S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine⟨fun r=>(e r).val,fun r=>(e r).property, ?_⟩
 intro i hi;exact⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
theorem ueH{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (i:I)(h:i∈regular f):f.k i=2 /\
  GU (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\Ie f i=6853/\abZ f i=1301:=by
 have alk:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (alk.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ PB f:=fun he=>alk.2 (Finset.mem_filter.mp (uoc f he)).2.2
 refine⟨alk.1,alk.2, ?_, ?_⟩
 ·simp[Ie,h,nt,ne]
 ·simp[abZ,h,ne]
theorem ax4{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (i:I)(h:i∈PB f):f.k i=2/\exceptional f i/\abZ f i=1351:=by
 have alk:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 alk.2
 exact⟨alk.1,alk.2,by simp[abZ,nr,h]⟩
theorem aZv{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):
  Ie f i<=10898:=by
 unfold Ie;split_ifs<;>omega
theorem ugn{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(kcap: ∀ i,f.k i<=3):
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
theorem a5u{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q){i:I}(hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] OL regular three count tM
theorem btD{q H:ℕ}(hq:q=1\/q=2)(hH:H<=42*q):H<=408527907*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugy{wf r t e:ℕ}(h:wf<=5677590):
 wf<=2*(5552*1476421+1301*r+2694*t+1351*e)-1:=by omega
theorem ugw{q H h:ℕ}(hq:q=1\/q=2)(hH:H<=42*q)(hseed:h+5*q<=H):
  q*(16503+2820)+h*2820<=408527907*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugv{q H h:ℕ}(hq:q=1\/q=2)(hH:H<=42*q)(hseed:h+5*q<=H):
  q*(16503+2820-5)+h*2819<=408527907*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem bmo{a b d r e:ℕ}(h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem ugp{q pd:ℕ}(hq:q=1\/q=2)(hd:pd<=10898):
  q*(2820+2*pd)<=408527907*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugq{q H pd k:ℕ}(hq:q=1\/q=2)(hH:H<=42*q)(hd:pd<=10898):
  q*(2819+2*(pd-k))<=408527907*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugt{q H d:ℕ}(hq:q=1\/q=2)(hH:H<=42*q)
  (h1:d<=408527907*q+2820*H):d<=408646347*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugk{W₁ W₂:ℕ}(h:W₁=W₂)(w s q T J d h₀:ℕ):
 Fintype.card (SU w W₁ s q T J d h₀) =
 Fintype.card (SU w W₂ s q T J d h₀):=by cases h;rfl
theorem ugx{n b:ℕ}(a:Fin n→ℕ)(s v J q T:ℕ)
  (abl: ∀j,a j=b):
  (∑j,Fintype.card (DG.aap (a j) s v J q T)) =
  n*Fintype.card (DG.aap b s v J q T):=by
 simp only[abl,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
end ProximityPrize.SubmissionBinaryLower.u1U
