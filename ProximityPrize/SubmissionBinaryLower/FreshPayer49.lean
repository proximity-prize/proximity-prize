import ProximityPrize.SubmissionBinaryLower.BlockZ50Interpolation
set_option Elab.async false
set_option linter.all false
noncomputable section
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
namespace Residual6477
open udR
structure Plan where
 b:ℕ
 s:ℕ
 r:ℕ
 u:ℕ
 x:ℕ
 J:ℕ
 T:ℕ
 W:ℕ
 D:ℕ
 cap:ℕ
 refund:ℕ
 L:ℕ
 U:ℕ
namespace Plan
variable (p:Plan)
def affineWeight (n m v e:ℤ):ℤ:=
 2*(p.b*1476740+p.r*(2097152-n-m-v-e)+p.u*v+p.x*e)-1
def part (M:Fin 8->ℕ) (q h:ℕ) (W tau T:ℤ):ℤ:=
 W*((T+1)*M 0-q*M 1-h*M 2)-(T+1)*M 3+q*M 4+h*M 5-
 tau*((T+1)*M 2-q*M 6-h*M 7)
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 part (affineMoments 1048575 p.s p.J (p.J+p.s+1)) q h (W+1) tau (p.T*q)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 part (affineMoments 1048575 (p.s-1) (p.J-4) (p.J-4+(p.s-1)+1)) q h (W-WF+2) tau (p.T*q-H)
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m p.s:ℤ)*(T+1)-q*localMoment m p.s-
 ((rankKerD (m-k) (p.s-1):ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) (p.s-1))
def groupedDebt (q H:ℕ) (n m v nr e:ℤ):ℤ:=
 let T:=p.T*q
 n*p.localCost q T H p.b 0+m*p.localCost q T H p.b 1+
 e*p.localCost q T H (p.b+p.x) 2+nr*p.localCost q T H (p.b+p.r) 2+
 v*p.localCost q T H (p.b+p.u) 3+
 nr*((feeRows (p.b+p.r) p.s p.r p.J:ℤ)*((T:ℤ)+p.s*H+1)-p.refund*q)+
 e*(p.L*((T:ℤ)+1)+p.U*H)
def rawMargin (q H h:ℕ) (t n m v e tau:ℤ):ℤ:=
 let W:=p.affineWeight n m v e
 p.sourcePart q h W tau-p.cofactorPart q H h W (t+5242874) tau-
  2*p.groupedDebt q H n m v (2097152-n-m-v-e) e
def Width (t n m v e tau:ℤ):Prop:=
 (1048575:ℤ)*(p.J+p.s)+p.s*tau<=p.affineWeight n m v e/\
 (1048575:ℤ)*((p.J-4:ℕ)+(p.s-1:ℕ))+(p.s-1:ℕ)*tau<=p.affineWeight n m v e-(t+5242874)
def Pass (q:ℕ) (t n m v e tau:ℤ):Prop:=
 p.Width t n m v e tau/\
 0<p.rawMargin q (5*q) 0 t n m v e tau/\
 0<p.rawMargin q (42*q) 0 t n m v e tau/\
 0<p.rawMargin q (42*q) (37*q) t n m v e tau
structure Valid : Prop where
 base:3000<=p.b
 depth:2<=p.s
 degree:4<=p.J
 room:2*(p.b+p.r)<=p.J+p.s
 refundEq:ubo.usd (p.b+p.r) p.s p.r p.J=6*p.refund
 seed:p.J+42*p.s+2*(p.b+p.r+p.u+p.x)+42<=p.T
 deficit:p.s*82300+2*p.x*285962<=p.D+1
 weightCap:∀ v e:ℕ,e+3*v<=285962->
  2*(p.b*1476740+p.u*v+p.x*e)+p.s*(5669630-1048574)<=p.W+1
 tailL:p.L=2*p.x*(p.s+p.x)
 tailU:6*(p.U:ℤ)=6*(p.J+p.s+1:ℤ)*p.x*(p.s+p.x)+
  7*(3*(p.s+1:ℤ)*p.x*((p.x:ℤ)-1)+2*p.x*((p.x:ℤ)-1)*(2*(p.x:ℤ)-1))
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
 (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
 (t n m v e tau:ℤ) (pass:p.Pass q t n m v e tau):
 0<p.rawMargin q H h t n m v e tau:=by
 obtain ⟨_,p0,p1,p2⟩:=pass
 have eq:37*(q:ℤ)*p.rawMargin q H h t n m v e tau=
  (42*(q:ℤ)-H)*p.rawMargin q (5*q) 0 t n m v e tau +
  ((H:ℤ)-5*q-h)*p.rawMargin q (42*q) 0 t n m v e tau +
  (h:ℤ)*p.rawMargin q (42*q) (37*q) t n m v e tau:=by
  unfold rawMargin sourcePart cofactorPart part groupedDebt localCost;push_cast;ring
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
private theorem tailMoment (s J x:ℕ):
 6*(∑ i∈Finset.range x,((s:ℤ)+2*i+1)*(2*(i:ℤ)+J+5*i+1))=
 6*(J+1:ℤ)*x*(s+x)+7*(3*(s+1:ℤ)*x*((x:ℤ)-1)+2*x*((x:ℤ)-1)*(2*(x:ℤ)-1)):=by
 induction x with
 | zero=>simp
 | succ x ih=>rw[Finset.sum_range_succ,mul_add,ih];push_cast;ring
private theorem tailCount (s x:ℕ):
 (∑ i∈Finset.range x,((s:ℤ)+2*i+1))=(x:ℤ)*(s+x):=by
 induction x with
 | zero=>simp
 | succ x ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
theorem tailDebt (hp:p.Valid) (n T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 (Fin n) p.s (p.J+p.s) T H (fun _=>p.x)):ℤ)-
  Fintype.card (ud7 (Fin n) p.s (p.J+p.s) T H (fun _=>p.x) (fun _=>2))<=
  n*(p.L*((T:ℤ)+1)+p.U*H):=by
 have single:
  (∑ i:Fin p.x,(((ugH p.s (p.J+p.s) T H i.val).card:ℤ)-(ugN p.s (p.J+p.s) T H 2 i.val).card))<=
   p.L*((T:ℤ)+1)+p.U*H:=by
  have hsum:(∑ i∈Finset.range p.x,((p.s:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(p.J+p.s+5*(i:ℤ)+1)*H))=
   p.L*((T:ℤ)+1)+p.U*H:=by
   have hsplit:(∑ i∈Finset.range p.x,((p.s:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(p.J+p.s+5*(i:ℤ)+1)*H))=
    (2*((T:ℤ)+1))*(∑ i∈Finset.range p.x,((p.s:ℤ)+2*i+1))+
    (H:ℤ)*(∑ i∈Finset.range p.x,((p.s:ℤ)+2*i+1)*(2*(i:ℤ)+(p.J+p.s:ℕ)+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;push_cast;ring
   have hu:(∑ i∈Finset.range p.x,((p.s:ℤ)+2*i+1)*(2*(i:ℤ)+(p.J+p.s:ℕ)+5*i+1))=p.U:=by
    have hh:=tailMoment p.s (p.J+p.s) p.x
    push_cast at hh ⊢
    linarith only[hh,hp.tailU]
   rw[hsplit,tailCount,hu,hp.tailL];push_cast;ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=p.J+p.s+5*i.val:=by have:=hp.degree;omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((p.s:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  linarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) p.s (p.J+p.s) T H (fun _=>p.x)):ℤ)=
  (n:ℤ)*(∑ i:Fin p.x,((ugH p.s (p.J+p.s) T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) p.s (p.J+p.s) T H (fun _=>p.x) (fun _=>2)):ℤ)=
  (n:ℤ)*(∑ i:Fin p.x,((ugN p.s (p.J+p.s) T H 2 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
theorem regularCost (hp:p.Valid) (q T H:ℕ) (hc:q*(p.J+4*p.s)<=T+p.s*H+1):
 (Fintype.card (ubo.TightTests (p.b+p.r) p.s p.r p.J q (T+p.s*H)):ℤ)=
 (feeRows (p.b+p.r) p.s p.r p.J:ℤ)*((T:ℤ)+p.s*H+1)-p.refund*q:=by
 have ct:=ubo.uvV (p.b+p.r) p.s p.r p.J q (T+p.s*H) hp.room (by omega) hc
 rw[hp.refundEq] at ct
 generalize Fintype.card (ubo.TightTests (p.b+p.r) p.s p.r p.J q (T+p.s*H))=nn at ct ⊢
 change 6*nn+q*(6*p.refund)=6*(feeRows (p.b+p.r) p.s p.r p.J*(T+p.s*H+1)) at ct
 zify at ct
 linarith only[ct]
theorem weightLarge (hp:p.Valid) (r t e:ℕ):
 5669630<=2*(p.b*1476740+p.r*r+p.u*t+p.x*e)-1:=by
 have:=hp.base
 omega
theorem weightEq (hp:p.Valid) (nr n m v e:ℕ) (part:n+m+v+nr+e=2097152):
 ((2*(p.b*1476740+p.r*nr+p.u*v+p.x*e)-1:ℕ):ℤ)=p.affineWeight n m v e:=by
 have h:=p.weightLarge hp nr v e
 have pos:1<=2*(p.b*1476740+p.r*nr+p.u*v+p.x*e):=by omega
 have hr:(nr:ℤ)=2097152-(n:ℤ)-m-v-e:=by omega
 unfold affineWeight
 push_cast [Nat.cast_sub pos];rw[hr]
theorem weightMax (hp:p.Valid) (w wf nr nt ne:ℕ) (hi:wf<=5669630) (ch:ne+3*nt<=285962)
 (wt:w+2*p.r*nr<=2*(p.b*1476740+p.r*nr+p.u*nt+p.x*ne)-1+p.s*(wf-1048574)):
 w<=p.W:=by
 have h:=p.weightLarge hp nr nt ne
 have hsub:1<=2*(p.b*1476740+p.r*nr+p.u*nt+p.x*ne):=by omega
 have upper:=Nat.mul_le_mul_left p.s (Nat.sub_le_sub_right hi 1048574)
 have wfmax:=hp.weightCap nt ne ch
 zify [hsub] at wt
 zify at wfmax upper ⊢
 linarith only[wt,wfmax,upper]
theorem seedBounds (hp:p.Valid) (q H h:ℕ) (ht:H<=42*q) (hh:h+5*q<=H):
 H<=p.T*q/\q*(p.J+p.s)+h*p.s<=p.T*q+1/\
 q*(p.J-4+(p.s-1))+h*(p.s-1)<=p.T*q-H+1/\
 q*(p.J+4*p.s)<=p.T*q+p.s*H+1/\
 q*(p.s+2*(p.b+p.r+p.u+p.x))<=p.T*q-H+1:=by
 have u:=Nat.mul_le_mul_right q hp.seed
 have t1:=Nat.mul_le_mul_right p.s (show h<=37*q by omega)
 have t2:=Nat.mul_le_mul_left h (Nat.sub_le p.s 1)
 have v:=Nat.mul_le_mul_left q (show p.J-4+(p.s-1)<=p.J+p.s by omega)
 have big:H<=p.T*q:=by linarith only[u,ht,Nat.zero_le (p.J*q),Nat.zero_le (p.s*q),Nat.zero_le ((p.b+p.r+p.u+p.x)*q)]
 have n1:=Nat.zero_le (p.s*q)
 have n2:=Nat.zero_le ((p.b+p.r+p.u+p.x)*q)
 have n3:=Nat.zero_le (p.J*q)
 have n4:=Nat.zero_le (p.s*H)
 refine ⟨big,?_,?_,?_,?_⟩
 ·linarith only[u,t1,n1,n2]
 ·zify [big];zify at u t1 t2 v ht n1 n2;linarith only[u,t1,t2,v,ht,n1,n2]
 ·linarith only[u,n1,n2,n4]
 ·zify [big];zify at u n1 n3 ht;linarith only[u,n1,n3,ht]
theorem sourceEq (hp:p.Valid) (W q h tau:ℕ):
 rectangleDimension 1048575 W p.s q (p.T*q) p.J tau h 1=p.sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by have:=hp.depth;omega)]
 unfold sourcePart part;push_cast;ring
theorem cofactorEq (hp:p.Valid) (W WF q H h tau:ℕ) (hW:WF<=W) (hT:H<=p.T*q):
 rectangleDimension 1048575 (W-WF) (p.s-1) q (p.T*q-H) (p.J-4) tau h 2=p.cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by have:=hp.depth;omega),Nat.cast_sub hW,Nat.cast_sub hT]
 unfold cofactorPart part;push_cast;ring
private theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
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
private theorem ue9 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(p.b*A+p.r*(regular f).card+p.u*(three f).card+p.x*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 p.b+(if i∈regular f then p.r else 0)+(if i∈three f then p.u else 0)+(if i∈excTwo f then p.x else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then p.r else 0)+(if i∈excTwo f then p.x else 0)
private theorem ugs (hp:p.Valid) {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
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
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
 (eq:resultantOrder (p.b+r+t+e) k p.s<=l+2*r):
 (2*p.b:ℤ)+2*(t:ℤ)+2*(e:ℤ)+p.s*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq ⊢<;>omega
private theorem ufv (hp:p.Valid) {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (hexc:(excTwo f).card<=285962)
 (wt:ubm Q wY+2*p.r*(regular f).card<=p.weight f+p.s*(f.WF-(wY-1)))
 (ordQ: ∀ i,resultantOrder (p.primaryDepth f i) (f.k i) p.s<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*p.r else 0))
 (gapHi:G_val f.WF f.k Az<82301):
 (ubm Q wY:ℤ) -
  (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(p.b:ℤ)*((Az.card:ℤ)-(A:ℤ))<=p.D:=by
 classical
 have site (i:I):
  (2*p.b:ℤ)+(if i∈three f then (2*p.u:ℤ) else 0)+(if i∈excTwo f then (2*p.x:ℤ) else 0)+p.s*(2*(f.k i:ℤ)-1)<=
   lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=p.order_at (f.k i) (if i∈regular f then p.r else 0) (if i∈three f then p.u else 0)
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
  (charge_gap f.WF f.k Az).symm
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
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82300:=by omega
 have hEC:((excTwo f).card:ℤ)<=285962:=by exact_mod_cast hexc
 have g:=mul_le_mul_of_nonneg_left hG (Int.natCast_nonneg p.s)
 have e:=mul_le_mul_of_nonneg_left hEC (Int.natCast_nonneg p.x)
 have fit:=mul_nonneg (Int.natCast_nonneg p.x) (Int.natCast_nonneg (Az ∩ excTwo f).card)
 have hd:=hp.deficit
 zify at hd
 rw[show A=1476740 from rfl]
 push_cast at sumL ⊢
 linarith only[wI,sumL,g,e,fit,hd]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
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
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
 (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
 ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈regular f):f.k i=2/\
 evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\p.primaryDepth f i=(p.b+p.r)/\p.missDepth f i=p.r:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=>fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\p.missDepth f i=p.x:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
 (height:mixed q f.F<=H) (i:I) (hi:i∈excTwo f):
 ∃ L:Fibre K,L≠0/\Bounds L 0 2 H/\
  (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
 p.primaryDepth f i<=p.b+p.r+p.u+p.x:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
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
private theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (GradedSlots w W₁ s q T J d h₀)=
 Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
 (same: ∀j,a j=b):
 (∑j,Fintype.card (ubo.TightTests (a j) s v J q T))=
 n*Fintype.card (ubo.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem pay (hp:p.Valid) (witness:ℕ->CapWitness) {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (price:uhe.allowance p.b (p.J+4*p.s) p.W p.D q ((p.T+p.s*42)*q) (p.cap*q) (witness q)=true)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:p.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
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
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 obtain ⟨hT,sr,cr,hc,localBound⟩:=p.seedBounds hp q H h height hseed
 change H<=T at hT
 have hW_eq:(p.weight f:ℤ)=p.affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight
  rw[show A=1476740 from rfl,h3,ud4];exact p.weightEq hp (regular f).card _ _ _ _ part
 have roomS:1048575*(p.J+p.s)+p.s*d.natDegree<=p.weight f:=by
  have hw:=pass.1.1;rw[<- hW_eq] at hw
  exact_mod_cast hw
 have hWF_le:f.WF<=p.weight f:=by
  unfold weight;rw[show A=1476740 from rfl]
  exact hi.trans (p.weightLarge hp _ _ _)
 have roomC:1048575*(p.J-4+(p.s-1))+(p.s-1)*d.natDegree<=p.weight f-f.WF:=by
  have hw:=pass.1.2;rw[<- hW_eq] at hw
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
 have pos:=p.ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):p.localCost q T H (p.primaryDepth f i) (f.k i)=
  (Fintype.card (Seeds (p.primaryDepth f i) p.s q T):ℤ) -
   Fintype.card (Seeds (p.primaryDepth f i-f.k i) (p.s-1) q (T-H)):=by
  have hd:=p.depth_le f i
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
   (exceptionalCount f:ℤ)*(p.L*((T:ℤ)+1)+p.U*H)) <
  rectangleDimension 1048575 (p.weight f) p.s q T p.J d.natDegree h 1:=by
  rw[se,ce,p.ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:=p.regularCost hp q T H hc
 have td:=(p.tailDebt hp (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
  (∑ i,Fintype.card (Seeds (p.primaryDepth f i) p.s q T)) +
   (regular f).card*Fintype.card (ubo.TightTests (p.b+p.r) p.s p.r p.J q (T+p.s*H)) +
   Fintype.card (ud2 (Fin (excTwo f).card) p.s (p.J+p.s) T H (fun _=>p.x)) +
   Fintype.card (GradedSlots wY (p.weight f-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h) <
  Fintype.card (GradedSlots wY (p.weight f) p.s q T p.J d.natDegree h) +
   (∑ i,Fintype.card (Seeds (p.primaryDepth f i-f.k i) (p.s-1) q (T-H))) +
   Fintype.card (ud7 (Fin (excTwo f).card) p.s (p.J+p.s) T H (fun _=>p.x) (fun _=>2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=>exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=p.ueH f (r j) (rmem j)
 have num_full:
  (∑ i,Fintype.card (Seeds (p.primaryDepth f i) p.s q T)) +
   (∑ j,Fintype.card (ubo.TightTests (p.primaryDepth f (r j)) p.s p.r p.J q (T+p.s*H))) +
   Fintype.card (ud2 (Fin (excTwo f).card) p.s (p.J+p.s) T H (fun _=>p.x)) +
   Fintype.card (GradedSlots wY (p.weight f-wdeg wY f.F) (p.s-1) q (T-mixed q f.F) (p.J-4) d.natDegree h) <
  Fintype.card (GradedSlots wY (p.weight f) p.s q T p.J d.natDegree h) +
   (∑ i,Fintype.card (Seeds (p.primaryDepth f i-f.k i) (p.s-1) q (T-H))) +
   Fintype.card (ud7 (Fin (excTwo f).card) p.s (p.J+p.s) T H (fun _=>p.x) (fun _=>2)):=by
  have tc:(∑ j,Fintype.card (ubo.TightTests (p.primaryDepth f (r j)) p.s p.r p.J q (T+p.s*H)))=
   (regular f).card*Fintype.card (ubo.TightTests (p.b+p.r) p.s p.r p.J q (T+p.s*H)):=by
   exact ugx (fun j=>p.primaryDepth f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (p.weight f-wdeg wY f.F) (p.s-1) q (T-mixed q f.F) (p.J-4) d.natDegree h)=
   Fintype.card (GradedSlots wY (p.weight f-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h):=
   ugk (congrArg (p.weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(p.r:ℕ)=p.r:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:p.missDepth f i≠0):
  (∃ j,r j=i/\p.r=p.missDepth f i)\/(∃ j,e j=i/\p.x=p.missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(p.ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(p.exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have hs:1<=p.s:=by have:=hp.depth;omega
 have cubic:Bounds ((Polynomial.X:Fibre K)^3) 0 5 0:=by
  have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=ukd.ordinate
  have b:=(o.pow 3) 0
  change Bounds (((Polynomial.C (Polynomial.X:Fibre K))^3).coeff 0) _ _ _ at b
  rw[<- map_pow,coeff_C_zero] at b
  exact b.mono (by decide) (by decide) (by decide)
 obtain ⟨u,v,_,nz,capG,primary,rtests,etests⟩:=uda.uCPL
  (A:=Empty) (W:=p.weight f) (J:=p.J) (JB:=p.J+p.s) (q:=q) (T:=T) (H:=H)
  (by decide:1<wY) hs hT (Or.inr le_rfl) BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
  f.k (p.primaryDepth f) r e (fun _=>p.r) (fun j=>p.primaryDepth f (r j)) (fun _=>p.x)
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted d red.1 red.2.1 cd
  f.degree f.ord f.exactOrd (fun _=>(Polynomial.X:Fibre K)^3) L (fun _=>2)
  (fun _=>by have:=hp.degree;omega) Ln (fun _=>cubic) Lb
  (fun j=>(p.exc_site f (e j) (emem j)).2.1) 0
  (by simpa only[Fintype.card_empty,add_zero] using num_full)
 have gs:=(uck.unI (by decide:0<wY) u).2.1
 have bound:(Polynomial.resultant f.F (uck.source q T u) 1 p.s).natDegree<=p.J+4*p.s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) f.F (uck.source q T u) p.s p.J f.slope gs cd.le capG
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uda.urR
  (by decide:1<wY) hs BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) p.r
  f.k (p.primaryDepth f) (p.missDepth f) (fun _=>p.r) (fun _=>p.x) (fun _=>3) cover mark
  f.fc f.F f.eq (le_rfl:mixed q f.F<=H) f.irreducible f.slope f.invariant f.fw.le f.lower
  f.quartic f.ord (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  u v nz bound primary rtests L Lf etests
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
  rw[ue9,h3]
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
   (p.ugs hp f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
  (ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(p.b:ℤ)*((Az z).card-(A:ℤ))<=p.D:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact p.ufv hp kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=p.cap*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q p.b (p.J+4*p.s) ((p.T+p.s*42)*q) p.W p.D
   (witness q) price proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end Plan
end Residual6477
open Residual6477
namespace uAC0
private theorem ufc0:affineMoments 1048575 2800 18735 2801=![3924201,7325175200,0,7680991922752400,0xdfe063847333dc24,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2800 18735 18735=![48547368,487805129856,0,0x71936b84f4245b0,0x15c9fe890f34da7814c,0,0,0]:=by
 apply udB 1048575 2800 18735 2801 7967 0 2800 0 2801 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 2800 18735 18736=![48550168,487857587856,0,0x71968bf6ce60898,0x15cae35c7b5714c71e4,0,0,0]:=by
 rw[show (18736:ℕ)=18735+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 2800 18735 21536=![52470168,564959414056,3660626200,0x838a2b3ce9fe0d8,0x1b2fb0e1c9657f6a4b0,0x430960124f6e13f0c,73707623203200,5125791346200]:=by
 apply udB 1048575 2800 18735 18736 1400 1 2800 2 2798 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2799 18731 2800=![3921400,7317332400,0,7672768162663800,0xdf8e95030e90b5a4,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2799 18731 18732=![48523034,487476227210,0,0x717fd0de6d8f5c0,0x15c553b4cf12b54167a,0,0,0]:=by
 apply udB 1048575 2799 18731 2800 7966 0 2799 0 2800 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2799 18731 21530=![52440234,564506006610,3656706200,0x836f24cc055c258,0x1b2889015314b06a65e,0x42f32aaad0164da5c,73612237846000,5118474013800]:=by
 apply udB 1048575 2799 18731 18732 1399 1 2798 2 2798 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 2799 18731 21531=![52440234,564506006610,3656706200,0x836f24cc055c258,0x1b2889015314b06a65e,0x42f32aaad0164da5c,73612237846000,5118474013800]:=by
 rw[show (21531:ℕ)=21530+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 6400 2800=93288109400/\localMoment 6400 2800=492007170018100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 6400 2799=93261144400/\localMoment 6400 2799=491828734688100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 6399 2799=93229229400/\localMoment 6399 2799=491599431563100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 6950 2800=111695550925/\localMoment 6950 2800=629342811886250:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 6948 2799=111592799574/\localMoment 6948 2799=628574592508752:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 7600 2800=135634190000/\localMoment 7600 2800=822157217457700:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 7598 2799=135516521799/\localMoment 7598 2799=821214256649702:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 8000 2800=151541870200/\localMoment 8000 2800=958494593270900:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 7997 2799=151373740197/\localMoment 7997 2799=957074966122708:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,2080,11433393084,180,76,428089,21377998970,(if q=1 then 32809294902 else 54930700229),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 6400 29935 32156470199 544998199 q (277600141*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨6400,2800,1200,1600,550,18735,277482541,32156470199,544998199,5936200000000000000,236323056200,3685000,43414547275⟩
theorem valid:plan.Valid:=by
 constructor
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·intro v e h;dsimp only [plan];omega
 ·decide
 ·decide
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999951758066*t+2434117236181*n₀+1216953593743*n₁-1123009524010*n₃-74755763747*tau+30970622024*E<=295147474633166474
attribute [local irreducible] rankKerD localMoment in
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 have hn:0<=t:=hz.trans ht
 apply bad
 refine ⟨width,?_,?_,?_⟩
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;>
   linarith only[h,hn,hn0,hn1,hv,he,hz]
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 uAC0.plan.Pass q t n₀ n₁ n₃ E tau
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:295248000000<=1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E):
 udx q t n₀ n₁ n₃ E tau:=by
 by_cases good:uAC0.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact good
 have w0:uAC0.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [uAC0.plan]
  constructor <;> norm_num <;> linarith only[ec,tight42,ht,hv,hn0,hn1]
 have f0:=uAC0.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w0 good
 unfold uAC0.rawFail at f0
 exfalso
 linarith only[row,f0,ec,plane,ht,hn0,hz]
theorem pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact uAC0.pay hq f window kcap hi n3 d red S P Az native gap pass
end uAC0
end ProximityPrize.SubmissionBinaryLower
