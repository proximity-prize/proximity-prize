import ProximityPrize.SubmissionBinaryLower.BandSystem70
import ProximityPrize.SubmissionBinaryLower.OuterCapture72
import ProximityPrize.SubmissionBinaryLower.TopBand70Price
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
section ProofsBandPrice70
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => AHu (Polynomial K)
open scoped Classical
abbrev Key:=(ℕ×ℕ×ℕ×ℕ) × ℕ
def Cell (m s:ℕ) (e:ℕ×ℕ×ℕ×ℕ):=e.1+e.2.1<=s/\ depth e<m/\ (e.2.1<2 \/e.2.2.1=0)
def Cc0 (q T:ℕ) (u:Key):=u.2<T+1-q*A1d u.1
structure Chart (A:Type) (p:Key->Prop) where
  f:A->Key
  inj:Function.Injective f
  mem:∀u,(∃x,f x=u)↔p u
theorem oY {A B:Type} [Fintype A] [Fintype B] {p q:Key->Prop}
    (a:Chart A p) (b:Chart B q) (h:∀u,p u↔q u):Fintype.card A=Fintype.card B:=by
  have eq:Set.range a.f=Set.range b.f:=Set.ext (fun u=>(a.mem u).trans ((h u).trans (b.mem u).symm))
  exact Fintype.card_congr (((Equiv.ofInjective a.f a.inj).trans (show Set.range a.f ≃ Set.range b.f from by rw[eq])).trans
    (Equiv.ofInjective b.f b.inj).symm)
def Gec (m s q T:ℕ):Chart (sS m s q T) (fun u=>Cell m s u.1/\ Cc0 q T u) where
  f x:=(x.1.1,x.2.val)
  inj:=by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ h
    change (a,b)=(c,d) at h
    cases Prod.mk.inj h with
    | intro e g=>cases e;cases g;rfl
  mem:=by
    rintro ⟨⟨k,j,a,b⟩,i⟩
    constructor
    . rintro ⟨⟨⟨e,he⟩,⟨t,ht⟩⟩,h⟩
      change (e,t)=((k,j,a,b),i) at h
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj h
      exact ⟨(ujg _ _ _ _ _ _).mp he,ht⟩
    . rintro ⟨hc,ht⟩
      exact ⟨⟨⟨_,(ujg m s k j a b).mpr hc⟩,i,ht⟩,rfl⟩
def LJs {A:Type} {p:Key->Prop} (a:Chart A p) (q:Key->Prop):
    Chart {x:A//q (a.f x)} (fun u=>p u/\ q u) where
  f x:=a.f x.1
  inj:=fun _ _ h=>Subtype.ext (a.inj h)
  mem:=by
    intro u
    rw [<-a.mem]
    constructor
    . rintro ⟨x,rfl⟩
      exact ⟨⟨x.1,rfl⟩,x.2⟩
    . rintro ⟨⟨x,rfl⟩,h⟩
      exact ⟨⟨x,h⟩,rfl⟩
def ImQ (n m s r J q T:ℕ):Chart (BQv n m s r J q T)
    (fun u=>(Cell n s u.1/\ Cc0 q T u)/\ Ciu m r J u.1):=
  LJs (Gec n s q T) (fun u=>Ciu m r J u.1)
theorem Idr (n m s J q T:ℕ) (hn:m<=n) (hj:2*m+s<=J+2):
    Fintype.card (BQv n m s s J q T)=Fintype.card (sS m s q T):=by
  refine oY (ImQ _ _ _ _ _ _ _) (Gec _ _ _ _) ?_
  rintro ⟨⟨k,j,a,b⟩,i⟩
  simp only[Cell,depth,Ciu,Cc0,A1d]
  omega
def Omo {A B:Type} {p q:Key->Prop} (a:Chart A p) (b:Chart B q)
    (hd:∀u,p u ->q u ->False):Chart (A ⊕ B) (fun u=>p u \/q u) where
  f:=Sum.elim a.f b.f
  inj:=by
    rintro (x|x) (y|y) h
    . exact congrArg _ (a.inj h)
    . exact False.elim (hd (b.f y) ((a.mem _).mp ⟨x,h⟩) ((b.mem _).mp ⟨y,rfl⟩))
    . exact False.elim (hd (a.f y) ((a.mem _).mp ⟨y,rfl⟩) ((b.mem _).mp ⟨x,h⟩))
    . exact congrArg _ (b.inj h)
  mem:=by
    intro u
    rw [<-a.mem,<-b.mem]
    constructor
    . rintro ⟨x|y,h⟩
      . exact .inl ⟨x,h⟩
      . exact .inr ⟨y,h⟩
    . rintro (⟨x,h⟩|⟨x,h⟩)
      . exact ⟨.inl x,h⟩
      . exact ⟨.inr x,h⟩
def len (q T j k b:ℕ):ℕ:=T+1-q*(k+j+2*b)
abbrev High (s r q T:ℕ) (N:ℕ->ℕ->ℕ):=
  Σ h:Fin (s-r),Σ k:Fin (h.val+1),Σ b:Fin (N (s-h.val) k.val),Fin (len q T (s-h.val) k.val b.val)
def upper (s r q T:ℕ) (N:ℕ->ℕ->ℕ):Chart (High s r q T N)
    (fun u=>r<u.1.2.1/\ u.1.1+u.1.2.1<=s/\ u.1.2.2.1=0/\
      u.1.2.2.2<N u.1.2.1 u.1.1/\ Cc0 q T u) where
  f v:=((v.2.1.val,s-v.1.val,0,v.2.2.1.val),v.2.2.2.val)
  inj:=by
    rintro ⟨⟨h,hh⟩,⟨k,hk⟩,⟨b,hb⟩,⟨i,hi⟩⟩ ⟨⟨j,hj⟩,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ h0
    change ((k,s-h,0,b),i)=((x,s-j,0,y),z) at h0
    simp only [Prod.mk.injEq,true_and] at h0
    have he:h=j:=by omega
    subst j
    obtain ⟨⟨rfl,_,rfl⟩,rfl⟩:=h0
    rfl
  mem:=by
    rintro ⟨⟨k,j,a,b⟩,i⟩
    constructor
    . rintro ⟨⟨⟨t,ht⟩,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩,h⟩
      change ((x,s-t,0,y),z)=((k,j,a,b),i) at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩:=h
      change x<t+1 at hx
      exact ⟨show r<s-t by omega,show x+(s-t)<=s by omega,rfl,hy,hz⟩
    . rintro ⟨hj,hk,ha,hb,hi⟩
      change a=0 at ha
      subst a
      change r<j at hj
      change k+j<=s at hk
      have e:s-(s-j)=j:=by omega
      refine ⟨⟨⟨s-j,by omega⟩,⟨k,?_⟩,⟨b,?_⟩,⟨i,?_⟩⟩,?_⟩
      . exact (show k<s-j+1 by omega)
      . change b<N (s-(s-j)) k
        rw[e];exact hb
      . change i<len q T (s-(s-j)) k b
        rw[e];exact hi
      . change ((k,s-(s-j),0,b),i)=_
        rw[e]
abbrev Low (m s r q T:ℕ):={x:sS m s q T//x.1.1.2.1<=r}
def LYz (m s r q T:ℕ) (N:ℕ->ℕ->ℕ):
    Chart (Low m s r q T ⊕ High s r q T N)
    (fun u=>((Cell m s u.1/\ Cc0 q T u)/\ u.1.2.1<=r) \/
      (r<u.1.2.1/\ u.1.1+u.1.2.1<=s/\ u.1.2.2.1=0/\
      u.1.2.2.2<N u.1.2.1 u.1.1/\ Cc0 q T u)):=
  Omo (LJs (Gec m s q T) (fun u=>u.1.2.1<=r)) (upper s r q T N)
    (fun _ h g=>not_le.mpr g.1 h.2)
def CJf (m _j k:ℕ):ℕ:=m-k
def Bzl (J j k:ℕ):ℕ:=(J+2-j-k)/2
theorem LJP (m s r q T:ℕ) (hr:1<=r):
    Fintype.card (sS m s q T)=Fintype.card (Low m s r q T)+Fintype.card (High s r q T (CJf m)):=by
  rw[<-Fintype.card_sum]
  refine oY (Gec _ _ _ _) (LYz m s r q T (CJf m)) ?_
  rintro ⟨⟨k,j,a,b⟩,i⟩
  simp only[Cell,depth,Cc0,A1d,CJf]
  omega
theorem LJO (n m s r J q T:ℕ) (hr:1<=r) (hn:m<=n) (hn':J<n) (hj:2*m+r<=J+2):
    Fintype.card (BQv n m s r J q T)=Fintype.card (Low m s r q T)+Fintype.card (High s r q T (Bzl J)):=by
  rw[<-Fintype.card_sum]
  refine oY (ImQ _ _ _ _ _ _ _) (LYz m s r q T (Bzl J)) ?_
  rintro ⟨⟨k,j,a,b⟩,i⟩
  simp only[Cell,depth,Ciu,Cc0,A1d,Bzl]
  omega
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => AHu (Polynomial K)
open scoped Classical
def block (q T j k n:ℕ):ℤ:=∑ b∈Finset.range n,(len q T j k b:ℤ)
def line (q T j:ℕ) (N:ℕ->ℕ->ℕ) (h:ℕ):ℤ:=
  ∑ k∈Finset.range h,block q T j k (N j k)
def count (s r q T:ℕ) (N:ℕ->ℕ->ℕ):ℤ:=
  ∑ h∈Finset.range (s-r),line q T (s-h) N (h+1)
theorem FlB (s r q T:ℕ) (N:ℕ->ℕ->ℕ):
    (Fintype.card (High s r q T N):ℤ)=count s r q T N:=by
  simp only [High,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
  unfold count line block
  simp only [<-Fin.sum_univ_eq_sum_range]
theorem Mt7 (q T H j k u v:ℕ) (hu:u<=v):
    block q T j k v-block q (T-H) j k u<=
      ((v:ℤ)-u)*(T+1)+(u:ℤ)*H:=by
  have aux:block q T j k u<=block q (T-H) j k u+(u:ℤ)*H:=by
    unfold block
    have z:(u:ℤ)*H=∑ _∈Finset.range u,(H:ℤ):=by simp
    rw [z,<-Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    unfold len
    omega
  induction v,hu using Nat.le_induction with
  | base=>simpa using (by linarith:block q T j k u-block q (T-H) j k u<=(u:ℤ)*H)
  | succ v hv ih=>
    have e:block q T j k (v+1)=block q T j k v+len q T j k v:=Finset.sum_range_succ _ _
    have w:(len q T j k v:ℤ)<=(T:ℤ)+1:=by unfold len;omega
    rw [e];push_cast;linarith
theorem Mt6 (q T H j k u v:ℕ) (hu:u<=v) (h:j+k+2*v<=30000):
    ((v:ℤ)-u)*((T:ℤ)+1-30000*q)<=
      block q T j k v-block q (T-H) j k u:=by
  have aux:block q (T-H) j k u<=block q T j k u:=by
    apply Finset.sum_le_sum
    intro b _
    unfold len
    omega
  induction v,hu using Nat.le_induction with
  | base=>simpa using sub_nonneg.mpr aux
  | succ v hv ih=>
    have e:block q T j k (v+1)=block q T j k v+len q T j k v:=Finset.sum_range_succ _ _
    have bd:=Nat.mul_le_mul_left q (show k+j+2*v<=30000 by omega)
    rw[Nat.mul_comm q 30000] at bd
    have w:(T:ℤ)+1-30000*q<=len q T j k v:=by unfold len;omega
    rw [e];push_cast;linarith [ih (by omega)]
def O1 (j k:ℕ):ℤ:=(Bzl 25371 j k:ℤ)-Bzl 25366 j k
theorem OsZ (j h:ℕ) (he:j+h<=4352):
    2*(∑k∈Finset.range h,O1 j k)<=5*h+1:=by
  have e:∑k∈Finset.range h,O1 j k=
      2*h+(Bzl 25371 j 0:ℤ)-Bzl 25371 j h:=by
    induction h with
    | zero=>simp
    | succ h ih=>
      rw[Finset.sum_range_succ,ih (by omega)]
      unfold O1 Bzl
      omega
  rw[e]
  unfold Bzl
  omega
theorem shared (q T H j k:ℕ) (he:j+k<=4352) (hH:H<=42*q):
    block q T j k (Bzl 25371 j k)-block q (T-H) j k (Bzl 25366 j k) -
    (block q T j k (CJf 12162 j k)-block q (T-H) j k (CJf 12160 j k))<=
      (O1 j k-2)*(T+1)+610000*q:=by
  have hu:=Mt7 q T H j k (Bzl 25366 j k) (Bzl 25371 j k) (by unfold Bzl;omega)
  have hl:=Mt6 q T H j k (CJf 12160 j k) (CJf 12162 j k)
    (by unfold CJf;omega) (by unfold CJf;omega)
  have diff:(CJf 12162 j k:ℤ)-CJf 12160 j k=2:=by unfold CJf;omega
  have MO:(Bzl 25366 j k:ℤ)*H<=550000*q:=by
    have he:=Nat.mul_le_mul (show Bzl 25366 j k<=13000 by unfold Bzl;omega) hH
    exact_mod_cast (show Bzl 25366 j k*H<=550000*q by omega)
  rw [diff] at hl
  unfold O1
  linarith only [hu,hl,MO]
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => AHu (Polynomial K)
open scoped Classical
def MO (q T H j h:ℕ) (A B:ℕ->ℕ->ℕ):ℤ:=
  line q T j A (h+1)-line q (T-H) j B h
theorem Ep5 (q T H j h:ℕ) (he:j+h=4352) (hH:H<=42*q):
    2*(MO q T H j h (Bzl 25371) (Bzl 25366)-MO q T H j h (CJf 12162) (CJf 12160))<=
    (3*(h:ℤ)-3303)*(T+1)+(1220000*(h:ℤ)+730000000)*q:=by
  have hu:=Mt7 q T H j h 0 (Bzl 25371 j h) (by omega)
  have hl:=Mt6 q T H j h 0 (CJf 12162 j h) (by omega) (by unfold CJf;omega)
  have n1:(Bzl 25371 j h:ℤ)=10510:=by unfold Bzl;omega
  have n2:(CJf 12162 j h:ℤ)=12162-h:=by unfold CJf;omega
  have z:block q (T-H) j h 0=0:=by simp [block]
  rw[n1,z] at hu
  rw[n2,z] at hl
  push_cast at hu hl
  have sum:line q T j (Bzl 25371) h-line q (T-H) j (Bzl 25366) h-
      (line q T j (CJf 12162) h-line q (T-H) j (CJf 12160) h)<=
      ((∑k∈Finset.range h,O1 j k)-2*h)*(T+1)+610000*h*q:=by
    have l:=Finset.sum_le_sum (s:=Finset.range h)
      (fun k hk=>shared q T H j k (by have:=Finset.mem_range.mp hk;omega) hH)
    simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.sum_mul,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul] at l
    unfold line
    linarith only[l]
  have g:=mul_le_mul_of_nonneg_right (OsZ j h he.le) (show (0:ℤ)<=T+1 by positivity)
  have step (N:ℕ->ℕ->ℕ):line q T j N (h+1)=line q T j N h+block q T j h (N j h):=
    Finset.sum_range_succ _ _
  unfold MO
  rw[step,step]
  linarith only[hu,hl,sum,g,show (0:ℤ)<=q by positivity,show (0:ℤ)<=(h:ℤ)*q by positivity]
theorem LRe (q T H r s:ℕ) (hs:r<s) (A B:ℕ->ℕ->ℕ):
    count s r q T A-count (s-1) r q (T-H) B=
      ∑h∈Finset.range (s-r),MO q T H (s-h) h A B:=by
  unfold count MO
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [show s-r=s-1-r+1 by omega,Finset.sum_range_succ']
  have hz:line q (T-H) (s-0) B 0=0:=by simp [line]
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro h _
  rw [show s-1-h=s-(h+1) by omega]
theorem OoS (q T H:ℕ) (hH:H<=42*q):
    count 4352 952 q T (Bzl 25371)-count 4351 952 q (T-H) (Bzl 25366) -
    (count 4352 952 q T (CJf 12162)-count 4351 952 q (T-H) (CJf 12160))<=
    (3052350:ℤ)*(T+1)+5000000000000*q:=by
  have GVT (n:ℕ) (hn:n<=3400):
      4*∑h∈Finset.range n,(MO q T H (4352-h) h (Bzl 25371) (Bzl 25366)-
        MO q T H (4352-h) h (CJf 12162) (CJf 12160))<=
      (3*(n:ℤ)*(n-1)-6606*n)*(T+1)+(1220000*(n:ℤ)*(n-1)+1460000000*n)*q:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw[Finset.sum_range_succ]
      push_cast
      linarith only[ih (by omega),Ep5 q T H (4352-n) n (by omega) hH]
  have h:=GVT 3400 le_rfl
  rw [Finset.sum_sub_distrib] at h
  rw [LRe q T H 952 4352 (by decide),LRe q T H 952 4352 (by decide)]
  change 4*((∑h∈Finset.range (4352-952),_)-(∑h∈Finset.range (4352-952),_))<=_ at h
  push_cast at h
  linarith only[h,show (0:ℤ)<=q by positivity]
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => AHu (Polynomial K)
open scoped Classical
theorem JsF (q T H:ℕ) (hH:H<=42*q):
    (Fintype.card (BQv (pad 25371) 12162 4352 952 25371 q T):ℤ)-
      Fintype.card (BQv (pad 25371-2) 12160 4351 952 25366 q (T-H))<=
    (Fintype.card (sS 12162 4352 q T):ℤ)-Fintype.card (sS 12160 4351 q (T-H))+
     ((3052350:ℤ)*(T+1)+5000000000000*q):=by
  rw[LJO _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
     LJO _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
     LJP 12162 4352 952 q T (by decide),LJP 12160 4351 952 q (T-H) (by decide)]
  push_cast
  rw [FlB,FlB,FlB,FlB]
  linarith only[OoS q T H hH]
end
end ProximityPrize.SubmissionBinaryLower.uia
end ProofsBandPrice70
section ProofsOuterBand72
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH uda
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
open uia
open scoped Classical
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem SMe {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:J<=JB) (hJ:5<=J)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (total:totalDegree F=5)
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (Uu:(F.coeff 1).natDegree=4)
  (AsU:∀ r,orders (reg r)=2\/orders (reg r)=1/\
    ((F.coeff 0).coeff 5).eval (Polynomial.C (x (reg r)))=0/\und.Uu F (x (reg r))=0)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (lY:∀j,yN (F.coeff 1) (x (KG j))=0)
  (K8:∀ i,a i≠0) (hf0:∀ i,(localized (x (KG i)) (y (KG i)) fc).coeff 0=a i*L i)
  (l:ℕ) (hl:l<s) (rho:I->ℕ) (hp:∀i,1<=rho i) (hb:∀i,rho (KG i)=l)
  (hx:∀i,rho i<s ->∃j,KG j=i)
  (hm:∀i,AJg i<=pad J) (he:∀i,AWH i<=J)
  {hE:(K[X])[X]} {bd Mx Nz Dw:ℕ} (gate:uiU.Gate F hE H)
  (Egh:AAE w F<=Dw+5*w) (lm:W+(J-4)*Dw<2*Mx) (ln:T+(J-4)*H<Nz)
  (AN3:(∑ i,Fintype.card (BQv (pad J) (AJg i) s (rho i) (uo0 J s (rho i)) q T))+
    (∑ r,Fintype.card (uom.CDE (orders (reg r)) (AJg (reg r)) s (AJv r) J q (T+s*H)))+
    Fintype.card (ud2 B l JB T H AWH)+
    Module.finrank K (uiU.Batch hE s bd Mx Nz H)+
    Fintype.card (AMF w (W-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w W s q T J)+
    (∑ i,Fintype.card (BQv (pad J-orders i) (AJg i-orders i) (s-1) (rho i) (uo0 J s (rho i)-5) q (T-H)))+
    Fintype.card (ud7 B l JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),
   uiU.B1n F (source q T u) hE bd/\
   resultant F (source q T u) 1 s≠0/\totalDegree (source q T u)<=J/\
   (∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (AJg i))/\
   (∀ r:R,∀ l<AJv r,∀ j,ALw (AJg (reg r)) (orders (reg r)) s<=2*l+j ->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,BW5 (localized (x (KG r)) (y (KG r)) fc) (a r) (L r) (AWH r)
    (A4t (x (KG r)) (y (KG r)) u)):=by
 classical
 let U:=AMF w W s q T J->K
 let V:=AV K AJg orders rho J s q T H
 let C:=ud7 B l JB T H AWH db->K
 let bx:=x ∘ KG
 let byv:=y ∘ KG
 let bf (r:B):=localized (bx r) (byv r) fc
 let At7:(U×V)→ₗ[K](Ajn K w W s q T×V):=
  ((udH.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let BAt:=(udH.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let CWS:=(uia.EsL AJg orders rho x y fc).comp
  (At7.comp (LinearMap.fst K (U×V) C))
 let Boy:((U×V)×C)→ₗ[K]((r:R)->uom.CDE (orders (reg r)) (AJg (reg r)) s (AJv r) J q (T+s*H)->K):=
  LinearMap.pi (fun i=>
   (uom.IfE F (x (reg i)) (y (reg i)) (orders (reg i)) (AJg (reg i)) (AJv i) J (T+s*H)).comp BAt)
 let zread (i:B):C→ₗ[K] ut0 K l JB T H (db i) (AWH i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] EsU K l JB T H (AWH i):=
  (ug8.urh (bf i) (a i) (L i)
   (uia.residual AJg orders rho x y fc (KG i))).comp
   ((At7.comp (LinearMap.fst K (U×V) C)).prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BDt:((U×V)×C)→ₗ[K](ud2 B l JB T H AWH->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let GZp:=(uiU.Flz F hE w W s q T H bd Mx Nz J).comp BAt
 let rows:=CWS.prod (Boy.prod (BDt.prod GZp))
 have bz (uvz:(U×V)×C) (h:BDt uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0<w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H:=
  umH.Sharp.FW3 (by omega) _ _ (hy (KG r)) fc F heq height AY6 slope (lY r) j
 have K3:=M6X hw0 fc (J:=5) (by rw[<-heq,total])
 have AV0 (u:U) (v:V)
   (h:uia.EsL AJg orders rho x y fc (udH.extend w W s q T J u,v)=0):=
   Sjf AJg orders rho x y fc hw0 hs hJ hH hm hy K3 hfc
     (udH.extend w W s q T J u,v)
     (M6X hw0 _ (u5o hw0 u)) h
 have unique:∀ u,rows u=0 ->out u=0 ->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:uia.EsL AJg orders rho x y fc (udH.extend w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:udH.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=by
   funext i
   have con:=AV0 u v p i
   rw[uu] at con
   let g:=uia.residual AJg orders rho x y fc (J:=J) (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (H:=H) i
   have eg:g (0,v)=0-localized (x i) (y i) fc*DQM (DPR (v i)):=by
    change localized (x i) (y i) (decode (width q T) (0:Ajn K w W s q T)) -(localized (x i) (y i) fc*DQM (DPR (v i)))=_
    have zz:localized (x i) (y i) (decode (width q T) (0:Ajn K w W s q T))=0:=(A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (x i) (y i)).map_zero
    rw[zz]
   unfold g at eg
   rw[eg] at con
   apply S77 (hp i) _ (ord i) (ATb i) _ (v i) con
   intro hi
   obtain ⟨j,rfl⟩:=hx i hi
   exact ⟨by rw[hf0];exact mul_ne_zero (K8 j) (A6n j),fun t=>(hf j t).slope⟩
  have ez:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2.1) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=uia.residual AJg orders rho x y fc (J:=J) (W:=W) (s:=s) (q:=q) (T:=T) (H:=H) (KG i)
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    ((udH.extend w W s q T J u,v),zread i z)=0 at et
   rw[uu,vz,show ((0:Ajn K w W s q T),(0:V))=0 from rfl] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (l+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (B5D _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.FW4 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (A6n i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K (RV K AJg rho J s q T ×
    (((r:R)->uom.CDE (orders (reg r)) (AJg (reg r)) s (AJv r) J q (T+s*H)->K)×((ud2 B l JB T H AWH->K)×uiU.Batch hE s bd Mx Nz H)))+
    Module.finrank K (AMF w (W-AAE w F) (s-1) q (T-UT q F)
     (J-5)->K)<Module.finrank K ((U×V)×C):=by
  simp only[RV,U,V,C,AV,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id,Module.finrank_pi,Module.finrank_pi_fintype,Finset.card_univ,nsmul_eq_mul] using AN3
 have sz':Module.finrank K (RV K AJg rho J s q T ×
    (((r:R)->uom.CDE (orders (reg r)) (AJg (reg r)) s (AJv r) J q (T+s*H)->K)×((ud2 B l JB T H AWH->K)×uiU.Batch hE s bd Mx Nz H)))+
    Module.finrank K (AMF w (W-AAE w F) (s-F.natDegree) q (T-UT q F)
     (J-totalDegree F)->K)<Module.finrank K ((U×V)×C):=by
  rw[slope,total]
  exact sz
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=F9k rows out
  (GRs F w W s q T J) unique sz'
 let U':=udH.extend w W s q T J u
 have hp:uia.EsL AJg orders rho x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=IDI F w W s q T J hw0 ADE (by omega) inv Ai0 u notBad
 let v':=IdN AJg orders rho v
 let v0:Aux K AJg orders s 1 q T H:=fun i=>GTt (Nat.sub_le_sub_right (hm i) (orders i)) (v' i)
 have UZ:GZp ((u,v),z)=0:=congrArg (fun p=>p.2.2.2) zero
 have KX:=uiU.RA (b:=bd) (M:=Mx) (N:=Nz) (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) hw0 hJ slope inv AY6 Uu height Egh gate lm ln U' (u5o hw0 u) UZ
 refine ⟨U',v0,KX,slope ▸ proper,u5o hw0 u,?_,?_,?_⟩
 . intro i
   exact S7k (hm i) (v' i) _ _ (ord i) (AV0 u v hp i).1
 .have er:Boy ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:uom.IfE F (x (reg i)) (y (reg i)) (orders (reg i)) (AJg (reg i)) (AJv i) J (T+s*H) U'=0:=
   congrFun er i
  exact uom.OgY F (x (reg i)) (y (reg i)) (orders (reg i)) (AJg (reg i)) (AJv i) J H hw0
   (hy (reg i)) height U' eo (AY6 0) Uu.le inv (AsU i)
   (fun a _ h=>u5n (upw.mp (u5o hw0 u)) a h) l j hl lo hi
 .have eb:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2.1) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=uia.residual AJg orders rho x y fc (J:=J) (W:=W) (s:=s) (q:=q) (T:=T) (H:=H) (KG i)
  change ug8.urh (bf i) (a i) (L i) g ((U',v),zread i z)=0 at e
  have gr (j:ℕ) (hj:j<AWH i):Bounds ((g (U',v)).coeff j) (l+2*j) JB T:=by
    have hr:rho (KG i)<s:=by rw[hb];exact hl
    have h:=(AV0 u v hp (KG i)).2 hr j (by rw[uo0,if_pos hr];have:=he i;omega)
    rw[uo0,if_pos hr,hb] at h
    exact h.mono le_rfl hJB le_rfl
  have ht:=Rtk (bf i) (a i) (L i) g ((U',v),zread i z)
    hH (hd i) (hf i) (ha i) (hL i) gr e
  have hs':=restore (bf i) (a i) (L i) (hf0 i) (AWH i)
    (g (U',v)) (DQM (v' (KG i))) ht
  change BW5 (bf i) (a i) (L i) (AWH i)
    (localized (x (KG i)) (y (KG i)) (decode (width q T) U') -bf i*DQM (v' (KG i))+bf i*DQM (v' (KG i))) at hs'
  rwa [sub_add_cancel] at hs'
section
open ucK uck ucz ubo ujb
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem K6 (n:ℕ) (h:n<=5):
  Bounds ((X:AEG K)^n) 0 5 0:=by
 have o:ukd.BQl (Ahq:AHu (Polynomial K)) 0 1 0:=
  ukd.Cck
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:AEG K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem Jtc {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:J<=JB) (hJ:5<=J)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (AZg:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
  (cover:∀ i∈AZg,∃ r,reg r=i/\br r=depth)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (Ai0:Irreducible (AZy F))
  (ATb:∀ i,∃ a b,a+b=k i/\AVm (localized (x i) (y i) fc) a b≠0)
  (hy:∀ i,(y i).natDegree<=q)
  (total:totalDegree F=5)
  (AsU:∀ r,k (reg r)=2\/k (reg r)=1/\
    ((F.coeff 0).coeff 5).eval (Polynomial.C (x (reg r)))=0/\und.Uu F (x (reg r))=0)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (L:E->AEG K) (db:E->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (er5:∀ i,er i<=5) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (BTn:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:AEG K)^(er r)*L r)
  (lY:∀j,yN (F.coeff 1) (x (ex j))=0)
  (l:ℕ) (hl:l<s) (rho:I->ℕ) (hp:∀i,1<=rho i) (hb:∀i,rho (ex i)=l)
  (hx:∀i,rho i<s ->∃j,ex j=i)
  (hm:∀i,m i<=pad J) (he:∀i,be i<=J)
  {hE:(K[X])[X]} {bd Mx Nz Dw:ℕ} (gate:uiU.Gate F hE H)
  (Egh:AAE w F<=Dw+5*w) (lm:W+(J-4)*Dw<2*Mx) (ln:T+(J-4)*H<Nz)
  (AN3:(∑ i,Fintype.card (BQv (pad J) (m i) s (rho i) (uo0 J s (rho i)) q T))+
    (∑ r:R,Fintype.card (uom.CDE (k (reg r)) (m (reg r)) s (br r) J q (T+s*H)))+
    Fintype.card (ud2 E l JB T H be)+
    Module.finrank K (uiU.Batch hE s bd Mx Nz H)+
    Fintype.card (AMF w (W-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w W s q T J)+
    (∑ i,Fintype.card (BQv (pad J-k i) (m i-k i) (s-1) (rho i) (uo0 J s (rho i)-5) q (T-H)))+
    Fintype.card (ud7 E l JB T H be db)):
  ∃ (Q':Nd (Polynomial K)) (AkO:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
   AkO.card<=Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=
    YJ Q' (x i) (y i)+(if i∈AZg then 2*depth else 0))/\
   ∀ z∉AkO,uiU.Clear x F hE z->∀ (P:K[X]) (AGy:Finset I),P.natDegree<=w->ABm (ZG F z) P=0 ->
    (∀ i,i∈AGy↔P.eval (x i)=(y i).eval z) ->
    W<2*bd*hE.natDegree+(∑ i,if i∈AGy then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,KX,proper,Bkh,ABd,rtests,etests⟩:=SMe hw hs hH hJB hJ x y hy k m reg ex br be
  fc F heq height irr slope inv Ai0 total AY6 Uu AsU ord ATb (fun i=>(X:AEG K)^er i) L db hd A6n
  (fun i=>K6 (er i) (er5 i)) hL lY
  (fun i=>pow_ne_zero _ X_ne_zero) BTn l hl rho hp hb hx hm he gate Egh lm ln AN3
 have bound:=uq4 F (source q T u) s J (AY6 0) Uu.le Bkh
 exact M7R hw hs x y reg ex AZg depth k m b br be er cover Ya
  fc F heq height irr slope inv A5d hwf Uu ord
  (fun r=>(AsU r).imp_right fun h=>⟨h.1,h.2.2⟩) AsA u v KX proper bound ABd rtests L BTn etests
end
end ProximityPrize.SubmissionBinaryLower.udj
end ProofsOuterBand72
section ProofsTopBand70Core
namespace ProximityPrize.SubmissionBinaryLower.une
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
noncomputable def uty {E:Finset I} (zc:Finset I) (i:↥E):ℕ:=if i.val∈zc then 0 else 1
theorem u82 (AQi AQ5:ℕ) (hj:1<=AQ5) (E zc:Finset I) (sub:zc⊆E) (T H:ℕ) (ht:H<=T) (b:ℕ) (cost extra:ℤ)
 (cs:(b:ℤ)*(AQi+b)=cost) (es:(b:ℤ)*(AQi+b)*(AQ5+1)+(b:ℤ)*(b-1)*(3*(AQi:ℤ)+1+4*b)=extra):
  (Fintype.card (ud2 ↥E AQi AQ5 T H (fun _=>b)):ℤ) -
   Fintype.card (ud7 ↥E AQi AQ5 T H (fun _=>b) (uty zc))<=
   (E.card:ℤ)*(cost*((T:ℤ)+1)+extra*H) -(zc.card:ℤ)*cost*((T:ℤ)+1):=by
 have single (db:ℕ) (one:ℤ) (hd:db=0/\one=1\/db=1/\one=0):
   (∑ i:Fin b,(((ugH AQi AQ5 T H i.val).card:ℤ)-(ugN AQi AQ5 T H db i.val).card))<=
    cost*((T:ℤ)+1)+extra*H-cost*(one*((T:ℤ)+1)):=by
  have c:(∑ j∈Finset.range b,((AQi:ℤ)+2*j+1))=cost:=by rw[u87,cs]
  have d:(∑ j∈Finset.range b,((AQi:ℤ)+2*j+1)*(AQ5+1+6*(j:ℤ)))=extra:=by rw[u86,es]
  rw[<-c,<-d,<-Fin.sum_univ_eq_sum_range,<-Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,<-Finset.sum_add_distrib,<-Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[BMC,BMC]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db<=AQ5+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have h0:0<=((AQi:ℤ)+2*(i:ℕ)+1)*H:=by positivity
  have h3:0<=((AQi:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>norm_num<;>linarith only[h0,h3]
 have jJ (i:↥E):
    (∑ j:Fin b,(((ugH AQi AQ5 T H j.val).card:ℤ)-(ugN AQi AQ5 T H (uty zc i) j.val).card))<=
    cost*((T:ℤ)+1)+extra*H-cost*((if i.val∈zc then (1:ℤ) else 0)*((T:ℤ)+1)):=by
  apply single
  unfold uty
  split<;>simp
 have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>jJ i
 have cnt:(∑ i:↥E,if i.val∈zc then (1:ℤ) else 0)=(zc.card:ℤ):=by
  have eq:E.filter (·∈zc)=zc:=
   (Finset.filter_mem_eq_inter).trans (Finset.inter_eq_right.mpr sub)
  rw[<-Finset.attach_eq_univ]
  simpa only[<-Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one] using
   (Finset.sum_attach E (fun i=>if i∈zc then (1:ℤ) else 0))
 rw[Finset.sum_sub_distrib,<-Finset.mul_sum,<-Finset.sum_mul,cnt,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,nsmul_eq_mul] at all
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum]
 simp only[Finset.sum_sub_distrib] at all
 linarith only[all]
theorem Bcj {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (zc:Finset I) (sub:zc⊆oX f) (T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 ↥(oX f) 952 25371 T H (fun _=>3648)):ℤ) -
   Fintype.card (ud7 ↥(oX f) 952 25371 T H (fun _=>3648) (uty zc))<=
   ((oX f).card:ℤ)*(16780800*((T:ℤ)+1)+657908420544*H) -(zc.card:ℤ)*16780800*((T:ℤ)+1):=by
 exact u82 952 25371 (by decide) (oX f) zc sub T H ht 3648 _ _ (by norm_num) (by norm_num)
section
open ujb ufW ucV
local notation (priority := high) "X" => Polynomial.X
noncomputable def uo7 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 Finset.univ.filter fun i=>f.k i=2/\yY f i/\
  ((yN (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 \/
   (yN (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0)/\
  (taylor (Tg Kc Kl q i) (yN (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4=0
theorem Jt5 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):uo7 f⊆oX f:=by
 intro i h
 obtain ⟨two,KG,hc,_⟩:=(Finset.mem_filter.mp h).2
 exact ukj.mpr ⟨two,KG,hc⟩
private theorem K7 {R:Type*} [CommRing R] (p:R[X]) (x:R) (n k:ℕ)
  (d:p.natDegree<n):
  (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)):=by
 nth_rw 1 [p.as_sum_range' n d]
 simp only[map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
private theorem K5 (p:K[X][X]) (x:K[X]) (de:p.natDegree<=5):
  (taylor x p).coeff 3=p.coeff 3:=by
 rw[K7 _ _ 6 _ (de.trans_lt (by decide))]
 have four:(4:K[X])=0:=by
  rw[show (4:K[X])=2*2 by ring,CharTwo.two_eq_zero,zero_mul]
 have ten:(10:K[X])=0:=by
  rw[show (10:K[X])=2*5 by ring,CharTwo.two_eq_zero,zero_mul]
 simp only[Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
  show Nat.choose 0 3=0 by decide,show Nat.choose 1 3=0 by decide,
  show Nat.choose 2 3=0 by decide,show Nat.choose 3 3=1 by decide,
  show Nat.choose 4 3=4 by decide,show Nat.choose 5 3=10 by decide,
  Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,four,ten,mul_zero,
  Nat.sub_self,pow_zero,mul_one,zero_add,add_zero]
theorem Sfx {Kc Kl:I->K} {q H:ℕ} (f:Model Kc Kl q)
  (height:UT q f.F<=H) (i:I) (one:f.k i=2) (KG:ueK.yY f i)
  (top:(yN (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0)
  (h4:(taylor (Tg Kc Kl q i) (yN (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4=0):
  ∃ L:AEG K,L≠0/\Bounds L 0 0 H/\
   (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc).coeff 0=
    (X:AEG K)^(2*f.k i-1)*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=Tg Kc Kl q i
 let g:=A3P x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:A3P x y (f.F.coeff 1)=0:=by
  change taylor y (yN (f.F.coeff 1) x)=0
  rw[show yN (f.F.coeff 1) x=0 from KG,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=ueK.EWU f i KG
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.B4r f i KG)
 have FnS:L.natDegree<=1:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[<-form,natDegree_X_pow] at d
  change (taylor y (yN (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(yN (f.F.coeff 0) x).natDegree<=5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(yN (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have ADK:(yN (f.F.coeff 0) x).coeff _=(yN (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at ADK
   have zx:=leadingCoeff_eq_zero.mp (ADK.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  rw[one] at d
  omega
 have K4:L.natDegree<=0:=by
  have ce:L.coeff 1=0:=by
   have h:g.coeff 4=0:=h4
   have fm:g=X^(2*f.k i-1)*L:=form
   rw[one,show (2*2-1:ℕ)=3 by decide] at fm
   rw[fm,show (4:ℕ)=1+3 by decide] at h
   simpa only [coeff_X_pow_mul] using h
  by_contra! high
  have ne:=leadingCoeff_ne_zero.mpr hn
  exact ne (by rw[leadingCoeff,show L.natDegree=1 by omega];exact ce)
 have hs (b:ℕ):(L.coeff b).natDegree<=H:=
  ueK.u1F f i height KG L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 .have support (a b j:ℕ) (nz:c3 (L.map C:AEG K) a b j≠0):
    a=0/\b<=0/\j<=H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=>e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans K4,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  .intro a b j nz
   simp[(support a b j nz).1]
  .intro a b j nz
   simpa using (support a b j nz).2.1
  .intro a b j nz
   simpa using (support a b j nz).2.2
 .change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
theorem Jt4 {Kc Kl:I->K} {q H:ℕ} (f:Model Kc Kl q)
  (height:UT q f.F<=H) (i:I) (hi:i∈uo7 f):
  ∃ r:ℕ,r<=5/\∃ L:AEG K,L≠0/\Bounds L 0 0 H/\
   (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc).coeff 0=
    (X:AEG K)^r*L:=by
 obtain ⟨two,KG,hc,h4⟩:=(Finset.mem_filter.mp hi).2
 rcases hc.symm with top|hc
 .obtain ⟨L,ln,bd,eq⟩:=Sfx f height i two KG top h4
  rw[two] at eq
  exact ⟨3,by decide,L,ln,bd,eq⟩
 refine ⟨5,by decide,?_⟩
 let x:=BinaryIRSProfile.domain i
 let y:=Tg Kc Kl q i
 let g:=A3P x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:A3P x y (f.F.coeff 1)=0:=by
  change taylor y (yN (f.F.coeff 1) x)=0
  rw[show yN (f.F.coeff 1) x=0 from KG,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L₀,Foo,lc,form₀⟩:=ueK.EWU f i KG
 rw[two] at Foo form₀
 change g=X^3*L₀ at form₀
 have h0c:L₀.coeff 0=0:=by
  have h:g.coeff 3=0:=(K5 _ y (natDegree_map_le.trans (f.degree 0))).trans hc
  rw[form₀,show (3:ℕ)=0+3 by decide] at h
  simpa only [coeff_X_pow_mul] using h
 let At7:=L₀.divX
 have hdiv:L₀=X*At7:=by
  simpa only [At7,h0c,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add L₀).symm
 have K2:g=X^4*At7:=by
  rw[form₀,hdiv,<-mul_assoc,<-pow_succ]
 have h1c:At7.coeff 0=0:=by
  have h:g.coeff 4=0:=h4
  rw[K2,show (4:ℕ)=0+4 by decide] at h
  simpa only [coeff_X_pow_mul] using h
 let L:=At7.divX
 have GcH:At7=X*L:=by
  simpa only [L,h1c,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add At7).symm
 have deg:L.natDegree<=0:=by
  dsimp only [L,At7]
  rw[natDegree_divX_eq_natDegree_tsub_one,natDegree_divX_eq_natDegree_tsub_one]
  omega
 have form:g=X^5*L:=by
  rw[K2,GcH,<-mul_assoc,<-pow_succ]
 have Cya:L₀≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.B4r f i KG)
 have hn:L≠0:=fun h=>Cya (by rw[hdiv,GcH,h,mul_zero,mul_zero])
 have hs (b:ℕ):(L.coeff b).natDegree<=H:=
  by
   dsimp only [L,At7]
   rw[coeff_divX,coeff_divX]
   apply ueK.u1F f i height KG L₀
   rw[two]
   exact form₀
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 .have support (a b j:ℕ) (nz:c3 (L.map C:AEG K) a b j≠0):
    a=0/\b<=0/\j<=H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=>e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  .intro a b j nz
   simp[(support a b j nz).1]
  .intro a b j nz
   simpa using (support a b j nz).2.1
  .intro a b j nz
   simpa using (support a b j nz).2.2
 .change p=_
  rw[ep,form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
end
noncomputable def ones {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 Finset.univ.filter fun i=>f.k i=1/\ ¬yY f i/\
   (yN (f.F.coeff 1) (BinaryIRSProfile.domain i)).natDegree<4/\
   (yN (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0
noncomputable def extra {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=oX f ∪ ones f
theorem HTn {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {i:I} (h:i∈ones f):f.k i=1:=
 (Finset.mem_filter.mp h).2.1
theorem DZX {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):
  (extra f).card=(oX f).card+(ones f).card:=by
 apply Finset.card_union_of_disjoint
 apply Finset.disjoint_left.mpr
 intro i hi ho
 have h:=(Finset.mem_filter.mp (uoc f hi)).2.1
 have t:=HTn ho
 omega
theorem EGg {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):(ones f).card<=count f.k 1:=by
 apply Finset.card_le_card
 exact fun i h=>Finset.mem_filter.mpr ⟨Finset.mem_univ i,HTn h⟩
noncomputable def weight {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 2*(8514*A+378*(regular f).card+1996*(three f).card+3648*(extra f).card)-1
noncomputable def lH {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 8514+(if i∈regular f then 378 else 0)+(if i∈three f then 1996 else 0)+(if i∈extra f then 3648 else 0)
noncomputable def AOV {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 (if i∈regular f then 378 else 0)+(if i∈extra f then 3648 else 0)
theorem uf1 (nr n₀ LG Lc E N:ℕ) (part:n₀+LG+Lc+nr+E=2097152):
  ((2*(8514*1476660+378*nr+1996*Lc+3648*N)-1:ℕ):ℤ)=
   AA7 n₀ LG Lc E N:=by
 have po:1<=2*(8514*1476660+378*nr+1996*Lc+3648*N):=by omega
 zify [po];unfold AA7;omega
theorem ugs {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (Az:Finset I) (many:A<=Az.card) (ACC:three f ⊆ Az):
  weight f<∑ i:I,if i∈Az then 2*lH f i else 2*AOV f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*lH f i else 2*AOV f i)=
    (if i∈Az then 2*8514 else 0)+
    (if i∈regular f then 2*378 else 0)+
    (if i∈three f then 2*1996 else 0)+
    (if i∈extra f then 2*3648 else 0):=by
  by_cases hA:i∈Az
  .by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈extra f<;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,lH]
  .have nt:i ∉ three f:=fun ht=>hA (ACC ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈extra f<;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,AOV]
 have ACa (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,ACa]
 unfold weight;have hA:A=1476660:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476660<=a)=>
  (by omega:2*(8514*1476660+378*r+1996*t+3648*e)-1<
   a*(2*8514)+r*(2*378)+t*(2*1996)+e*(2*3648)))
  Az.card (regular f).card (three f).card (extra f).card many
theorem BfO (k r t e l:ℕ) (hk:k<=3)
  (eq:ALw (8514+r+t+e) k 4352<=l+2*r):
  (2*8514:ℤ)+2*(t:ℤ)+2*(e:ℤ)+4352*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[ALw] at eq<;>omega
set_option maxRecDepth 18000 in
theorem ugl (w wf nr nt ne u73:ℕ) (h1:wf<=5671550) (h2:7296*ne+u73<=450000000/\ nt<=96471)
  (h3:w+2*378*nr<=2*(8514*1476660+378*nr+1996*nt+3648*ne)-1+u73+4352*(wf-1048574)):
  w<=46098870263:=by
 have up:wf-1048574<=4622976:=Nat.sub_le_sub_right h1 1048574
 have pos:1<=2*(8514*1476660+378*nr+1996*nt+3648*ne):=by
  have t:1<=2*(8514*1476660:ℕ):=by decide
  linarith only [t,Nat.zero_le (378*nr+1996*nt+3648*ne:ℕ)]
 have eo:=Nat.sub_add_cancel pos
 linarith only [eo,h3,up,h2.1,h2.2]
theorem ufw {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  {u73:ℕ} (hi:f.WF<=5671550) (charge:7296*(extra f).card+u73<=450000000/\ (three f).card<=96471)
  (wt:Vi Q wY+2*378*(regular f).card<=weight f+u73+4352*(f.WF-(wY-1))):
  Vi Q wY<=46098870263:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476660:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ _ hi charge wt
theorem ufv {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  {Az:Finset I} (US:∀ i,f.k i<=3) (ACC:three f ⊆ Az) {u73:ℕ} (BBB:7296*(extra f).card+u73<=450000000)
  (wt:Vi Q wY+2*378*(regular f).card<=weight f+u73+4352*(f.WF-(wY-1)))
  (A0b:∀ i,ALw (lH f i) (f.k i) 4352<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 756 else 0))
  (BbC:VJ f.WF f.k Az<82995):
  (Vi Q wY:ℤ) -
   (∑ i∈Az,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(8514:ℤ)*((Az.card:ℤ)-(A:ℤ))<=811189888:=by
 classical
 have site (i:I):
   (17028:ℤ)+(if i∈three f then (3992:ℤ) else 0)+(if i∈extra f then (7296:ℤ) else 0)+4352*(2*(f.k i:ℤ)-1)<=
    YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
  have h:=BfO (f.k i) (if i∈regular f then 378 else 0) (if i∈three f then 1996 else 0)
   (if i∈extra f then 3648 else 0)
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
 have wI:(Vi Q wY:ℤ)+756*((regular f).card:ℤ)<=
   2*(8514*1476660+378*((regular f).card:ℤ)+1996*((three f).card:ℤ)+3648*((extra f).card:ℤ))-1+u73+4352*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have AGG:1<=2*(8514*1476660+378*(regular f).card+1996*(three f).card+3648*(extra f).card):=
   (fun r t e=>(by omega:1<=2*(8514*1476660+378*r+1996*t+3648*e))) _ _ _
  have hW:(weight f:ℤ)=2*(8514*1476660+378*((regular f).card:ℤ)+1996*((three f).card:ℤ)+3648*((extra f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476660:=rfl;rw[hA];zify [AGG]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82994:=by omega
 have hEC:7296*((extra f).card:ℤ)+u73<=450000000:=by exact_mod_cast BBB
 have Bx5:(0:ℤ)<=((Az ∩ extra f).card:ℤ):=by positivity
 change _-_+2*(8514:ℤ)*((Az.card:ℤ)-(1476660:ℕ))<=(811189888:ℕ)
 push_cast at A0e hG ⊢;linarith only[wI,A0e,hG,hEC,Bx5]
theorem ugm {Kc Kl:I->K} {q:ℕ}
  (f:Model Kc Kl q) (T H:ℕ) (US:∀ i,f.k i<=3):
  (∑ i:I,tW q T H (lH f i) (f.k i))=
   (count f.k 0:ℤ)*tW q T H 8514 0+
   ((count f.k 1:ℤ)-(ones f).card)*tW q T H 8514 1+
   ((ones f).card:ℤ)*tW q T H 12162 1+
   ((VF f:ℤ)-(oX f).card)*tW q T H 8514 2+
   ((oX f).card:ℤ)*tW q T H 12162 2+
   ((regular f).card:ℤ)*tW q T H 8892 2+
   (count f.k 3:ℤ)*tW q T H 10510 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=AH6 f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have AoV:∀ i:I,
   tW q T H (lH f i) (f.k i)=
   (if i∈s0 then tW q T H 8514 0 else 0)+
   (if i∈s1 then tW q T H 8514 1 else 0)+
   (if i∈ones f then tW q T H 12162 1 -tW q T H 8514 1 else 0)+
   (if i∈s2e then tW q T H 8514 2 else 0)+
   (if i∈oX f then tW q T H 12162 2 -tW q T H 8514 2 else 0)+
   (if i∈s2r then tW q T H 8892 2 else 0)+
   (if i∈s3 then tW q T H 10510 3 else 0):=by
  intro i;have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ AH6 f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉AH6 f):i∉oX f:=fun hi=>ne (uoc f hi)
  have no (hn:f.k i≠1):i∉ones f:=fun h=>hn (HTn h)
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,lH,extra,no (by decide)]
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   by_cases hm:i∈ones f<;>simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,lH,extra,hm]<;>ring
  .have nt:=notthree (by decide)
   by_cases hex:yY f i
   .have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈AH6 f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈oX f<;>simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,lH,hx,extra,no (by decide)]<;>ring
   .have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ AH6 f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,lH,extra,no (by decide)]
  .have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,lH,extra,no (by decide)]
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
  yN (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\lH f i=8892/\AOV f i=378:=by
 have AQS:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (AQS.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ oX f:=fun he=>AQS.2 (Finset.mem_filter.mp (uoc f he)).2.2
 have no:i∉ones f:=fun ho=>(by decide:(2:ℕ)≠1) (AQS.1.symm.trans (HTn ho))
 refine ⟨AQS.1,AQS.2,?_,?_⟩
 .simp[lH,h,nt,ne,extra,no]
 .simp[AOV,h,ne,extra,no]
theorem BK2 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (h:i∈oX f):f.k i=2/\yY f i/\AOV f i=3648:=by
 have AQS:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 AQS.2
 exact ⟨AQS.1,AQS.2,by simp[AOV,nr,h,extra]⟩
theorem u7m {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (h:i∈ones f):f.k i=1/\ ¬yY f i/\
   ((f.F.coeff 0).coeff 5).eval (Polynomial.C (BinaryIRSProfile.domain i))=0/\
   und.Uu f.F (BinaryIRSProfile.domain i)=0/\
   lH f i=12162/\ AOV f i=3648:=by
 obtain ⟨k,n,hd,h5⟩:=(Finset.mem_filter.mp h).2
 have nr:i∉regular f:=fun hr=>(by decide:(1:ℕ)≠2) (k.symm.trans (Finset.mem_filter.mp hr).2.1)
 have nt:i∉three f:=fun ht=>(by decide:(1:ℕ)≠3) (k.symm.trans (Finset.mem_filter.mp ht).2)
 have h4:=Polynomial.coeff_eq_zero_of_natDegree_lt hd
 rw [yN,Polynomial.coeff_map] at h4 h5
 exact ⟨k,n,h5,h4,by simp [lH,extra,h,nt,nr],by simp [AOV,extra,h,nr]⟩
theorem B09 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):
  lH f i<=14536:=by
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
theorem DPz {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=195064032*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugy {wf r t e:ℕ} (h:wf<=5671550):
  wf<=2*(8514*1476660+378*r+1996*t+3648*e)-1:=by omega
theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(25371+4352)+h*4352<=195064032*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(25371+4352-5)+h*4351<=195064032*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem CiO {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=14536):
  q*(4352+2*pd)<=195064032*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=14536):
  q*(4351+2*(pd-k))<=195064032*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=195064032*q+4352*H):d<=195246816*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugk {AT4 B1v:ℕ} (h:AT4=B1v) (w s q T J d h₀:ℕ):
  Fintype.card (AMF w AT4 s q T J)=
  Fintype.card (AMF w B1v s q T J):=by cases h;rfl
theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
  (oY:∀j,a j=b):
  (∑j,Fintype.card (ubo.ARz (a j) s v J q T))=
  n*Fintype.card (ubo.ARz b s v J q T):=by
 simp only[oY,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
namespace LowCost77
set_option maxRecDepth 18000 in
theorem ugl (w wf nr nt ne u73:ℕ) (h1:wf<=5671550) (h2:7296*ne+u73<=170000000/\ nt<=96471)
  (h3:w+2*378*nr<=2*(8514*1476660+378*nr+1996*nt+3648*ne)-1+u73+4352*(wf-1048574)):
  w<=45818870263:=by
 have up:wf-1048574<=4622976:=Nat.sub_le_sub_right h1 1048574
 have pos:1<=2*(8514*1476660+378*nr+1996*nt+3648*ne):=by
  have t:1<=2*(8514*1476660:ℕ):=by decide
  linarith only [t,Nat.zero_le (378*nr+1996*nt+3648*ne:ℕ)]
 have eo:=Nat.sub_add_cancel pos
 linarith only [eo,h3,up,h2.1,h2.2]
theorem ufw {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  {u73:ℕ} (hi:f.WF<=5671550) (charge:7296*(extra f).card+u73<=170000000/\ (three f).card<=96471)
  (wt:Vi Q wY+2*378*(regular f).card<=weight f+u73+4352*(f.WF-(wY-1))):
  Vi Q wY<=45818870263:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476660:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ _ hi charge wt
theorem ufv {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
  {Az:Finset I} (US:∀ i,f.k i<=3) (ACC:three f ⊆ Az) {u73:ℕ} (BBB:7296*(extra f).card+u73<=170000000)
  (wt:Vi Q wY+2*378*(regular f).card<=weight f+u73+4352*(f.WF-(wY-1)))
  (A0b:∀ i,ALw (lH f i) (f.k i) 4352<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 756 else 0))
  (BbC:VJ f.WF f.k Az<82995):
  (Vi Q wY:ℤ) -
   (∑ i∈Az,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(8514:ℤ)*((Az.card:ℤ)-(A:ℤ))<=531189888:=by
 classical
 have site (i:I):
   (17028:ℤ)+(if i∈three f then (3992:ℤ) else 0)+(if i∈extra f then (7296:ℤ) else 0)+4352*(2*(f.k i:ℤ)-1)<=
    YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
  have h:=BfO (f.k i) (if i∈regular f then 378 else 0) (if i∈three f then 1996 else 0)
   (if i∈extra f then 3648 else 0)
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
 have wI:(Vi Q wY:ℤ)+756*((regular f).card:ℤ)<=
   2*(8514*1476660+378*((regular f).card:ℤ)+1996*((three f).card:ℤ)+3648*((extra f).card:ℤ))-1+u73+4352*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have AGG:1<=2*(8514*1476660+378*(regular f).card+1996*(three f).card+3648*(extra f).card):=
   (fun r t e=>(by omega:1<=2*(8514*1476660+378*r+1996*t+3648*e))) _ _ _
  have hW:(weight f:ℤ)=2*(8514*1476660+378*((regular f).card:ℤ)+1996*((three f).card:ℤ)+3648*((extra f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476660:=rfl;rw[hA];zify [AGG]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82994:=by omega
 have hEC:7296*((extra f).card:ℤ)+u73<=170000000:=by exact_mod_cast BBB
 have Bx5:(0:ℤ)<=((Az ∩ extra f).card:ℤ):=by positivity
 change _-_+2*(8514:ℤ)*((Az.card:ℤ)-(1476660:ℕ))<=(531189888:ℕ)
 push_cast at A0e hG ⊢;linarith only[wI,A0e,hG,hEC,Bx5]
theorem DPz {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=297918223*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugy {wf r t e:ℕ} (h:wf<=5671550):
  wf<=2*(8514*1476660+378*r+1996*t+3648*e)-1:=by omega
theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(25371+4352)+h*4352<=297918223*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (AYG:h+5*q<=H):
  q*(25371+4352-5)+h*4351<=297918223*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem CiO {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=14536):
  q*(4352+2*pd)<=297918223*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=14536):
  q*(4351+2*(pd-k))<=297918223*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=297918223*q+4352*H):d<=298101007*q:=by
 rcases hq with rfl | rfl<;>omega
end LowCost77
end ProximityPrize.SubmissionBinaryLower.une
end ProofsTopBand70Core
