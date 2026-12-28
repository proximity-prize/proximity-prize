import ProximityPrize.SubmissionBinaryLower.BinPack17
import ProximityPrize.SubmissionBinaryLower.BinPack23
import ProximityPrize.SubmissionBinaryLower.TopBand70Price
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option linter.all false
set_option Elab.async false
section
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
local notation "LP" => LocalPoly (Polynomial K)
open scoped Classical
abbrev Key := (ℕ×ℕ×ℕ×ℕ) × ℕ
def Cell (m s:ℕ) (e:ℕ×ℕ×ℕ×ℕ) := e.1+e.2.1≤s ∧ depth e<m ∧ (e.2.1<2 ∨ e.2.2.1=0)
def within (q T:ℕ) (u:Key) := u.2 < T+1-q*localWeight u.1
structure Chart (A:Type) (p:Key→Prop) where
  f:A→Key
  inj:Function.Injective f
  mem:∀u,(∃x,f x=u) ↔ p u

theorem same {A B:Type} [Fintype A] [Fintype B] {p q:Key→Prop}
    (a:Chart A p) (b:Chart B q) (h:∀u,p u ↔ q u) : Fintype.card A=Fintype.card B:=by
  have eq:Set.range a.f=Set.range b.f:=Set.ext (fun u=>(a.mem u).trans ((h u).trans (b.mem u).symm))
  exact Fintype.card_congr (((Equiv.ofInjective a.f a.inj).trans (show Set.range a.f ≃ Set.range b.f from by rw[eq])).trans
    (Equiv.ofInjective b.f b.inj).symm)

def seeds (m s q T:ℕ) : Chart (Seeds m s q T) (fun u=>Cell m s u.1 ∧ within q T u) where
  f x:=(x.1.1,x.2.val)
  inj:=by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ h
    change (a,b)=(c,d) at h
    cases Prod.mk.inj h with
    | intro e g => cases e;cases g;rfl
  mem:= by
    rintro ⟨⟨k,j,a,b⟩,i⟩
    constructor
    · rintro ⟨⟨⟨e,he⟩,⟨t,ht⟩⟩,h⟩
      change (e,t)=((k,j,a,b),i) at h
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj h
      exact ⟨(ujg _ _ _ _ _ _).mp he,ht⟩
    · rintro ⟨hc,ht⟩
      exact ⟨⟨⟨_,(ujg m s k j a b).mpr hc⟩,i,ht⟩,rfl⟩

def chartSub {A:Type} {p:Key→Prop} (a:Chart A p) (q:Key→Prop):
    Chart {x:A//q (a.f x)} (fun u=>p u ∧ q u) where
  f x:=a.f x.1
  inj:=fun _ _ h=>Subtype.ext (a.inj h)
  mem:=by
    intro u
    rw [←a.mem]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x.1,rfl⟩,x.2⟩
    · rintro ⟨⟨x,rfl⟩,h⟩
      exact ⟨⟨x,h⟩,rfl⟩

def picked (n m s r J q T:ℕ) : Chart (Pick n m s r J q T)
    (fun u=>(Cell n s u.1 ∧ within q T u) ∧ chosen m r J u.1) :=
  chartSub (seeds n s q T) (fun u=>chosen m r J u.1)

theorem all_pick (n m s J q T:ℕ) (hn:m≤n) (hj:2*m+s≤J+2) :
    Fintype.card (Pick n m s s J q T) = Fintype.card (Seeds m s q T) := by
  refine same (picked _ _ _ _ _ _ _) (seeds _ _ _ _) ?_
  rintro ⟨⟨k,j,a,b⟩,i⟩
  simp only[Cell,depth,chosen,within,localWeight]
  omega

def chartSum {A B:Type} {p q:Key→Prop} (a:Chart A p) (b:Chart B q)
    (hd:∀u,p u → q u → False) : Chart (A ⊕ B) (fun u=>p u ∨ q u) where
  f:=Sum.elim a.f b.f
  inj:=by
    rintro (x|x) (y|y) h
    · exact congrArg _ (a.inj h)
    · exact False.elim (hd (b.f y) ((a.mem _).mp ⟨x,h⟩) ((b.mem _).mp ⟨y,rfl⟩))
    · exact False.elim (hd (a.f y) ((a.mem _).mp ⟨y,rfl⟩) ((b.mem _).mp ⟨x,h⟩))
    · exact congrArg _ (b.inj h)
  mem:=by
    intro u
    rw [←a.mem,←b.mem]
    constructor
    · rintro ⟨x|y,h⟩
      · exact .inl ⟨x,h⟩
      · exact .inr ⟨y,h⟩
    · rintro (⟨x,h⟩|⟨x,h⟩)
      · exact ⟨.inl x,h⟩
      · exact ⟨.inr x,h⟩

def len (q T j k b:ℕ):ℕ := T+1-q*(k+j+2*b)
abbrev High (s r q T:ℕ) (N:ℕ→ℕ→ℕ):=
  Σ h:Fin (s-r), Σ k:Fin (h.val+1), Σ b:Fin (N (s-h.val) k.val), Fin (len q T (s-h.val) k.val b.val)

def upper (s r q T:ℕ) (N:ℕ→ℕ→ℕ):Chart (High s r q T N)
    (fun u=>r<u.1.2.1 ∧ u.1.1+u.1.2.1≤s ∧ u.1.2.2.1=0 ∧
      u.1.2.2.2<N u.1.2.1 u.1.1 ∧ within q T u) where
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
    · rintro ⟨⟨⟨t,ht⟩,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩,h⟩
      change ((x,s-t,0,y),z)=((k,j,a,b),i) at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩:=h
      change x<t+1 at hx
      exact ⟨show r<s-t by omega,show x+(s-t)≤s by omega,rfl,hy,hz⟩
    · rintro ⟨hj,hk,ha,hb,hi⟩
      change a=0 at ha
      subst a
      change r<j at hj
      change k+j≤s at hk
      have e:s-(s-j)=j:=by omega
      refine ⟨⟨⟨s-j,by omega⟩,⟨k,?_⟩,⟨b,?_⟩,⟨i,?_⟩⟩,?_⟩
      · exact (show k<s-j+1 by omega)
      · change b<N (s-(s-j)) k
        rw[e];exact hb
      · change i<len q T (s-(s-j)) k b
        rw[e];exact hi
      · change ((k,s-(s-j),0,b),i)=_
        rw[e]

abbrev Low (m s r q T:ℕ) := {x:Seeds m s q T//x.1.1.2.1≤r}
def upDown (m s r q T:ℕ) (N:ℕ→ℕ→ℕ) :
    Chart (Low m s r q T ⊕ High s r q T N)
    (fun u=>((Cell m s u.1 ∧ within q T u) ∧ u.1.2.1≤r) ∨
      (r<u.1.2.1 ∧ u.1.1+u.1.2.1≤s ∧ u.1.2.2.1=0 ∧
      u.1.2.2.2<N u.1.2.1 u.1.1 ∧ within q T u)) :=
  chartSum (chartSub (seeds m s q T) (fun u=>u.1.2.1≤r)) (upper s r q T N)
    (fun _ h g=>not_le.mpr g.1 h.2)
def oldN (m _j k:ℕ):ℕ:=m-k
def newN (J j k:ℕ):ℕ:=(J+2-j-k)/2
theorem split_old (m s r q T:ℕ) (hr:1≤r):
    Fintype.card (Seeds m s q T)=Fintype.card (Low m s r q T)+Fintype.card (High s r q T (oldN m)):=by
  rw[←Fintype.card_sum]
  refine same (seeds _ _ _ _) (upDown m s r q T (oldN m)) ?_
  rintro ⟨⟨k,j,a,b⟩,i⟩
  simp only[Cell,depth,within,localWeight,oldN]
  omega

theorem split_new (n m s r J q T:ℕ) (hr:1≤r) (hn:m≤n) (hn':J<n) (hj:2*m+r≤J+2):
    Fintype.card (Pick n m s r J q T)=Fintype.card (Low m s r q T)+Fintype.card (High s r q T (newN J)):=by
  rw[←Fintype.card_sum]
  refine same (picked _ _ _ _ _ _ _) (upDown m s r q T (newN J)) ?_
  rintro ⟨⟨k,j,a,b⟩,i⟩
  simp only[Cell,depth,chosen,within,localWeight,newN]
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
local notation "LP" => LocalPoly (Polynomial K)
open scoped Classical
def block (q T j k n:ℕ) : ℤ := ∑ b ∈ Finset.range n, (len q T j k b:ℤ)
def line (q T j:ℕ) (N:ℕ→ℕ→ℕ) (h:ℕ):ℤ:=
  ∑ k ∈ Finset.range h,block q T j k (N j k)
def count (s r q T:ℕ) (N:ℕ→ℕ→ℕ):ℤ:=
  ∑ h ∈ Finset.range (s-r),line q T (s-h) N (h+1)

theorem high_count (s r q T:ℕ) (N:ℕ→ℕ→ℕ):
    (Fintype.card (High s r q T N):ℤ)=count s r q T N:=by
  simp only [High,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
  unfold count line block
  simp only [←Fin.sum_univ_eq_sum_range]

theorem uApz (q T H j k u v:ℕ) (hu:u≤v) :
    block q T j k v-block q (T-H) j k u ≤
      ((v:ℤ)-u)*(T+1)+(u:ℤ)*H := by
  have aux:block q T j k u ≤ block q (T-H) j k u+(u:ℤ)*H:=by
    unfold block
    have z:(u:ℤ)*H=∑ _∈Finset.range u,(H:ℤ):=by simp
    rw [z,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    unfold len
    omega
  induction v, hu using Nat.le_induction with
  | base=>simpa using (by linarith: block q T j k u-block q (T-H) j k u≤ (u:ℤ)*H)
  | succ v hv ih =>
    have e:block q T j k (v+1)=block q T j k v+len q T j k v:=Finset.sum_range_succ _ _
    have w:(len q T j k v:ℤ) ≤ (T:ℤ)+1:=by unfold len;omega
    rw [e];push_cast;linarith

theorem uApy (q T H j k u v:ℕ) (hu:u≤v) (h:j+k+2*v≤30000) :
    ((v:ℤ)-u)*((T:ℤ)+1-30000*q) ≤
      block q T j k v-block q (T-H) j k u := by
  have aux:block q (T-H) j k u ≤ block q T j k u:=by
    apply Finset.sum_le_sum
    intro b _
    unfold len
    omega
  induction v,hu using Nat.le_induction with
  | base => simpa using sub_nonneg.mpr aux
  | succ v hv ih =>
    have e:block q T j k (v+1)=block q T j k v+len q T j k v:=Finset.sum_range_succ _ _
    have bd:=Nat.mul_le_mul_left q (show k+j+2*v≤30000 by omega)
    rw[Nat.mul_comm q 30000] at bd
    have w:(T:ℤ)+1-30000*q ≤ len q T j k v:=by unfold len;omega
    rw [e];push_cast;linarith [ih (by omega)]

def gap (j k:ℕ):ℤ:=(newN 25371 j k:ℤ)-newN 25366 j k
theorem gap_sum (j h:ℕ) (he:j+h≤4352):
    2*(∑k∈Finset.range h,gap j k)≤5*h+1:=by
  have e:∑k∈Finset.range h,gap j k =
      2*h+(newN 25371 j 0:ℤ)-newN 25371 j h:=by
    induction h with
    | zero=>simp
    | succ h ih=>
      rw[Finset.sum_range_succ,ih (by omega)]
      unfold gap newN
      omega
  rw[e]
  unfold newN
  omega

theorem shared (q T H j k:ℕ) (he:j+k≤4352) (hH:H≤42*q):
    block q T j k (newN 25371 j k)-block q (T-H) j k (newN 25366 j k) -
    (block q T j k (oldN 12162 j k)-block q (T-H) j k (oldN 12160 j k)) ≤
      (gap j k-2)*(T+1)+610000*q:=by
  have hu:=uApz q T H j k (newN 25366 j k) (newN 25371 j k) (by unfold newN;omega)
  have hl:=uApy q T H j k (oldN 12160 j k) (oldN 12162 j k)
    (by unfold oldN;omega) (by unfold oldN;omega)
  have diff:(oldN 12162 j k:ℤ)-oldN 12160 j k=2:=by unfold oldN;omega
  have fee:(newN 25366 j k:ℤ)*H≤550000*q:=by
    have he:=Nat.mul_le_mul (show newN 25366 j k≤13000 by unfold newN;omega) hH
    exact_mod_cast (show newN 25366 j k *H≤550000*q by omega)
  rw [diff] at hl
  unfold gap
  linarith only [hu,hl,fee]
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
local notation "LP" => LocalPoly (Polynomial K)
open scoped Classical
def fee (q T H j h:ℕ) (A B:ℕ→ℕ→ℕ) :ℤ :=
  line q T j A (h+1)-line q (T-H) j B h

theorem fee_bound (q T H j h:ℕ) (he:j+h=4352) (hH:H≤42*q):
    2*(fee q T H j h (newN 25371) (newN 25366)-fee q T H j h (oldN 12162) (oldN 12160))≤
    (3*(h:ℤ)-3303)*(T+1)+(1220000*(h:ℤ)+730000000)*q := by
  have hu:=uApz q T H j h 0 (newN 25371 j h) (by omega)
  have hl:=uApy q T H j h 0 (oldN 12162 j h) (by omega) (by unfold oldN;omega)
  have n1:(newN 25371 j h:ℤ)=10510:=by unfold newN;omega
  have n2:(oldN 12162 j h:ℤ)=12162-h:=by unfold oldN;omega
  have z:block q (T-H) j h 0=0:=by simp [block]
  rw[n1,z] at hu
  rw[n2,z] at hl
  push_cast at hu hl
  have sum:line q T j (newN 25371) h-line q (T-H) j (newN 25366) h-
      (line q T j (oldN 12162) h-line q (T-H) j (oldN 12160) h) ≤
      ((∑k∈Finset.range h,gap j k)-2*h)*(T+1)+610000*h*q:=by
    have l:=Finset.sum_le_sum (s:=Finset.range h)
      (fun k hk=>shared q T H j k (by have:=Finset.mem_range.mp hk;omega) hH)
    simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul] at l
    unfold line
    linarith only[l]
  have g:=mul_le_mul_of_nonneg_right (gap_sum j h he.le) (show (0:ℤ)≤T+1 by positivity)
  have step (N:ℕ→ℕ→ℕ):line q T j N (h+1)=line q T j N h+block q T j h (N j h):=
    Finset.sum_range_succ _ _
  unfold fee
  rw[step,step]
  linarith only[hu,hl,sum,g,show (0:ℤ)≤q by positivity,show (0:ℤ)≤(h:ℤ)*q by positivity]

theorem fee_sum (q T H r s:ℕ) (hs:r<s) (A B:ℕ→ℕ→ℕ) :
    count s r q T A-count (s-1) r q (T-H) B =
      ∑h∈Finset.range (s-r), fee q T H (s-h) h A B:=by
  unfold count fee
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [show s-r=s-1-r+1 by omega, Finset.sum_range_succ']
  have hz:line q (T-H) (s-0) B 0=0:=by simp [line]
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro h _
  rw [show s-1-h=s-(h+1) by omega]

theorem pay_each (q T H:ℕ) (hH:H≤42*q) :
    count 4352 952 q T (newN 25371)-count 4351 952 q (T-H) (newN 25366) -
    (count 4352 952 q T (oldN 12162)-count 4351 952 q (T-H) (oldN 12160)) ≤
    (3052350:ℤ)*(T+1)+5000000000000*q:=by
  have sumBound (n:ℕ) (hn:n≤3400):
      4*∑h∈Finset.range n, (fee q T H (4352-h) h (newN 25371) (newN 25366)-
        fee q T H (4352-h) h (oldN 12162) (oldN 12160)) ≤
      (3*(n:ℤ)*(n-1)-6606*n)*(T+1)+(1220000*(n:ℤ)*(n-1)+1460000000*n)*q:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw[Finset.sum_range_succ]
      push_cast
      linarith only[ih (by omega),fee_bound q T H (4352-n) n (by omega) hH]
  have h:=sumBound 3400 le_rfl
  rw [Finset.sum_sub_distrib] at h
  rw [fee_sum q T H 952 4352 (by decide),fee_sum q T H 952 4352 (by decide)]
  change 4*((∑h∈Finset.range (4352-952),_)-(∑h∈Finset.range (4352-952),_)) ≤ _ at h
  push_cast at h
  linarith only[h,show (0:ℤ)≤q by positivity]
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
local notation "LP" => LocalPoly (Polynomial K)
open scoped Classical
theorem uAmo (q T H:ℕ) (hH:H≤42*q) :
    (Fintype.card (Pick (pad 25371) 12162 4352 952 25371 q T):ℤ)-
      Fintype.card (Pick (pad 25371-2) 12160 4351 952 25366 q (T-H)) ≤
    (Fintype.card (Seeds 12162 4352 q T):ℤ)-Fintype.card (Seeds 12160 4351 q (T-H))+
     ((3052350:ℤ)*(T+1)+5000000000000*q):=by
  rw[split_new _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
     split_new _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
     split_old 12162 4352 952 q T (by decide),split_old 12160 4351 952 q (T-H) (by decide)]
  push_cast
  rw [high_count,high_count,high_count,high_count]
  linarith only[pay_each q T H hH]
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
theorem uCPJ {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:J≤JB) (hJ:5≤J)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (total:totalDegree F=5)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (quartic:(F.coeff 1).natDegree=4)
  (kreg: ∀ r,orders (reg r)=2∨orders (reg r)=1∧
    ((F.coeff 0).coeff 5).eval (Polynomial.C (x (reg r)))=0∧und.quartic F (x (reg r))=0)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B→ Fibre K) (db:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
  (haN:∀ i,a i≠0) (hf0:∀ i,(localized (x (bad i)) (y (bad i)) fc).coeff 0=a i*L i)
  (l:ℕ) (hl:l<s) (rho:I→ℕ) (hp:∀i,1≤rho i) (hb:∀i,rho (bad i)=l)
  (hx:∀i,rho i<s → ∃j,bad j=i)
  (hm:∀i,primaryOrder i≤pad J) (he:∀i,exceptionalDepth i≤J)
  {hE:(K[X])[X]} {bd Mx Nz Dw:ℕ} (gate:uiU.Gate F hE H)
  (wCap:wdeg w F≤Dw+5*w) (lm:W+(J-4)*Dw<2*Mx) (ln:T+(J-4)*H<Nz)
  (surplus:(∑ i,Fintype.card (Pick (pad J) (primaryOrder i) s (rho i) (uo0 J s (rho i)) q T))+
    (∑ r,Fintype.card (uom.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)))+
    Fintype.card (ud2 B l JB T H exceptionalDepth)+
    Module.finrank K (uiU.Batch hE s bd Mx Nz H)+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Pick (pad J-orders i) (primaryOrder i-orders i) (s-1) (rho i) (uo0 J s (rho i)-5) q (T-H)))+
    Fintype.card (ud7 B l JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   uiU.Paid F (source q T u) hE bd ∧
   resultant F (source q T u) 1 s≠0∧totalDegree (source q T u)≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,resultantOrder (primaryOrder (reg r)) (orders (reg r)) s≤2*l+j → j≤ J+4*s →
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=TotalSlots w W s q T J→ K
 let V:=AV K primaryOrder orders rho J s q T H
 let C:=ud7 B l JB T H exceptionalDepth db→ K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((udH.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(udH.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(uia.system primaryOrder orders rho x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ uom.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)→ K) :=
  LinearMap.pi (fun i =>
   (uom.mixed_eq F (x (reg i)) (y (reg i)) (orders (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i : B) : C→ₗ[K] ut0 K l JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs49 K l JB T H (exceptionalDepth i) :=
  (ug8.urh (bf i) (a i) (L i)
   (uia.residual primaryOrder orders rho x y fc (bad i))).comp
   ((L₁.comp (LinearMap.fst K (U×V) C)).prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](ud2 B l JB T H exceptionalDepth→ K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let ERows:=(uiU.checkMap F hE w W s q T H bd Mx Nz J).comp sourceRead
 let rows:=primaryRows.prod (regularRows.prod (BRows.prod ERows))
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H :=
  umH.Sharp.uAHz (by omega) _ _ (hy (bad r)) fc F heq height fdeg slope (bad0 r) j
 have bfCap:=uBPQ hw0 fc (J:=5) (by rw[←heq,total])
 have contact (u:U) (v:V)
   (h:uia.system primaryOrder orders rho x y fc (udH.extend w W s q T J u,v)=0) :=
   uDHe primaryOrder orders rho x y fc hw0 hs hJ hH hm hy bfCap hfc
     (udH.extend w W s q T J u,v)
     (uBPQ hw0 _ (u5o hw0 u)) h
 have unique:∀ u,rows u=0 → out u=0 → u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:uia.system primaryOrder orders rho x y fc (udH.extend w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:udH.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=by
   funext i
   have con:=contact u v p i
   rw[uu] at con
   let g:=uia.residual primaryOrder orders rho x y fc (J:=J) (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (H:=H) i
   have eg:g (0,v) = 0-localized (x i) (y i) fc*evalV (includeV (v i)) := by
    change localized (x i) (y i) (decode (width q T) (0:Global K w W s q T)) - (localized (x i) (y i) fc*evalV (includeV (v i))) = _
    have zz:localized (x i) (y i) (decode (width q T) (0:Global K w W s q T))=0:= (localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (x i) (y i)).map_zero
    rw[zz]
   unfold g at eg
   rw[eg] at con
   apply uDzU (hp i) _ (ord i) (exactOrd i) _ (v i) con
   intro hi
   obtain ⟨j,rfl⟩:=hx i hi
   exact ⟨by rw[hf0];exact mul_ne_zero (haN j) (hLne j), fun t=>(hf j t).slope⟩
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2.1) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=uia.residual primaryOrder orders rho x y fc (J:=J) (W:=W) (s:=s) (q:=q) (T:=T) (H:=H) (bad i)
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    ((udH.extend w W s q T J u,v),zread i z)=0 at et
   rw[uu,vz,show ((0:Global K w W s q T),(0:V))=0 from rfl] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (l+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.uAP6 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (RV K primaryOrder rho J s q T ×
    (((r:R)→ uom.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)→ K)×((ud2 B l JB T H exceptionalDepth→ K)×uiU.Batch hE s bd Mx Nz H)))+
    Module.finrank K (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-5)→ K)<Module.finrank K ((U×V)×C):=by
  simp only[RV,U,V,C,AV,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id,Module.finrank_pi,Module.finrank_pi_fintype,Finset.card_univ,nsmul_eq_mul] using surplus
 have sz':Module.finrank K (RV K primaryOrder rho J s q T ×
    (((r:R)→ uom.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)→ K)×((ud2 B l JB T H exceptionalDepth→ K)×uiU.Batch hE s bd Mx Nz H)))+
    Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
     (J-totalDegree F)→ K)<Module.finrank K ((U×V)×C):=by
  rw[slope,total]
  exact sz
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=uAAh rows out
  (totalMultiples F w W s q T J) unique sz'
 let U':=udH.extend w W s q T J u
 have hp:uia.system primaryOrder orders rho x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=uAWX F w W s q T J hw0 hirr (by omega) inv hirrK u notBad
 let v':=injectAll primaryOrder orders rho v
 let v0:Aux K primaryOrder orders s 1 q T H:=fun i=>restrictV (Nat.sub_le_sub_right (hm i) (orders i)) (v' i)
 have hit:ERows ((u,v),z)=0:=congrArg (fun p=>p.2.2.2) zero
 have pay:=uiU.paid (b:=bd) (M:=Mx) (N:=Nz) (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) hw0 hJ slope inv fdeg quartic height wCap gate lm ln U' (u5o hw0 u) hit
 refine ⟨U',v0,pay,slope ▸ proper,u5o hw0 u,?_,?_,?_⟩
 · intro i
   exact uDyq (hm i) (v' i) _ _ (ord i) (contact u v hp i).1
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:uom.mixed_eq F (x (reg i)) (y (reg i)) (orders (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H) U'=0 :=
   congrFun er i
  exact uom.zero_mixed F (x (reg i)) (y (reg i)) (orders (reg i)) (primaryOrder (reg i)) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo (fdeg 0) quartic.le inv (kreg i)
   (fun a _ h => u5n (upw.mp (u5o hw0 u)) a h) l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2.1) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=uia.residual primaryOrder orders rho x y fc (J:=J) (W:=W) (s:=s) (q:=q) (T:=T) (H:=H) (bad i)
  change ug8.urh (bf i) (a i) (L i) g ((U',v),zread i z)=0 at e
  have gr (j:ℕ) (hj:j<exceptionalDepth i):Bounds ((g (U',v)).coeff j) (l+2*j) JB T:=by
    have hr:rho (bad i)<s:=by rw[hb];exact hl
    have h:=(contact u v hp (bad i)).2 hr j (by rw[uo0,if_pos hr];have:=he i;omega)
    rw[uo0,if_pos hr,hb] at h
    exact h.mono le_rfl hJB le_rfl
  have ht:=uBlY (bf i) (a i) (L i) g ((U',v),zread i z)
    hH (hd i) (hf i) (ha i) (hL i) gr e
  have hs':=restore (bf i) (a i) (L i) (hf0 i) (exceptionalDepth i)
    (g (U',v)) (evalV (v' (bad i))) ht
  change remainderConditions (bf i) (a i) (L i) (exceptionalDepth i)
    (localized (x (bad i)) (y (bad i)) (decode (width q T) U') - bf i*evalV (v' (bad i)) + bf i*evalV (v' (bad i))) at hs'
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
private theorem uCIa (n:ℕ) (h:n≤5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[←map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem uBdm {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:J≤JB) (hJ:5≤J)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i∧br r=depth)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (hirrK:Irreducible (liftCRat F))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree≤ q)
  (total:totalDegree F=5)
  (kreg: ∀ r,k (reg r)=2∨k (reg r)=1∧
    ((F.coeff 0).coeff 5).eval (Polynomial.C (x (reg r)))=0∧und.quartic F (x (reg r))=0)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L:E→ Fibre K) (db:E→ℕ)
  (hd: ∀ i,db i≤ JB) (hLne: ∀ i,L i≠0)
  (er5: ∀ i,er i≤5) (hL: ∀ i,Bounds (L i) 0 (db i) H)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (bad0: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)
  (l:ℕ) (hl:l<s) (rho:I→ℕ) (hp:∀i,1≤rho i) (hb:∀i,rho (ex i)=l)
  (hx:∀i,rho i<s → ∃j,ex j=i)
  (hm:∀i,m i≤pad J) (he:∀i,be i≤J)
  {hE:(K[X])[X]} {bd Mx Nz Dw:ℕ} (gate:uiU.Gate F hE H)
  (wCap:wdeg w F≤Dw+5*w) (lm:W+(J-4)*Dw<2*Mx) (ln:T+(J-4)*H<Nz)
  (surplus:(∑ i,Fintype.card (Pick (pad J) (m i) s (rho i) (uo0 J s (rho i)) q T))+
    (∑ r:R,Fintype.card (uom.Sites (k (reg r)) (m (reg r)) s (br r) J q (T+s*H)))+
    Fintype.card (ud2 E l JB T H be)+
    Module.finrank K (uiU.Batch hE s bd Mx Nz H)+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Pick (pad J-k i) (m i-k i) (s-1) (rho i) (uo0 J s (rho i)-5) q (T-H)))+
    Fintype.card (ud7 E l JB T H be db)):
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0∧Q'.natDegree≤ J+4*s ∧
   excluded.card≤ Fintype.card R*H ∧
   (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
   ubm Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
   ∀ z∉excluded,uiU.Clear x F hE z→∀ (P:K[X]) (fits:Finset I),P.natDegree≤ w→evalContact (ubu F z) P=0 →
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) →
    W<2*bd*hE.natDegree+(∑ i,if i∈fits then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,pay,proper,capG,primary,rtests,etests⟩:=uCPJ hw hs hH hJB hJ x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK total fdeg quartic kreg ord exactOrd (fun i=> (X:Fibre K)^er i) L db hd hLne
  (fun i=> uCIa (er i) (er5 i)) hL bad0
  (fun i=>pow_ne_zero _ X_ne_zero) exForm l hl rho hp hb hx hm he gate wCap lm ln surplus
 have bound:=uq4 F (source q T u) s J (fdeg 0) quartic.le capG
 exact uBdn hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord
  (fun r => (kreg r).imp_right fun h=> ⟨h.1,h.2.2⟩) regF u v pay proper bound primary rtests L exForm etests

end
end ProximityPrize.SubmissionBinaryLower.udj
end ProofsOuterBand72

section ProofsTopBand70Core
namespace ProximityPrize.SubmissionBinaryLower.une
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
theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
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
theorem ue9 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(uc1.exceptions f).card:=rfl
theorem ud4 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
theorem uoc {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):udc f ⊆ excTwo f:=by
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
noncomputable def uty {E:Finset I} (zc:Finset I) (i:↥E):ℕ:=if i.val∈zc then 0 else 1

theorem u82 (w₀ J₀:ℕ) (hj:1≤J₀) (E zc:Finset I) (sub:zc⊆E) (T H:ℕ) (ht:H≤T) (b:ℕ) (cost extra:ℤ)
 (cs:(b:ℤ)*(w₀+b)=cost) (es:(b:ℤ)*(w₀+b)*(J₀+1)+(b:ℤ)*(b-1)*(3*(w₀:ℤ)+1+4*b)=extra):
  (Fintype.card (ud2 ↥E w₀ J₀ T H (fun _=> b)):ℤ) -
   Fintype.card (ud7 ↥E w₀ J₀ T H (fun _=> b) (uty zc)) ≤
   (E.card:ℤ)*(cost*((T:ℤ)+1)+extra*H) - (zc.card:ℤ)*cost*((T:ℤ)+1):=by
 have single (db:ℕ) (one:ℤ) (hd:db=0∧one=1∨db=1∧one=0):
   (∑ i:Fin b,(((ugH w₀ J₀ T H i.val).card:ℤ)-(ugN w₀ J₀ T H db i.val).card)) ≤
    cost*((T:ℤ)+1)+extra*H-cost*(one*((T:ℤ)+1)):=by
  have c: (∑ j∈Finset.range b,((w₀:ℤ)+2*j+1))=cost:=by rw[u87,cs]
  have d: (∑ j∈Finset.range b,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=extra:=by rw[u86,es]
  rw[← c,← d,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db≤J₀+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have h0:0≤((w₀:ℤ)+2*(i:ℕ)+1)*H:=by positivity
  have h3:0≤((w₀:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> linarith only[h0,h3]
 have point (i:↥E):
    (∑ j:Fin b,(((ugH w₀ J₀ T H j.val).card:ℤ)-(ugN w₀ J₀ T H (uty zc i) j.val).card)) ≤
    cost*((T:ℤ)+1)+extra*H-cost*((if i.val∈zc then (1:ℤ) else 0)*((T:ℤ)+1)):=by
  apply single
  unfold uty
  split <;> simp
 have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _ => point i
 have cnt:(∑ i:↥E,if i.val∈zc then (1:ℤ) else 0)=(zc.card:ℤ):=by
  have eq:E.filter (·∈zc)=zc:=
   (Finset.filter_mem_eq_inter).trans (Finset.inter_eq_right.mpr sub)
  rw[←Finset.attach_eq_univ]
  simpa only[←Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one] using
   (Finset.sum_attach E (fun i=>if i∈zc then (1:ℤ) else 0))
 rw[Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,cnt,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,nsmul_eq_mul] at all
 simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum]
 simp only[Finset.sum_sub_distrib] at all
 linarith only[all]

theorem tail_debt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (zc:Finset I) (sub:zc⊆udc f) (T H:ℕ) (ht:H≤T):
  (Fintype.card (ud2 ↥(udc f) 952 25371 T H (fun _=> 3648)):ℤ) -
   Fintype.card (ud7 ↥(udc f) 952 25371 T H (fun _=> 3648) (uty zc)) ≤
   ((udc f).card:ℤ)*(16780800*((T:ℤ)+1)+657908420544*H) - (zc.card:ℤ)*16780800*((T:ℤ)+1):=by
 exact u82 952 25371 (by decide) (udc f) zc sub T H ht 3648 _ _ (by norm_num) (by norm_num)


section
open ujb ufW ucV
local notation (priority := high) "X" => Polynomial.X
noncomputable def uo7 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=2∧exceptional f i ∧
  ((evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 ∨
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0) ∧
  (taylor (linePow u₀ u₁ q i) (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4=0

theorem uDAx {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):uo7 f⊆udc f:=by
 intro i h
 obtain ⟨two,bad,hc,_⟩:=(Finset.mem_filter.mp h).2
 exact ukj.mpr ⟨two,bad,hc⟩

private theorem uDh4 {R:Type*} [CommRing R] (p:R[X]) (x:R) (n k:ℕ)
  (d:p.natDegree< n):
  (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)):=by
 nth_rw 1 [p.as_sum_range' n d]
 simp only[map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
private theorem uBjz (p:K[X][X]) (x:K[X]) (de:p.natDegree≤5):
  (taylor x p).coeff 3=p.coeff 3:=by
 rw[uDh4 _ _ 6 _ (de.trans_lt (by decide))]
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
theorem uDAi {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (one:f.k i=2) (bad:ueK.exceptional f i)
  (top:(evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0)
  (h4:(taylor (linePow u₀ u₁ q i) (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4=0):
  ∃ L:Fibre K,L≠0∧Bounds L 0 0 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^(2*f.k i-1)*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,←f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=ueK.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i bad)
 have max_deg:L.natDegree≤1:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[←form,natDegree_X_pow] at d
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(evalXAt (f.F.coeff 0) x).natDegree≤5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(evalXAt (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have lead:(evalXAt (f.F.coeff 0) x).coeff _=(evalXAt (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at lead
   have zx:=leadingCoeff_eq_zero.mp (lead.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  rw[one] at d
  omega
 have deg72:L.natDegree≤0:=by
  have ce:L.coeff 1=0:=by
   have h:g.coeff 4=0:=h4
   have fm:g=X^(2*f.k i-1)*L:=form
   rw[one,show (2*2-1:ℕ)=3 by decide] at fm
   rw[fm,show (4:ℕ)=1+3 by decide] at h
   simpa only [coeff_X_pow_mul] using h
  by_contra! high
  have ne:=leadingCoeff_ne_zero.mpr hn
  exact ne (by rw[leadingCoeff,show L.natDegree=1 by omega];exact ce)
 have hs (b:ℕ):(L.coeff b).natDegree≤ H:=
  ueK.u1F f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0∧b≤0∧j≤ H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans deg72,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]

theorem uDAl {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hi:i∈uo7 f):
  ∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 0 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^r*L:=by
 obtain ⟨two,bad,hc,h4⟩:=(Finset.mem_filter.mp hi).2
 rcases hc.symm with top|hc
 ·obtain ⟨L,ln,bd,eq⟩:=uDAi f height i two bad top h4
  rw[two] at eq
  exact ⟨3,by decide,L,ln,bd,eq⟩
 refine ⟨5,by decide,?_⟩
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,←f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L₀,deg₀,lc,form₀⟩:=ueK.tail_data f i bad
 rw[two] at deg₀ form₀
 change g=X^3*L₀ at form₀
 have h0c:L₀.coeff 0=0:=by
  have h:g.coeff 3=0:=(uBjz _ y (natDegree_map_le.trans (f.degree 0))).trans hc
  rw[form₀,show (3:ℕ)=0+3 by decide] at h
  simpa only [coeff_X_pow_mul] using h
 let L₁:=L₀.divX
 have hdiv:L₀=X*L₁:=by
  simpa only [L₁,h0c,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add L₀).symm
 have form₁:g=X^4*L₁:=by
  rw[form₀,hdiv,←mul_assoc,←pow_succ]
 have h1c:L₁.coeff 0=0:=by
  have h:g.coeff 4=0:=h4
  rw[form₁,show (4:ℕ)=0+4 by decide] at h
  simpa only [coeff_X_pow_mul] using h
 let L:=L₁.divX
 have hdiv1:L₁=X*L:=by
  simpa only [L,h1c,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add L₁).symm
 have deg:L.natDegree≤0:=by
  dsimp only [L,L₁]
  rw[natDegree_divX_eq_natDegree_tsub_one,natDegree_divX_eq_natDegree_tsub_one]
  omega
 have form:g=X^5*L:=by
  rw[form₁,hdiv1,←mul_assoc,←pow_succ]
 have hn₀:L₀≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i bad)
 have hn:L≠0:=fun h=> hn₀ (by rw[hdiv,hdiv1,h,mul_zero,mul_zero])
 have hs (b:ℕ):(L.coeff b).natDegree≤ H:=
  by
   dsimp only [L,L₁]
   rw[coeff_divX,coeff_divX]
   apply ueK.u1F f i height bad L₀
   rw[two]
   exact form₀
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0∧b≤0∧j≤ H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]

end

noncomputable def ones {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i => f.k i=1 ∧ ¬exceptional f i ∧
   (evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)).natDegree<4 ∧
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0
noncomputable def extra {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=udc f ∪ ones f
theorem one_order {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {i:I} (h:i∈ones f):f.k i=1:=
 (Finset.mem_filter.mp h).2.1
theorem extra_card {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (extra f).card=(udc f).card+(ones f).card:=by
 apply Finset.card_union_of_disjoint
 apply Finset.disjoint_left.mpr
 intro i hi ho
 have h:=(Finset.mem_filter.mp (uoc f hi)).2.1
 have t:=one_order ho
 omega
theorem ones_count {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):(ones f).card≤count f.k 1:=by
 apply Finset.card_le_card
 exact fun i h => Finset.mem_filter.mpr ⟨Finset.mem_univ i,one_order h⟩
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(8514*A+378*(regular f).card+1996*(three f).card+3648*(extra f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 8514+(if i∈regular f then 378 else 0)+(if i∈three f then 1996 else 0)+(if i∈extra f then 3648 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 378 else 0)+(if i∈extra f then 3648 else 0)
theorem uf1 (nr n₀ n₁ n₃ E N:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(8514*1476980+378*nr+1996*n₃+3648*N)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E N:=by
 have po:1≤2*(8514*1476980+378*nr+1996*n₃+3648*N):=by omega
 zify [po];unfold affineWeight;omega
theorem ugs {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*8514 else 0) +
    (if i∈regular f then 2*378 else 0) +
    (if i∈three f then 2*1996 else 0) +
    (if i∈extra f then 2*3648 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈extra f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈extra f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476980:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476980≤a)=>
  (by omega:2*(8514*1476980+378*r+1996*t+3648*e)-1 <
   a*(2*8514)+r*(2*378)+t*(2*1996)+e*(2*3648)))
  Az.card (regular f).card (three f).card (extra f).card many
theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (8514+r+t+e) k 4352≤l+2*r):
  (2*8514:ℤ)+2*(t:ℤ)+2*(e:ℤ)+4352*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
theorem ugl (w wf nr nt ne u73:ℕ) (h1:wf≤5664000) (h2:7296*ne+u73≤450000000 ∧ nt≤91857)
  (h3:w+2*378*nr≤2*(8514*1476980+378*nr+1996*nt+3648*ne)-1+u73+4352*(wf-1048574)):
  w≤46053042536:=by
 have up : wf-1048574≤4615426 := Nat.sub_le_sub_right h1 1048574
 have top : w+2*378*nr≤2*(8514*1476980+378*nr+1996*nt+3648*ne)+u73+4352*4615426 :=
  h3.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.sub_le _ _) _) (Nat.mul_le_mul_left 4352 up))
 linarith only [top,h2.1,h2.2]
theorem ufw {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {u73:ℕ} (hi:f.WF≤5664000) (charge:7296*(extra f).card+u73≤450000000 ∧ (three f).card≤91857)
  (wt:ubm Q wY+2*378*(regular f).card≤weight f+u73+4352*(f.WF-(wY-1))):
  ubm Q wY≤46053042536:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476980:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ _ hi charge wt
theorem ufv {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) {u73:ℕ} (hexc:7296*(extra f).card+u73≤450000000)
  (wt:ubm Q wY+2*378*(regular f).card≤weight f+u73+4352*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 4352≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 756 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(8514:ℤ)*((Az.card:ℤ)-(A:ℤ))≤800336000:=by
 classical
 have site (i:I):
   (17028:ℤ)+(if i∈three f then (3992:ℤ) else 0)+(if i∈extra f then (7296:ℤ) else 0)+4352*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 378 else 0) (if i∈three f then 1996 else 0)
   (if i∈extra f then 3648 else 0)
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
 have wI:(ubm Q wY:ℤ)+756*((regular f).card:ℤ) ≤
   2*(8514*1476980+378*((regular f).card:ℤ)+1996*((three f).card:ℤ)+3648*((extra f).card:ℤ))-1+u73+4352*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(8514*1476980+378*(regular f).card+1996*(three f).card+3648*(extra f).card):=
   (fun r t e=> (by omega:1≤2*(8514*1476980+378*r+1996*t+3648*e))) _ _ _
  have hW:(weight f:ℤ)=2*(8514*1476980+378*((regular f).card:ℤ)+1996*((three f).card:ℤ)+3648*((extra f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476980:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤80500:=by omega
 have hEC:7296*((extra f).card:ℤ)+u73≤450000000:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ extra f).card:ℤ):=by positivity
 change _-_+2*(8514:ℤ)*((Az.card:ℤ)-(1476980:ℕ))≤(800336000:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
theorem ugm {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 8514 0 +
   ((count f.k 1:ℤ)-(ones f).card)*localCost q T H 8514 1 +
   ((ones f).card:ℤ)*localCost q T H 12162 1 +
   ((exceptionalCount f:ℤ)-(udc f).card)*localCost q T H 8514 2 +
   ((udc f).card:ℤ)*localCost q T H 12162 2 +
   ((regular f).card:ℤ)*localCost q T H 8892 2 +
   (count f.k 3:ℤ)*localCost q T H 10510 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 8514 0 else 0) +
   (if i∈s1 then localCost q T H 8514 1 else 0) +
   (if i∈ones f then localCost q T H 12162 1 - localCost q T H 8514 1 else 0) +
   (if i∈s2e then localCost q T H 8514 2 else 0) +
   (if i∈udc f then localCost q T H 12162 2 - localCost q T H 8514 2 else 0) +
   (if i∈s2r then localCost q T H 8892 2 else 0) +
   (if i∈s3 then localCost q T H 10510 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉excTwo f):i∉udc f:=fun hi=>ne (uoc f hi)
  have no (hn:f.k i≠1):i∉ones f:=fun h=>hn (one_order h)
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth,extra,no (by decide)]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   by_cases hm:i∈ones f <;>simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth,extra,hm] <;> ring
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈udc f <;> simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth,hx,extra,no (by decide)] <;> ring
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,primaryDepth,extra,no (by decide)]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,primaryDepth,extra,no (by decide)]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4]; unfold count; ring
theorem ugg {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
theorem uex (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
theorem ueH {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=8892∧missDepth f i=378:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ udc f:=fun he=> fibre.2 (Finset.mem_filter.mp (uoc f he)).2.2
 have no:i∉ones f:=fun ho=> (by decide:(2:ℕ)≠1) (fibre.1.symm.trans (one_order ho))
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne,extra,no]
 ·simp[missDepth,h,ne,extra,no]
theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈udc f):f.k i=2∧exceptional f i∧missDepth f i=3648:=by
 have fibre:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h,extra]⟩
theorem u7m {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈ones f):f.k i=1 ∧ ¬exceptional f i ∧
   ((f.F.coeff 0).coeff 5).eval (Polynomial.C (BinaryIRSProfile.domain i))=0 ∧
   und.quartic f.F (BinaryIRSProfile.domain i)=0 ∧
   primaryDepth f i=12162 ∧ missDepth f i=3648:=by
 obtain ⟨k,n,hd,h5⟩:=(Finset.mem_filter.mp h).2
 have nr:i∉regular f:=fun hr=> (by decide:(1:ℕ)≠2) (k.symm.trans (Finset.mem_filter.mp hr).2.1)
 have nt:i∉three f:=fun ht=> (by decide:(1:ℕ)≠3) (k.symm.trans (Finset.mem_filter.mp ht).2)
 have h4:=Polynomial.coeff_eq_zero_of_natDegree_lt hd
 rw [evalXAt,Polynomial.coeff_map] at h4 h5
 exact ⟨k,n,h5,h4,by simp [primaryDepth,extra,h,nt,nr],by simp [missDepth,extra,h,nr]⟩
theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤14536:=by
 unfold primaryDepth;split_ifs<;>omega
theorem ugn {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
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
theorem three_mem {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤188965582*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugy {wf r t e:ℕ} (h:wf≤5664000):
  wf≤2*(8514*1476980+378*r+1996*t+3648*e)-1:=by omega
theorem ugw {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(25371+4352)+h*4352≤188965582*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugv {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(25371+4352-5)+h*4351≤188965582*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem ugp {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤14536):
  q*(4352+2*pd)≤188965582*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugq {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤14536):
  q*(4351+2*(pd-k))≤188965582*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugt {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤188965582*q+4352*H):d≤189148366*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (TotalSlots w W₁ s q T J) =
  Fintype.card (TotalSlots w W₂ s q T J):=by cases h;rfl
theorem ugx {n b:ℕ} (a:Fin n→ℕ) (s v J q T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.TightTests (a j) s v J q T)) =
  n*Fintype.card (ubo.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]

end ProximityPrize.SubmissionBinaryLower.une
end ProofsTopBand70Core
end
section
namespace ProximityPrize.SubmissionBinaryLower.une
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
open uia (Pick pad all_pick uAmo)

noncomputable def top {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
  if i∈udc f then 952 else 4352
theorem uCn4 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (hH:H≤42*q) :
   ((∑i,Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T):ℕ):ℤ)-
     ((∑i,Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H)):ℕ):ℤ) ≤
   ((∑i,Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℕ):ℤ)-
     ((∑i,Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):ℕ):ℤ) +
     ((udc f).card:ℤ)*(3052350*((T:ℤ)+1)+5000000000000*q) := by
  have pt (i:I):
     (Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T):ℤ)-
     Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H)) ≤
     (Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℤ)-
     Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)) +
     (if i∈udc f then 3052350*((T:ℤ)+1)+5000000000000*q else 0) := by
    by_cases h:i∈udc f
    · have hk:=(exc_site f i h).1
      have nr:i∉regular f:=fun a=>(Finset.mem_filter.mp a).2.2 (exc_site f i h).2.1
      have nt:i∉three f:=fun a=>(by decide:(2:ℕ)≠3) (hk.symm.trans (Finset.mem_filter.mp a).2)
      have em:primaryDepth f i=12162:=by simp[primaryDepth,nr,nt,h,extra]
      have et:top f i=952:=if_pos h
      rw[et,em,hk,if_pos h,uia.uo0,if_pos (by decide)]
      exact uAmo q T H hH
    have lim:primaryDepth f i≤12200:=by
      by_cases h1:i∈ones f
      · rw[(u7m f i h1).2.2.2.2.1];decide
      · simp only[primaryDepth,extra,Finset.mem_union,h,h1,or_self,ite_false]
        split_ifs <;> omega
    have et:top f i=4352:=if_neg h
    rw[et,if_neg h,add_zero,uia.uo0,if_neg (by decide),all_pick _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
    have extra:Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 4352 29718 q (T-H))=
        Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):=by
      refine uia.same (uia.picked _ _ _ _ _ _ _) (uia.seeds _ _ _ _) ?_
      rintro ⟨⟨k,j,a,b⟩,i'⟩
      simp only[uia.Cell,uia.depth,uia.chosen,uia.within,ukq.localWeight,pad]
      omega
    rw[extra]
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pt i)
  rw[Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul] at h
  simp only[ugg] at h
  exact h

end ProximityPrize.SubmissionBinaryLower.une



namespace ProximityPrize.SubmissionBinaryLower.une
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
open uia (Pick pad all_pick uAmo)
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5664000) (n3:(three f).card≤91857)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (hexc:(extra f).card≤51000)
  (hE:K[X][X]) (gate:uiU.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree≤421126) (mix73:7296*(extra f).card+320*hE.natDegree≤450000000) (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card (ones f).card (uo7 f).card hE.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=188965582*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=ugn f kcap
 have oldW:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) ((udc f).card+(ones f).card):=by
  unfold weight;have hA:A=1476980:=rfl
  rw[hA,h3,extra_card,←Nat.cast_add];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+320*hE.natDegree
 have hW_eq:(W:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)
    ((udc f).card+(ones f).card)+320*hE.natDegree:=by
  unfold W;push_cast;rw[oldW]
 have roomS:1048575*25371≤W:=by
  have t:=pass.1;rw[← hW_eq,zero_mul,add_zero] at t; exact_mod_cast t
 have hWF_le:f.WF≤W:=by
  clear * - roomS hi;omega
 have roomC:1048575*25366≤W-f.WF:=by
  have t:=pass.2.1;rw[← hW_eq,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[t]
 have sr:q*25371≤T+1:=by dsimp only [T]; clear * - hq;omega
 have cr:q*25366≤T-H+1:=by dsimp only [T]; clear * - hq height;omega
 have lowG:(linearDimension 1048575 (W) 4352 q T 25371 1:ℤ)≤
   2*(Fintype.card (TotalSlots wY (W) 4352 q T 25371):ℤ):=by
  exact_mod_cast (uki wY (W) 4352 q T 25371 (by decide) roomS).1
 have highG:2*(Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366):ℤ)≤
   (linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ):=by
  exact_mod_cast (uki wY (W-f.WF) 4351 q (T-H) 25366 (by decide) roomC).2
 have se:(linearDimension 1048575 (W) 4352 q T 25371 1:ℤ)=sourcePart q h (W) d.natDegree:=by
  rw[un8 _ _ _ roomS sr]
  unfold sourcePart T; push_cast; ring
 have ce:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ)=cofactorPart q H h (W) f.WF d.natDegree:=by
  rw[un5 _ _ _ _ _ hWF_le hT roomC cr]
  unfold cofactorPart T; push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(4352+2*primaryDepth f i)≤T+1:=ugp hq hd
  have r2:q*(4351+2*(primaryDepth f i-f.k i))≤T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 4352 q T r1
  have b:=udb (primaryDepth f i-f.k i) 4351 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ) +
   2*outerCost q hE.natDegree +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((ones f).card:ℤ)*(55531680*((T:ℤ)+4352*H+1)) +
    ((regular f).card:ℤ)*((feeRows 8892 4352 378 25371)*((T:ℤ)+4352*H+1)-170492002317*q)+
    ((udc f).card:ℤ)*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H) - ((uo7 f).card:ℤ)*16780800*((T:ℤ)+1)) <
   (linearDimension 1048575 (W) 4352 q T 25371 1:ℤ):=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H)):ℤ) =
   (feeRows 8892 4352 378 25371:ℤ)*((T:ℤ)+4352*H+1)-170492002317*q:=by
  have hc:q*(25371+4*4352)≤T+4352*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 8892 4352 378 25371 q (T+4352*H) (by decide) (by decide) hc
  have tm:ubo.usd 8892 4352 378 25371=1022952013902:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have rone:(Fintype.card (uom.OneTests 12162 4352 3648 25371 (T+4352*H)):ℤ) =
    55531680*((T:ℤ)+4352*H+1):=by
  rw [uom.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=tail_debt f (uo7 f) (uDAx f) T H hT
 have totalRows:=uCn4 f T H height
 have nr:Module.finrank K (uiU.Batch hE 4352 160 19500000000 (190030996*q+1) H)≤
   4672*5*(160*hE.natDegree*(190030996*q+1)+19500000000*(320*(42*q))):=by
  exact (uiU.batch_rank gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 320 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 4352 160 19500000000 (190030996*q+1) H):ℤ)≤outerCost q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold outerCost;push_cast at p;linarith only[p]
 have num_surp:
   (∑ i,Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T)) +
    ((regular f).card*Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H)) +
      (ones f).card*Fintype.card (uom.OneTests 12162 4352 3648 25371 (T+4352*H))) +
    Fintype.card (ud2 ↥(udc f) 952 25371 T H (fun _=> 3648)) +
    Module.finrank K (uiU.Batch hE 4352 160 19500000000 (190030996*q+1) H)+
    Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366) <
   Fintype.card (TotalSlots wY (W) 4352 q T 25371) +
    (∑ i,Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 952 25371 T H (fun _=> 3648) (uty (uo7 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,rone];push_cast at budget td totalRows ⊢;linarith only[lowG,highG,budget,td,totalRows,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)→I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 (uty (uo7 f) i) H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Fibre K)^r*L:=by
  by_cases p:i.val∈uo7 f
  ·rw[uty,if_pos p]
   exact uDAl f le_rfl _ p
  ·rw[uty,if_neg p]
   exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 obtain ⟨o,omem,oonto⟩:=uex (ones f)
 have onefacts (j:Fin (ones f).card):=u7m f (o j) (omem j)
 let hybrid:Fin (regular f).card ⊕ Fin (ones f).card → I:=Sum.elim r o
 let layer:Fin (regular f).card ⊕ Fin (ones f).card → ℕ:=Sum.elim (fun _=>378) (fun _=>3648)
 have num_full:
   (∑ i,Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T)) +
    (∑ j,Fintype.card (uom.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25371 q (T+4352*H))) +
    Fintype.card (ud2 ↥(udc f) 952 25371 T H (fun _=> 3648)) +
    Module.finrank K (uiU.Batch hE 4352 160 19500000000 (190030996*q+1) H)+
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25366) <
   Fintype.card (TotalSlots wY (W) 4352 q T 25371) +
    (∑ i,Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 952 25371 T H (fun _=> 3648) (uty (uo7 f))):=by
  have tc:(∑ j,Fintype.card (uom.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25371 q (T+4352*H))) =
     (regular f).card*Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H))+(ones f).card*Fintype.card (uom.OneTests 12162 4352 3648 25371 (T+4352*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (· + ·)
   · have hh (j:Fin (regular f).card):f.k (hybrid (.inl j))=2:=(facts j).1
     have pp (j:Fin (regular f).card):primaryDepth f (hybrid (.inl j))=8892:=(facts j).2.2.1
     simp only [hh,pp,uom.sites_two,layer,Sum.elim_inl,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   · have hh (j:Fin (ones f).card):f.k (hybrid (.inr j))=1:=(onefacts j).1
     have pp (j:Fin (ones f).card):primaryDepth f (hybrid (.inr j))=12162:=(onefacts j).2.2.2.2.1
     simp only [hh,pp,uom.sites_one,layer,Sum.elim_inr,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25366) =
    Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366):=
   ugk (congrArg (W - ·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,hybrid j=i∧layer j=378:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨.inl j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,hybrid j=i∧layer j=missDepth f i)∨(∃ j,e j=i∧3648=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈udc f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  by_cases ho:i∈ones f
  ·obtain ⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(u7m f i ho).2.2.2.2.2.symm⟩
  ·simp[missDepth,hr,he,ho,extra] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have rcap:(regular f).card+(ones f).card≤2097152:=by
  have hs:=ones_count f;clear * - hs part;omega
 have lm:W+(25371-4)*421126<2*19500000000:=by
  unfold W weight
  have hA:A=1476980:=rfl
  rw[hA];clear * - hexc n3 rcap deg mix73;omega
 have ln:T+(25371-4)*H<190030996*q+1:=by
  unfold T;clear * - height;omega
 have hwcap:wdeg wY f.F≤421126+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,qcap,ec,sc,wt₀,ordQ,capQ⟩:=udj.uBdm
  (J:=25371) (JB:=25371) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) hybrid e (regular f) 378 f.k (primaryDepth f) (missDepth f)
  layer (fun _=> 3648) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic) (by
   rintro (j|j)
   ·exact Or.inl (facts j).1
   ·exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro (j|j);exact (facts j).2.1;exact (onefacts j).2.1)
  L (uty (uo7 f)) (fun j=>by unfold uty;split<;>decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1)
  952 (by decide) (top f) (fun i=>by unfold top;split<;>decide) (fun i=>if_pos (emem i))
  (fun i h=>eonto i (by by_contra hz;have hh:top f i=4352:=if_neg hz;rw[hh] at h;omega))
  (fun i=>(depth_le f i).trans (by decide)) (fun i=>by decide) gate hwcap lm ln num_full
 have wt:ubm Q wY+2*378*(regular f).card≤weight f+320*hE.natDegree+4352*(f.WF-(wY-1)):=by
  exact wt₀
 have rcard:(regular f).card+(ones f).card≤2097152:=by
  have hs:=ones_count f;clear * - hs part;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤189148366*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge: 7296*(extra f).card+320*hE.natDegree≤450000000 ∧ (three f).card≤91857:=⟨mix73,n3⟩
 have qw:ubm Q wY≤46053042536:=ufw hi hcharge wt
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
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (by unfold W;have hh:=ugs f (Az z) many (forced z hzS);clear * - hh;omega)
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(8514:ℤ)*((Az z).card-(A:ℤ))≤800336000:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) mix73 wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 8514 42779 (189148366*q) 46053042536 800336000
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost

end ProximityPrize.SubmissionBinaryLower.une
end
