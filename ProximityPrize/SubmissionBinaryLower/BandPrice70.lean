import ProximityPrize.SubmissionBinaryLower.BandSystem70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Band70
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402FilteredJets B6402ProductJets B6402PrimarySystem B6402QuotientSpace
open B6402LocalSupport B6402ExceptionalSupport B6402ExceptionalSystem P64Found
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
      exact ⟨(mem_localBasisFinset_iff _ _ _ _ _ _).mp he,ht⟩
    · rintro ⟨hc,ht⟩
      exact ⟨⟨⟨_,(mem_localBasisFinset_iff m s k j a b).mpr hc⟩,i,ht⟩,rfl⟩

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
end ProximityPrize.SubmissionBinaryLower.Band70

set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Band70
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402FilteredJets B6402ProductJets B6402PrimarySystem B6402QuotientSpace
open B6402LocalSupport B6402ExceptionalSupport B6402ExceptionalSystem P64Found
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

theorem block_upper (q T H j k u v:ℕ) (hu:u≤v) :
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

theorem block_lower (q T H j k u v:ℕ) (hu:u≤v) (h:j+k+2*v≤30000) :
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

def gap (j k:ℕ):ℤ:=(newN 25367 j k:ℤ)-newN 25362 j k
theorem gap_sum (j h:ℕ) (he:j+h≤4352):
    2*(∑k∈Finset.range h,gap j k)≤5*h+1:=by
  have e:∑k∈Finset.range h,gap j k =
      2*h+(newN 25367 j 0:ℤ)-newN 25367 j h:=by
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
    block q T j k (newN 25367 j k)-block q (T-H) j k (newN 25362 j k) -
    (block q T j k (oldN 12162 j k)-block q (T-H) j k (oldN 12160 j k)) ≤
      (gap j k-2)*(T+1)+610000*q:=by
  have hu:=block_upper q T H j k (newN 25362 j k) (newN 25367 j k) (by unfold newN;omega)
  have hl:=block_lower q T H j k (oldN 12160 j k) (oldN 12162 j k)
    (by unfold oldN;omega) (by unfold oldN;omega)
  have diff:(oldN 12162 j k:ℤ)-oldN 12160 j k=2:=by unfold oldN;omega
  have fee:(newN 25362 j k:ℤ)*H≤550000*q:=by
    have he:=Nat.mul_le_mul (show newN 25362 j k≤13000 by unfold newN;omega) hH
    exact_mod_cast (show newN 25362 j k *H≤550000*q by omega)
  rw [diff] at hl
  unfold gap
  linarith only [hu,hl,fee]
end
end ProximityPrize.SubmissionBinaryLower.Band70

set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Band70
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402FilteredJets B6402ProductJets B6402PrimarySystem B6402QuotientSpace
open B6402LocalSupport B6402ExceptionalSupport B6402ExceptionalSystem P64Found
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
    2*(fee q T H j h (newN 25367) (newN 25362)-fee q T H j h (oldN 12162) (oldN 12160))≤
    (3*(h:ℤ)-3303)*(T+1)+(1220000*(h:ℤ)+730000000)*q := by
  have hu:=block_upper q T H j h 0 (newN 25367 j h) (by omega)
  have hl:=block_lower q T H j h 0 (oldN 12162 j h) (by omega) (by unfold oldN;omega)
  have n1:(newN 25367 j h:ℤ)=10508:=by unfold newN;omega
  have n2:(oldN 12162 j h:ℤ)=12162-h:=by unfold oldN;omega
  have z:block q (T-H) j h 0=0:=by simp [block]
  rw[n1,z] at hu
  rw[n2,z] at hl
  push_cast at hu hl
  have sum:line q T j (newN 25367) h-line q (T-H) j (newN 25362) h-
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
  linarith only[hu,hl,sum,g,show (0:ℤ)≤T by positivity,show (0:ℤ)≤q by positivity,show (0:ℤ)≤(h:ℤ)*q by positivity]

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
    count 4352 952 q T (newN 25367)-count 4351 952 q (T-H) (newN 25362) -
    (count 4352 952 q T (oldN 12162)-count 4351 952 q (T-H) (oldN 12160)) ≤
    (3052350:ℤ)*(T+1)+5000000000000*q:=by
  have sumBound (n:ℕ) (hn:n≤3400):
      4*∑h∈Finset.range n, (fee q T H (4352-h) h (newN 25367) (newN 25362)-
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
end ProximityPrize.SubmissionBinaryLower.Band70

set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Band70
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402FilteredJets B6402ProductJets B6402PrimarySystem B6402QuotientSpace
open B6402LocalSupport B6402ExceptionalSupport B6402ExceptionalSystem P64Found
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
open scoped Classical
theorem thin_charge (q T H:ℕ) (hH:H≤42*q) :
    (Fintype.card (Pick (pad 25367) 12162 4352 952 25367 q T):ℤ)-
      Fintype.card (Pick (pad 25367-2) 12160 4351 952 25362 q (T-H)) ≤
    (Fintype.card (Seeds 12162 4352 q T):ℤ)-Fintype.card (Seeds 12160 4351 q (T-H))+
     ((3052350:ℤ)*(T+1)+5000000000000*q):=by
  rw[split_new _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
     split_new _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
     split_old 12162 4352 952 q T (by decide),split_old 12160 4351 952 q (T-H) (by decide)]
  push_cast
  rw [high_count,high_count,high_count,high_count]
  linarith only[pay_each q T H hH]
end
end ProximityPrize.SubmissionBinaryLower.Band70
