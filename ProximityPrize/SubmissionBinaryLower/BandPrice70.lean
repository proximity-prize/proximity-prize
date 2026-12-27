import ProximityPrize.SubmissionBinaryLower.BandSystem70
import ProximityPrize.SubmissionBinaryLower.OuterCapture72
import ProximityPrize.SubmissionBinaryLower.TopBand70Price
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option linter.all false
set_option Elab.async false
section ProofsBandPrice70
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
  have hu:=block_upper q T H j k (newN 25366 j k) (newN 25371 j k) (by unfold newN;omega)
  have hl:=block_lower q T H j k (oldN 12160 j k) (oldN 12162 j k)
    (by unfold oldN;omega) (by unfold oldN;omega)
  have diff:(oldN 12162 j k:ℤ)-oldN 12160 j k=2:=by unfold oldN;omega
  have fee:(newN 25366 j k:ℤ)*H≤550000*q:=by
    have he:=Nat.mul_le_mul (show newN 25366 j k≤13000 by unfold newN;omega) hH
    exact_mod_cast (show newN 25366 j k *H≤550000*q by omega)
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
    2*(fee q T H j h (newN 25371) (newN 25366)-fee q T H j h (oldN 12162) (oldN 12160))≤
    (3*(h:ℤ)-3303)*(T+1)+(1220000*(h:ℤ)+730000000)*q := by
  have hu:=block_upper q T H j h 0 (newN 25371 j h) (by omega)
  have hl:=block_lower q T H j h 0 (oldN 12162 j h) (by omega) (by unfold oldN;omega)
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
end ProximityPrize.SubmissionBinaryLower.Band70
end ProofsBandPrice70

section ProofsOuterBand72
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402ExceptionalSupport
open B6402ExceptionalSystem hiding Aux
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open P64LineOrder B6402InterpolationPrice B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree B6407MixedGradedShear
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
open Band70
open scoped Classical
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem interpolateOuter72 {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:J≤JB) (hJ:5≤J)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (total:totalDegree F=5)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (quartic:(F.coeff 1).natDegree=4)
  (kreg: ∀ r,orders (reg r)=2∨orders (reg r)=1∧
    ((F.coeff 0).coeff 5).eval (Polynomial.C (x (reg r)))=0∧B6402RegularWitness.quartic F (x (reg r))=0)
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
  {hE:(K[X])[X]} {bd Mx Nz Dw:ℕ} (gate:Outer72.Gate F hE H)
  (wCap:wdeg w F≤Dw+5*w) (lm:W+(J-4)*Dw<2*Mx) (ln:T+(J-4)*H<Nz)
  (surplus:(∑ i,Fintype.card (Pick (pad J) (primaryOrder i) s (rho i) (length71 J s (rho i)) q T))+
    (∑ r,Fintype.card (ShiftBound71.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)))+
    Fintype.card (ExceptionalRows49 B l JB T H exceptionalDepth)+
    Module.finrank K (Outer72.Batch hE s bd Mx Nz H)+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Pick (pad J-orders i) (primaryOrder i-orders i) (s-1) (rho i) (length71 J s (rho i)-5) q (T-H)))+
    Fintype.card (ExceptionalColumns49 B l JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   Outer72.Paid F (source q T u) hE bd ∧
   resultant F (source q T u) 1 s≠0∧totalDegree (source q T u)≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,resultantOrder (primaryOrder (reg r)) (orders (reg r)) s≤2*l+j → j≤ J+4*s →
    ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=TotalSlots w W s q T J→ K
 let V:=AV K primaryOrder orders rho J s q T H
 let C:=ExceptionalColumns49 B l JB T H exceptionalDepth db→ K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((B6407TotalDegree.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(B6407TotalDegree.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(Band70.system primaryOrder orders rho x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ ShiftBound71.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)→ K) :=
  LinearMap.pi (fun i =>
   (ShiftBound71.mixed_eq F (x (reg i)) (y (reg i)) (orders (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i : B) : C→ₗ[K] ACols49 K l JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs49 K l JB T H (exceptionalDepth i) :=
  (B6402ExceptionalInterpolation.tests49 (bf i) (a i) (L i)
   (Band70.residual primaryOrder orders rho x y fc (bad i))).comp
   ((L₁.comp (LinearMap.fst K (U×V) C)).prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](ExceptionalRows49 B l JB T H exceptionalDepth→ K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let ERows:=(Outer72.checkMap F hE w W s q T H bd Mx Nz J).comp sourceRead
 let rows:=primaryRows.prod (regularRows.prod (BRows.prod ERows))
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H :=
  B6402LocalInput.Sharp.shifted_factor49 (by omega) _ _ (hy (bad r)) fc F heq height fdeg slope (bad0 r) j
 have bfCap:=total_cap_band hw0 fc (J:=5) (by rw[←heq,total])
 have contact (u:U) (v:V)
   (h:Band70.system primaryOrder orders rho x y fc (B6407TotalDegree.extend w W s q T J u,v)=0) :=
   residual_contact primaryOrder orders rho x y fc hw0 hs hJ hH hm hy bfCap hfc
     (B6407TotalDegree.extend w W s q T J u,v)
     (total_cap_band hw0 _ (total_source hw0 u)) h
 have unique:∀ u,rows u=0 → out u=0 → u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:Band70.system primaryOrder orders rho x y fc (B6407TotalDegree.extend w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:B6407TotalDegree.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=by
   funext i
   have con:=contact u v p i
   rw[uu] at con
   let g:=Band70.residual primaryOrder orders rho x y fc (J:=J) (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (H:=H) i
   have eg:g (0,v) = 0-localized (x i) (y i) fc*evalV (includeV (v i)) := by
    change localized (x i) (y i) (decode (width q T) (0:Global K w W s q T)) - (localized (x i) (y i) fc*evalV (includeV (v i))) = _
    have zz:localized (x i) (y i) (decode (width q T) (0:Global K w W s q T))=0:= (localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (x i) (y i)).map_zero
    rw[zz]
   unfold g at eg
   rw[eg] at con
   apply unique_point (hp i) _ (ord i) (exactOrd i) _ (v i) con
   intro hi
   obtain ⟨j,rfl⟩:=hx i hi
   exact ⟨by rw[hf0];exact mul_ne_zero (haN j) (hLne j), fun t=>(hf j t).slope⟩
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2.1) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=Band70.residual primaryOrder orders rho x y fc (J:=J) (W:=W) (s:=s) (q:=q) (T:=T) (H:=H) (bad i)
   have et:=bz ((u,v),z) ez i
   change B6402ExceptionalInterpolation.tests49 (bf i) (a i) (L i) g
    ((B6407TotalDegree.extend w W s q T J u,v),zread i z)=0 at et
   rw[uu,vz,show ((0:Global K w W s q T),(0:V))=0 from rfl] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (l+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=B6402ExceptionalInterpolation.unique_aux49 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (RV K primaryOrder rho J s q T ×
    (((r:R)→ ShiftBound71.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)→ K)×((ExceptionalRows49 B l JB T H exceptionalDepth→ K)×Outer72.Batch hE s bd Mx Nz H)))+
    Module.finrank K (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-5)→ K)<Module.finrank K ((U×V)×C):=by
  simp only[RV,U,V,C,AV,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id,Module.finrank_pi,Module.finrank_pi_fintype,Finset.card_univ,nsmul_eq_mul] using surplus
 have sz':Module.finrank K (RV K primaryOrder rho J s q T ×
    (((r:R)→ ShiftBound71.Sites (orders (reg r)) (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)→ K)×((ExceptionalRows49 B l JB T H exceptionalDepth→ K)×Outer72.Batch hE s bd Mx Nz H)))+
    Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
     (J-totalDegree F)→ K)<Module.finrank K ((U×V)×C):=by
  rw[slope,total]
  exact sz
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=exists_outside_multiples rows out
  (totalMultiples F w W s q T J) unique sz'
 let U':=B6407TotalDegree.extend w W s q T J u
 have hp:Band70.system primaryOrder orders rho x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=proper_total F w W s q T J hw0 hirr (by omega) inv hirrK u notBad
 let v':=injectAll primaryOrder orders rho v
 let v0:Aux K primaryOrder orders s 1 q T H:=fun i=>restrictV (Nat.sub_le_sub_right (hm i) (orders i)) (v' i)
 have hit:ERows ((u,v),z)=0:=congrArg (fun p=>p.2.2.2) zero
 have pay:=Outer72.paid (b:=bd) (M:=Mx) (N:=Nz) (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) hw0 hJ slope inv fdeg quartic height wCap gate lm ln U' (total_source hw0 u) hit
 refine ⟨U',v0,pay,slope ▸ proper,total_source hw0 u,?_,?_,?_⟩
 · intro i
   exact trim_contact (hm i) (v' i) _ _ (ord i) (contact u v hp i).1
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:ShiftBound71.mixed_eq F (x (reg i)) (y (reg i)) (orders (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H) U'=0 :=
   congrFun er i
  exact ShiftBound71.zero_mixed F (x (reg i)) (y (reg i)) (orders (reg i)) (primaryOrder (reg i)) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo (fdeg 0) quartic.le inv (kreg i)
   (fun a _ h => totalCap_coeff (totalDegree_le.mp (total_source hw0 u)) a h) l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2.1) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=Band70.residual primaryOrder orders rho x y fc (J:=J) (W:=W) (s:=s) (q:=q) (T:=T) (H:=H) (bad i)
  change B6402ExceptionalInterpolation.tests49 (bf i) (a i) (L i) g ((U',v),zread i z)=0 at e
  have gr (j:ℕ) (hj:j<exceptionalDepth i):Bounds ((g (U',v)).coeff j) (l+2*j) JB T:=by
    have hr:rho (bad i)<s:=by rw[hb];exact hl
    have h:=(contact u v hp (bad i)).2 hr j (by rw[length71,if_pos hr];have:=he i;omega)
    rw[length71,if_pos hr,hb] at h
    exact h.mono le_rfl hJB le_rfl
  have ht:=detects70 (bf i) (a i) (L i) g ((U',v),zread i z)
    hH (hd i) (hf i) (ha i) (hL i) gr e
  have hs':=restore (bf i) (a i) (L i) (hf0 i) (exceptionalDepth i)
    (g (U',v)) (evalV (v' (bad i))) ht
  change remainderConditions (bf i) (a i) (L i) (exceptionalDepth i)
    (localized (x (bad i)) (y (bad i)) (decode (width q T) U') - bf i*evalV (v' (bad i)) + bf i*evalV (v' (bad i))) at hs'
  rwa [sub_add_cancel] at hs'

section
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres B6402ExceptionalSupport P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem generic_powerBand72 (n:ℕ) (h:n≤5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:B6402LocalSupport.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  B6402LocalSupport.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[←map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem clearedBand72 {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:J≤JB) (hJ:5≤J)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i∧br r=depth)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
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
    ((F.coeff 0).coeff 5).eval (Polynomial.C (x (reg r)))=0∧B6402RegularWitness.quartic F (x (reg r))=0)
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
  {hE:(K[X])[X]} {bd Mx Nz Dw:ℕ} (gate:Outer72.Gate F hE H)
  (wCap:wdeg w F≤Dw+5*w) (lm:W+(J-4)*Dw<2*Mx) (ln:T+(J-4)*H<Nz)
  (surplus:(∑ i,Fintype.card (Pick (pad J) (m i) s (rho i) (length71 J s (rho i)) q T))+
    (∑ r:R,Fintype.card (ShiftBound71.Sites (k (reg r)) (m (reg r)) s (br r) J q (T+s*H)))+
    Fintype.card (ExceptionalRows49 E l JB T H be)+
    Module.finrank K (Outer72.Batch hE s bd Mx Nz H)+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Pick (pad J-k i) (m i-k i) (s-1) (rho i) (length71 J s (rho i)-5) q (T-H)))+
    Fintype.card (ExceptionalColumns49 E l JB T H be db)):
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0∧Q'.natDegree≤ J+4*s ∧
   excluded.card≤ Fintype.card R*H ∧
   (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
   ∀ z∉excluded,Outer72.Clear x F hE z→∀ (P:K[X]) (fits:Finset I),P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) →
    W<2*bd*hE.natDegree+(∑ i,if i∈fits then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,pay,proper,capG,primary,rtests,etests⟩:=interpolateOuter72 hw hs hH hJB hJ x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK total fdeg quartic kreg ord exactOrd (fun i=> (X:Fibre K)^er i) L db hd hLne
  (fun i=> generic_powerBand72 (er i) (er5 i)) hL bad0
  (fun i=>pow_ne_zero _ X_ne_zero) exForm l hl rho hp hb hx hm he gate wCap lm ln surplus
 have bound:=resultant_ordinate_cap F (source q T u) s J (fdeg 0) quartic.le capG
 exact clearedOuter72 hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord
  (fun r => (kreg r).imp_right fun h=> ⟨h.1,h.2.2⟩) regF u v pay proper bound primary rtests L exForm etests

end
end ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
end ProofsOuterBand72

section ProofsTopBand70Core
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B64TopBand70
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6407H16Total (exceptionalCount nativeExceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,B6402ResidualGap.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,B6402ResidualGap.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):B6402ResidualGap.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold B6402ResidualGap.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2∧exceptional f i
theorem excTwo_eq_exceptions {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(B6407LabelAlphabet.exceptions f).card:=rfl
theorem excTwo_card_eq {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
theorem thin_le65 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):thinTwos46 f ⊆ excTwo f:=by
 intro i hi
 obtain ⟨k,ex,_⟩:=mem_thinTwos46.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩

theorem thinTotalSum (w₀ n:ℕ):
   (∑ j∈Finset.range n,(((w₀:ℤ)+2*j+1)))=(n:ℤ)*(w₀+n):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
theorem thinExtraSum (w₀ J₀ n:ℕ):
   (∑ j∈Finset.range n,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=
     (n:ℤ)*(w₀+n)*(J₀+1)+(n:ℤ)*(n-1)*(3*(w₀:ℤ)+1+4*n):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];push_cast;ring
noncomputable def width72 {E:Finset I} (zc:Finset I) (i:↥E):ℕ:=if i.val∈zc then 0 else 1

theorem tail_debt_general (w₀ J₀:ℕ) (hj:1≤J₀) (E zc:Finset I) (sub:zc⊆E) (T H:ℕ) (ht:H≤T) (b:ℕ) (cost extra:ℤ)
 (cs:(b:ℤ)*(w₀+b)=cost) (es:(b:ℤ)*(w₀+b)*(J₀+1)+(b:ℤ)*(b-1)*(3*(w₀:ℤ)+1+4*b)=extra):
  (Fintype.card (ExceptionalRows49 ↥E w₀ J₀ T H (fun _=> b)):ℤ) -
   Fintype.card (ExceptionalColumns49 ↥E w₀ J₀ T H (fun _=> b) (width72 zc)) ≤
   (E.card:ℤ)*(cost*((T:ℤ)+1)+extra*H) - (zc.card:ℤ)*cost*((T:ℤ)+1):=by
 have single (db:ℕ) (one:ℤ) (hd:db=0∧one=1∨db=1∧one=0):
   (∑ i:Fin b,(((testBox49 w₀ J₀ T H i.val).card:ℤ)-(auxBox49 w₀ J₀ T H db i.val).card)) ≤
    cost*((T:ℤ)+1)+extra*H-cost*(one*((T:ℤ)+1)):=by
  have c: (∑ j∈Finset.range b,((w₀:ℤ)+2*j+1))=cost:=by rw[thinTotalSum,cs]
  have d: (∑ j∈Finset.range b,((w₀:ℤ)+2*j+1)*(J₀+1+6*(j:ℤ)))=extra:=by rw[thinExtraSum,es]
  rw[← c,← d,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db≤J₀+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have h0:0≤((w₀:ℤ)+2*(i:ℕ)+1)*H:=by positivity
  have h3:0≤((w₀:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> linarith only[h0,h3]
 have point (i:↥E):
    (∑ j:Fin b,(((testBox49 w₀ J₀ T H j.val).card:ℤ)-(auxBox49 w₀ J₀ T H (width72 zc i) j.val).card)) ≤
    cost*((T:ℤ)+1)+extra*H-cost*((if i.val∈zc then (1:ℤ) else 0)*((T:ℤ)+1)):=by
  apply single
  unfold width72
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
 simp only[ExceptionalRows49,ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum]
 simp only[Finset.sum_sub_distrib] at all
 linarith only[all]

theorem tail_debt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (zc:Finset I) (sub:zc⊆thinTwos46 f) (T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 952 25371 T H (fun _=> 3648)):ℤ) -
   Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 952 25371 T H (fun _=> 3648) (width72 zc)) ≤
   ((thinTwos46 f).card:ℤ)*(16780800*((T:ℤ)+1)+657908420544*H) - (zc.card:ℤ)*16780800*((T:ℤ)+1):=by
 exact tail_debt_general 952 25371 (by decide) (thinTwos46 f) zc sub T H ht 3648 _ _ (by norm_num) (by norm_num)


section
open B6402FibreSlice P64Found P64LineOrder
local notation (priority := high) "X" => Polynomial.X
noncomputable def pureFive72 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=2∧exceptional f i ∧
  ((evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 ∨
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0) ∧
  (taylor (linePow u₀ u₁ q i) (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4=0

theorem pure_sub72 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):pureFive72 f⊆thinTwos46 f:=by
 intro i h
 obtain ⟨two,bad,hc,_⟩:=(Finset.mem_filter.mp h).2
 exact mem_thinTwos46.mpr ⟨two,bad,hc⟩

private theorem taylor_coeff_sum72 {R:Type*} [CommRing R] (p:R[X]) (x:R) (n k:ℕ)
  (d:p.natDegree< n):
  (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)):=by
 nth_rw 1 [p.as_sum_range' n d]
 simp only[map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
private theorem cubic72 (p:K[X][X]) (x:K[X]) (de:p.natDegree≤5):
  (taylor x p).coeff 3=p.coeff 3:=by
 rw[taylor_coeff_sum72 _ _ 6 _ (de.trans_lt (by decide))]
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
theorem pureThree_fibre72 {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (one:f.k i=2) (bad:B6407LabelFibre.exceptional f i)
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
  rw[localized_slice,←f.eq,linear_slice x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=B6407LabelFibre.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ B6407LabelFibre.leading_ne f i bad)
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
  B6407LabelFibre.tail_seed_cap f i height bad L form b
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

theorem pure_fibre72 {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hi:i∈pureFive72 f):
  ∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 0 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^r*L:=by
 obtain ⟨two,bad,hc,h4⟩:=(Finset.mem_filter.mp hi).2
 rcases hc.symm with top|hc
 ·obtain ⟨L,ln,bd,eq⟩:=pureThree_fibre72 f height i two bad top h4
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
  rw[localized_slice,←f.eq,linear_slice x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L₀,deg₀,lc,form₀⟩:=B6407LabelFibre.tail_data f i bad
 rw[two] at deg₀ form₀
 change g=X^3*L₀ at form₀
 have h0c:L₀.coeff 0=0:=by
  have h:g.coeff 3=0:=(cubic72 _ y (natDegree_map_le.trans (f.degree 0))).trans hc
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
 have hn₀:L₀≠0:=leadingCoeff_ne_zero.mp (lc ▸ B6407LabelFibre.leading_ne f i bad)
 have hn:L≠0:=fun h=> hn₀ (by rw[hdiv,hdiv1,h,mul_zero,mul_zero])
 have hs (b:ℕ):(L.coeff b).natDegree≤ H:=
  by
   dsimp only [L,L₁]
   rw[coeff_divX,coeff_divX]
   apply B6407LabelFibre.tail_seed_cap f i height bad L₀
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
noncomputable def extra {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=thinTwos46 f ∪ ones f
theorem one_order {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {i:I} (h:i∈ones f):f.k i=1:=
 (Finset.mem_filter.mp h).2.1
theorem extra_card {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (extra f).card=(thinTwos46 f).card+(ones f).card:=by
 apply Finset.card_union_of_disjoint
 apply Finset.disjoint_left.mpr
 intro i hi ho
 have h:=(Finset.mem_filter.mp (thin_le65 f hi)).2.1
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
theorem weight_affine (nr n₀ n₁ n₃ E N:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(8514*1477060+378*nr+1996*n₃+3648*N)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E N:=by
 have po:1≤2*(8514*1477060+378*nr+1996*n₃+3648*N):=by omega
 zify [po];unfold affineWeight;omega
theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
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
 unfold weight;have hA:A=1477060:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1477060≤a)=>
  (by omega:2*(8514*1477060+378*r+1996*t+3648*e)-1 <
   a*(2*8514)+r*(2*378)+t*(2*1996)+e*(2*3648)))
  Az.card (regular f).card (three f).card (extra f).card many
theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (8514+r+t+e) k 4352≤l+2*r):
  (2*8514:ℤ)+2*(t:ℤ)+2*(e:ℤ)+4352*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
theorem cleaned_weight_numeric (w wf nr nt ne u73:ℕ) (h1:wf≤5664000) (h2:7296*ne+u73≤390120320 ∧ nt≤90698)
  (h3:w+2*378*nr≤2*(8514*1477060+378*nr+1996*nt+3648*ne)-1+u73+4352*(wf-1048574)):
  w≤45989898368:=by
 have up : wf-1048574≤4615426 := Nat.sub_le_sub_right h1 1048574
 have top : w+2*378*nr≤2*(8514*1477060+378*nr+1996*nt+3648*ne)+u73+4352*4615426 :=
  h3.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.sub_le _ _) _) (Nat.mul_le_mul_left 4352 up))
 linarith only [top,h2.1,h2.2]
theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {u73:ℕ} (hi:f.WF≤5664000) (charge:7296*(extra f).card+u73≤390120320 ∧ (three f).card≤90698)
  (wt:weightedSupportDegree Q wY+2*378*(regular f).card≤weight f+u73+4352*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤45989898368:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477060:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ _ hi charge wt
theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) {u73:ℕ} (hexc:7296*(extra f).card+u73≤390120320)
  (wt:weightedSupportDegree Q wY+2*378*(regular f).card≤weight f+u73+4352*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 4352≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 756 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(8514:ℤ)*((Az.card:ℤ)-(A:ℤ))≤740456320:=by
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
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,B6402ResidualGap.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,B6402ResidualGap.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold B6402ResidualGap.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(weightedSupportDegree Q wY:ℤ)+756*((regular f).card:ℤ) ≤
   2*(8514*1477060+378*((regular f).card:ℤ)+1996*((three f).card:ℤ)+3648*((extra f).card:ℤ))-1+u73+4352*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(8514*1477060+378*(regular f).card+1996*(three f).card+3648*(extra f).card):=
   (fun r t e=> (by omega:1≤2*(8514*1477060+378*r+1996*t+3648*e))) _ _ _
  have hW:(weight f:ℤ)=2*(8514*1477060+378*((regular f).card:ℤ)+1996*((three f).card:ℤ)+3648*((extra f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477060:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤80500:=by omega
 have hEC:7296*((extra f).card:ℤ)+u73≤390120320:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ extra f).card:ℤ):=by positivity
 change _-_+2*(8514:ℤ)*((Az.card:ℤ)-(1477060:ℕ))≤(740456320:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 8514 0 +
   ((count f.k 1:ℤ)-(ones f).card)*localCost q T H 8514 1 +
   ((ones f).card:ℤ)*localCost q T H 12162 1 +
   ((exceptionalCount f:ℤ)-(thinTwos46 f).card)*localCost q T H 8514 2 +
   ((thinTwos46 f).card:ℤ)*localCost q T H 12162 2 +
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
   (if i∈thinTwos46 f then localCost q T H 12162 2 - localCost q T H 8514 2 else 0) +
   (if i∈s2r then localCost q T H 8892 2 else 0) +
   (if i∈s3 then localCost q T H 10510 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉excTwo f):i∉thinTwos46 f:=fun hi=>ne (thin_le65 f hi)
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
    by_cases hx:i∈thinTwos46 f <;> simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth,hx,extra,no (by decide)] <;> ring
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,primaryDepth,extra,no (by decide)]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,primaryDepth,extra,no (by decide)]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[excTwo_card_eq]; unfold count; ring
theorem sum_int_sub {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
theorem enum_finset (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
theorem regular_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=8892∧missDepth f i=378:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ thinTwos46 f:=fun he=> fibre.2 (Finset.mem_filter.mp (thin_le65 f he)).2.2
 have no:i∉ones f:=fun ho=> (by decide:(2:ℕ)≠1) (fibre.1.symm.trans (one_order ho))
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne,extra,no]
 ·simp[missDepth,h,ne,extra,no]
theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈thinTwos46 f):f.k i=2∧exceptional f i∧missDepth f i=3648:=by
 have fibre:=(Finset.mem_filter.mp (thin_le65 f h)).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h,extra]⟩
theorem marked_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈ones f):f.k i=1 ∧ ¬exceptional f i ∧
   ((f.F.coeff 0).coeff 5).eval (Polynomial.C (BinaryIRSProfile.domain i))=0 ∧
   B6402RegularWitness.quartic f.F (BinaryIRSProfile.domain i)=0 ∧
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
theorem partition_counts {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 ∧
  (three f).card=count f.k 3:=by
 classical
 have sumk:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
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
theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤204295345*q:=by
 rcases hq with rfl | rfl<;>omega
theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5664000):
  wf≤2*(8514*1477060+378*r+1996*t+3648*e)-1:=by omega
theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(25371+4352)+h*4352≤204295345*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(25371+4352-5)+h*4351≤204295345*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤14536):
  q*(4352+2*pd)≤204295345*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤14536):
  q*(4351+2*(pd-k))≤204295345*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤204295345*q+4352*H):d≤204478129*q:=by
 rcases hq with rfl | rfl<;>omega
theorem card_graded_congr {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (TotalSlots w W₁ s q T J) =
  Fintype.card (TotalSlots w W₂ s q T J):=by cases h;rfl
theorem sum_test_card48 {n b:ℕ} (a:Fin n→ℕ) (s v J q T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (B6402RegularSystem.TightTests (a j) s v J q T)) =
  n*Fintype.card (B6402RegularSystem.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]

end ProximityPrize.SubmissionBinaryLower.B64TopBand70
end ProofsTopBand70Core
