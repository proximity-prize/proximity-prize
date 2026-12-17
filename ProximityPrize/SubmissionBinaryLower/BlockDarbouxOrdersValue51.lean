import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionLayout51
import ProximityPrize.SubmissionBinaryLower.FourthPoleEven48
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
namespace Move51
open Module
variable {L:Type} [Field L] [Algebra K L]
namespace Layout
variable (q:Layout)

def liftSpace (a:q.space K):q.space L:=fun j k l i=>algebraMap K L (a j k l i)
def projSpace (p:L→ₗ[K]K) (a:q.space L):q.space K:=fun j k l i=>p (a j k l i)

def projSub (U:Submodule L (q.space L)):Submodule K (q.space K):=
  Submodule.span K {v | ∃a∈U,∃p:L→ₗ[K]K,v=q.projSpace p a}

omit [CharP K 2] in
theorem projSub_bound (U:Submodule L (q.space L)):
    finrank L U≤finrank K (q.projSub (K:=K) U):=by
  let V:=q.projSub (K:=K) U
  let B:=Module.finBasis K V
  let A:=fun i=>q.liftSpace (L:=L) (B i).val
  let W:=Submodule.span L (Set.range A)
  have ss (v:q.space K) (hv:v∈V):q.liftSpace (L:=L) v∈W:=by
    let x:V:=⟨v,hv⟩
    have e:q.liftSpace v=∑i,algebraMap K L (B.repr x i) • A i:=by
      funext j k l t
      have s:=congrArg (fun z:V=>z.val j k l t) (B.sum_repr x)
      simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
        Pi.smul_apply,smul_eq_mul] at s
      simp only [liftSpace,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,A]
      change algebraMap K L (x.val j k l t)=_
      rw [←s,map_sum]
      simp only [map_mul]
    rw [e]
    exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self i)))
  have uw:U≤ W:=by
    intro a ha
    let B₀:=Basis.ofVectorSpace K L
    let J:=Finset.univ.biUnion fun j=>Finset.univ.biUnion fun k=>
        Finset.univ.biUnion fun l=>Finset.univ.biUnion fun t=>
           (B₀.repr (a j k l t)).support
    have e:a=∑i∈J,B₀ i • q.liftSpace (L:=L) (q.projSpace (B₀.coord i) a):=by
      funext j k l t
      have hh:=B₀.linearCombination_repr (a j k l t)
      rw [Finsupp.linearCombination_apply,Finsupp.sum] at hh
      have sub:(B₀.repr (a j k l t)).support⊆J:=by
        intro i hi
        unfold J
        simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
        exact ⟨j,k,l,t,hi⟩
      rw [Finset.sum_subset sub (by intro i _ hi;rw [Finsupp.notMem_support_iff.mp hi,zero_smul])] at hh
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,liftSpace,projSpace]
      refine hh.symm.trans (Finset.sum_congr rfl ?_)
      intro i _
      rw [Algebra.smul_def,mul_comm]
      rfl
    rw [e]
    exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _
       (ss _ (Submodule.subset_span ⟨a,ha,B₀.coord i,rfl⟩)))
  exact (Submodule.finrank_mono uw).trans ((finrank_span_le_card _).trans (by
    rw [Set.toFinset_card];exact (Fintype.card_range_le _).trans (Fintype.card_fin _).le))
#print axioms projSub_bound
end Layout
end Move51
end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
namespace Move51
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]

section
def liftRat (K L:Type) [Field K] [Field L] [Algebra K L]:FractionRing K[X]→+*FractionRing L[X]:=
  IsFractionRing.lift (g:=(algebraMap L[X] (FractionRing L[X])).comp (mapRingHom (algebraMap K L))) (by
     intro a b h;exact Polynomial.map_injective _ (algebraMap K L).injective ((IsFractionRing.injective L[X] (FractionRing L[X])) h))

omit [CharP K 2] in
theorem liftRat_map (a:K[X]):liftRat K L (φ a)=ψ (μ a):=
  by
    unfold liftRat
    exact IsFractionRing.lift_algebraMap (K:=FractionRing K[X]) (g:=(ψ).comp μ) (by intro a b h;exact Polynomial.map_injective _ (algebraMap K L).injective ((IsFractionRing.injective L[X] (FractionRing L[X])) h)) a

def shadow (p:L→ₗ[K]K) (a:L[X]):= ∑i∈a.support,monomial i (p (a.coeff i))
variable (p:L→ₗ[K]K)

omit [CharP K 2] in
theorem shadow_coeff (a:L[X]) (i:ℕ):(shadow p a).coeff i=p (a.coeff i):=by
  rw [shadow,finsetSum_coeff,Finset.sum_eq_single i,coeff_monomial,Finsupp.single_eq_same]
  · intro j _ hj
    rw [coeff_monomial,Finsupp.single_eq_of_ne (Ne.symm hj)]
  · intro hn
    rw [notMem_support_iff.mp hn,map_zero,map_zero,coeff_zero]

omit [CharP K 2] in
theorem shadow_mul (a:K[X]) (b:L[X]):shadow p (μ a*b)=a*shadow p b:=by
   apply Polynomial.ext
   intro i
   rw [shadow_coeff,coeff_mul,coeff_mul,map_sum]
   apply Finset.sum_congr rfl
   intro j hj
   rw [show μ a=a.map ι from rfl,coeff_map,shadow_coeff,←Algebra.smul_def,map_smul,smul_eq_mul]

omit [CharP K 2] in
theorem shadow_add (a b:L[X]):shadow p (a+b)=shadow p a+shadow p b:=by
   apply Polynomial.ext
   intro i
   rw [shadow_coeff,coeff_add,map_add,coeff_add,shadow_coeff,shadow_coeff]

omit [CharP K 2] in
theorem shadow_zero:shadow p 0=0:=by simp [shadow]

omit [CharP K 2] in
theorem shadow_dvd {a:K[X]} {b:L[X]} (dvd:μ a∣b):a∣shadow p b:=by
   obtain ⟨c,rfl⟩:=dvd
   exact ⟨_,shadow_mul _ _ _⟩

def Across (p:L→ₗ[K]K) (x:EL) (y:E):Prop:=
  ∃ (z:L[X]) (b:K[X]),b≠0∧ψ z=ψ (μ b)*x∧φ (shadow p z)=φ b*y

variable {p} {x x':FractionRing L[X]} {y y':FractionRing K[X]}
omit [CharP K 2] in
theorem Across.pol (p:L→ₗ[K]K) (a:L[X]):Across p (ψ a) (φ (shadow p a)):=
  ⟨a,1,one_ne_zero,by rw [map_one,map_one,one_mul],by rw [map_one,one_mul]⟩

omit [CharP K 2] in
theorem Across.add (a:Across p x y) (b:Across p x' y'):Across p (x+x') (y+y'):=by
   obtain ⟨z,c,cn,h₁,h₂⟩:=a
   obtain ⟨w,e,en,h₃,h₄⟩:=b
   refine ⟨μ e*z+μ c*w,c*e,mul_ne_zero cn en,?_,?_⟩
   · rw [map_add,map_mul,map_mul,map_mul,map_mul,h₁,h₃];ring
   · rw [shadow_add,shadow_mul,shadow_mul,map_add,map_mul,map_mul,map_mul,h₂,h₄];ring

omit [CharP K 2] in
theorem Across.scale (a:Across p x y) (t:E):Across p (liftRat K L t*x) (t*y):=by
   obtain ⟨z,c,cn,h₁,h₂⟩:=a
   obtain ⟨w,e,en,rfl⟩:=IsFractionRing.div_surjective K[X] t
   have enn:e≠0:=nonZeroDivisors.ne_zero en
   have nn:φ e≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr enn
   have lnn:ψ (μ e)≠0:=by
     rw [←liftRat_map];exact (_root_.map_ne_zero _).mpr nn
   refine ⟨μ w*z,c*e,mul_ne_zero cn enn,?_,?_⟩
   · rw [map_mul,map_mul,map_mul,map_div₀,liftRat_map,liftRat_map,h₁]
     field_simp
   · rw [shadow_mul,map_mul,map_mul,h₂]
     field_simp

omit [CharP K 2] in
theorem Across.times (a:Across p x y) (t:E):Across p (x*liftRat K L t) (y*t):=by
   rw [mul_comm,mul_comm y];exact a.scale t

omit [CharP K 2] in
theorem Across.sum {I:Type} (s:Finset I) (a:I→ EL) (b:I→ E)
    (h:∀j∈s,Across p (a j) (b j)):
    Across p (∑j∈s,a j) (∑j∈s,b j):=by
  induction s using Finset.induction_on with
  | empty=> simpa [shadow_zero] using Across.pol p 0
  | @insert j s hj ih=>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih (fun l hl=> h l (Finset.mem_insert_of_mem hl)))

omit [CharP K 2] in
theorem Across.recover {g:L[X]} (h:Across p (ψ g) y):φ (shadow p g)=y:=by
  obtain ⟨z,c,cn,h₁,h₂⟩:=h
  rw [←map_mul] at h₁
  rw [IsFractionRing.injective _ _ h₁,shadow_mul,map_mul] at h₂
  exact mul_left_cancel₀ ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr cn) h₂

end
section
local notation "φ("y")" => eval₂RingHom (algebraMap K[X] E) y
local notation "ψ("y")" => eval₂RingHom (algebraMap L[X] EL) y

omit [CharP K 2] in
theorem liftRat_eval (y:E) (A:BiPoly K):
    liftRat K L (φ(y) A)=ψ(liftRat K L y) (A.map μ):=by
   induction A using Polynomial.induction_on' with
   | add a b ha hb=> rw [map_add,map_add,ha,hb,Polynomial.map_add,map_add]
   | monomial n a=>
      rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,evC,evX,map_mul,map_pow,liftRat_map,
          Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,evC,evX]

omit [CharP K 2] in
theorem mapDx (A:BiPoly K):(dXBi A).map μ=dXBi (A.map μ):=by
  apply Polynomial.ext
  intro i
  rw [coeff_map,coeff_dXBi,coeff_dXBi,coeff_map]
  exact (derivative_map _ ι).symm

omit [CharP K 2] in
theorem mapHxx (A:BiPoly K):(Hxx51 A).map μ=Hxx51 (A.map μ):=by
  apply Polynomial.ext
  intro i
  rw [coeff_map,coeff_Hxx51,coeff_Hxx51,coeff_map]
  exact (hasseDeriv_map ι _ _).symm

omit [CharP K 2] in
theorem mapR (h f:BiPoly K):(R51 h f).map μ=R51 (h.map μ) (f.map μ):=by
  have x:μ X=X:=map_X _
  simp only [R51,Polynomial.map_mul,Polynomial.map_add,map_C,map_X,x,mapDx]

omit [CharP K 2] in
theorem mapS (h f:BiPoly K):(S51 h f).map μ=S51 (h.map μ) (f.map μ):=by
  simp only [S51,J51,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,mapR,mapDx,
      mapHxx,←derivative_map,←hasseDeriv_map]

variable [CharP L 2] {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
include N NL
theorem liftRat_d12 (y:E):
    liftRat K L (d.d1 y)=dL.d1 (liftRat K L y) ∧
    liftRat K L (d.d2 y)=dL.d2 (liftRat K L y):=by
  obtain ⟨a,b,bn,e⟩:=IsFractionRing.div_surjective K[X] y
  have n:φ b≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr
       (nonZeroDivisors.ne_zero bn)
  have e1:φ b*y=φ a:=by rw [←e,mul_div_cancel₀ _ n]
  have e2:ψ (μ b)*liftRat K L y=ψ (μ a):=by
    rw [←liftRat_map,←liftRat_map,←map_mul,e1]
  have n':ψ (μ b)≠0:=by rw [←liftRat_map];exact (_root_.map_ne_zero _).mpr n
  have h1:=congrArg (liftRat K L) (congrArg d.d1 e1)
  have h2:=congrArg dL.d1 e2
  rw [d.m1,N.map1,N.map1,map_add,map_mul,map_mul,liftRat_map,liftRat_map,liftRat_map] at h1
  rw [dL.m1,NL.map1,NL.map1] at h2
  simp only [coe_mapRingHom,hasseDeriv_map] at h2
  have s:=mul_left_cancel₀ n' (add_right_cancel (h1.trans h2.symm))
  refine ⟨s,?_⟩
  have h3:=congrArg (liftRat K L) (congrArg d.d2 e1)
  have h4:=congrArg dL.d2 e2
  rw [d.m2,N.map2,N.map1,N.map2] at h3
  simp only [map_add,map_mul,liftRat_map,s] at h3
  rw [dL.m2,NL.map2,NL.map1,NL.map2] at h4
  simp only [coe_mapRingHom,hasseDeriv_map] at h4
  exact mul_left_cancel₀ n' (add_right_cancel (add_right_cancel (h3.trans h4.symm)))

theorem liftRat_value (h f:BiPoly K) (y:E):
    liftRat K L (value51 h f d y)=value51 (h.map μ) (f.map μ) dL (liftRat K L y):=by
   simp only [value51,Z,map_add,map_mul,map_pow,liftRat_eval,mapS,(liftRat_d12 N NL y).2]

#print axioms liftRat_value
end
end Move51
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
namespace Move51

local notation "V("y")" => eval₂RingHom φ y
namespace Layout

def Bounded (q:Layout) (r b:K[X]) (i:ℕ) (v:E):Prop:=
  ∃G:K[X],G.natDegree+i*(q.W+3*q.D)≤2*q.L+12*q.D ∧
   φ G*φ r^(2*(q.M-6*i))=φ b^(2*(q.M-8*i))*v

variable {q:Layout} {r b:K[X]} {i:ℕ}
omit [CharP K 2] in
theorem Bounded.add {v z:E} (a:q.Bounded r b i v) (c:q.Bounded r b i z):
    q.Bounded r b i (v+z):=by
  obtain ⟨A,ad,ae⟩:=a
  obtain ⟨C,cd,ce⟩:=c
  have t:=natDegree_add_le A C
  refine ⟨A+C,by omega,?_⟩
  rw [map_add,add_mul,ae,ce,mul_add]

variable {h f:BiPoly K} {μ:K[X]} {y:FractionRing K[X]}
variable (u:Travel51 d h f r μ b y q.D q.ws q.R q.W)
variable (a:q.space K)

include u in
theorem mono (j:Fin 4) (k:Fin 2) (hi:i≤ j.val):
   q.Bounded r b i (V(y) (q.pol r μ j k a)*V(y) (R51 h f)^k.val*(value51 h f d y)^(j.val-i)):=by
  have t:=j.isLt
  have m:i≤3:=by omega
  unfold Bounded pol
  simpa only [LinearMap.comp_apply,mul_assoc] using u.clear _ _ _ _ _ _ _ hi
     ((Nat.mul_le_mul_right _ m).trans q.room) (q.base_price j k a)

include u in
theorem part (j:Fin 4) (hi:i≤ j.val):
   q.Bounded r b i (V(y) (q.combined h f r μ j a)*(value51 h f d y)^(j.val-i)):=by
   have e:=(mono u a j 0 hi).add (mono u a j 1 hi)
   change q.Bounded r b i
     (V(y) (q.pol r μ j 0 a+R51 h f*q.pol r μ j 1 a)*(value51 h f d y)^(j.val-i))
   rw [map_add,map_mul,add_mul,mul_comm (V(y) (R51 h f))]
   simpa only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] using e

theorem out (q:Layout) {h f:BiPoly K} {r μ b:K[X]} {y:E}
    (u:Travel51 d h f r μ b y q.D q.ws q.R q.W) (a:q.space K):
    q.Bounded r b 0 ((q.family h f r μ).out y (value51 h f d y) a):=by
  have t (j:Fin 4):=part (q:=q) u a j (Nat.zero_le _)
  have e:q.Bounded r b 0 (V(y) (q.combined h f r μ 3 a)*value51 h f d y^3+
      V(y) (q.combined h f r μ 2 a)*value51 h f d y^2+
      V(y) (q.combined h f r μ 1 a)*value51 h f d y^1+
      V(y) (q.combined h f r μ 0 a)*value51 h f d y^0):=
    (((t 3).add (t 2)).add (t 1)).add (t 0)
  rw [pow_one,pow_zero,mul_one] at e
  exact e

theorem one (q:Layout) {h f:BiPoly K} {r μ b:K[X]} {y:E}
    (u:Travel51 d h f r μ b y q.D q.ws q.R q.W) (a:q.space K):
    q.Bounded r b 1 ((q.family h f r μ).one y (value51 h f d y) a):=by
  have e:q.Bounded r b 1 (V(y) (q.combined h f r μ 1 a)*value51 h f d y^0+
      V(y) (q.combined h f r μ 3 a)*value51 h f d y^2):=
    (part (q:=q) u a 1 (i:=1) (by decide)).add (part u a 3 (i:=1) (by decide))
  rw [pow_zero,mul_one] at e
  exact e

theorem two (q:Layout) {h f:BiPoly K} {r μ b:K[X]} {y:E}
    (u:Travel51 d h f r μ b y q.D q.ws q.R q.W) (a:q.space K):
    q.Bounded r b 2 ((q.family h f r μ).two y (value51 h f d y) a):=by
  have e:q.Bounded r b 2 (V(y) (q.combined h f r μ 2 a)*value51 h f d y^0+
      V(y) (q.combined h f r μ 3 a)*value51 h f d y^1):=
    (part (q:=q) u a 2 (i:=2) (by decide)).add (part u a 3 (i:=2) (by decide))
  rw [pow_zero,pow_one,mul_one] at e
  exact e
#print axioms out
#print axioms one
#print axioms two
end Layout
end Move51
end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
namespace Move51
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]

def Contact (r b T:K[X]) (mr mb:ℕ) (v:E):Prop:=
  ∃G:K[X],T^2∣G∧φ G*φ r^(2*mr)=φ b^(2*mb)*v

variable {r b T:K[X]} {mr mb:ℕ} {v v':FractionRing K[X]}
omit [CharP K 2] in
theorem Contact.zero:Contact r b T mr mb 0:=
  ⟨0,dvd_zero _,by rw [map_zero,zero_mul,mul_zero]⟩

omit [CharP K 2] in
theorem Contact.add (u:Contact r b T mr mb v) (w:Contact r b T mr mb v'):
    Contact r b T mr mb (v+v'):=by
   obtain ⟨g,gd,ge⟩:=u
   obtain ⟨h,hd,he⟩:=w
   exact ⟨g+h,dvd_add gd hd,by rw [map_add,add_mul,ge,he,mul_add]⟩

omit [CharP K 2] in
theorem Contact.mul (u:Contact r b T mr mb v) (a:K[X]):
    Contact r b T mr mb (φ a*v):=by
   obtain ⟨g,gd,ge⟩:=u
   exact ⟨a*g,dvd_mul_of_dvd_right gd _,by rw [map_mul,mul_assoc,ge,mul_left_comm]⟩

omit [CharP K 2] in
theorem Across.project {p:L→ₗ[K]K} {x:FractionRing L[X]} (a:Across p x v)
    (rn:r≠0) (t:Contact (μ r) (μ b) (μ T) mr mb x):Contact r b T mr mb v:=by
   obtain ⟨g,gd,ge⟩:=t
   have n:φ r≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr rn
   have nz:ψ (μ r) ≠0:=by rw [←liftRat_map];exact (_root_.map_ne_zero _).mpr n
   have s:=a.scale (φ b^(2*mb)/φ r^(2*mr))
   rw [map_div₀,map_pow,map_pow,liftRat_map,liftRat_map,div_mul_eq_mul_div,←ge,
      mul_div_cancel_right₀ _ (pow_ne_zero _ nz)] at s
   refine ⟨shadow p g,shadow_dvd p (by rw [map_pow];exact gd),?_⟩
   rw [s.recover,div_mul_eq_mul_div,div_mul_cancel₀ _ (pow_ne_zero _ n)]

namespace Layout
variable {q:Layout} {i:ℕ}
omit [CharP K 2] in
theorem Bounded.use (p:q.Bounded r b i v) (rn:r≠0)
    (c:Contact r b T (q.M-6*i) (q.M-8*i) v):
    ∃G:K[X],G.natDegree+i*(q.W+3*q.D)≤2*q.L+12*q.D∧T^2∣G ∧
       φ G*φ r^(2*(q.M-6*i))=φ b^(2*(q.M-8*i))*v:=by
   obtain ⟨G,gd,ge⟩:=p
   obtain ⟨H,hd,he⟩:=c
   have n:φ r≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr rn
   have e:G=H:=IsFractionRing.injective _ _ (mul_right_cancel₀ (pow_ne_zero _ n) (ge.trans he.symm))
   exact ⟨G,gd,e.symm ▸ hd,ge⟩

omit [CharP K 2] in
theorem Bounded.vanish (p:q.Bounded r b 0 v) (rn:r≠0) (bn:b≠0) (tn:T≠0)
    (room:2*q.L+12*q.D<2*T.natDegree) (c:Contact r b T q.M q.M v):v=0:=by
   obtain ⟨G,gd,hd,ge⟩:=p.use rn c
   have gn:G=0:=by
     by_contra ng
     have e:=natDegree_le_of_dvd hd ng
     rw [natDegree_pow] at e
     omega
   have n:φ b≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr bn
   rw [gn,map_zero,zero_mul] at ge
   exact (mul_eq_zero.mp ge.symm).resolve_left (pow_ne_zero _ n)

omit [CharP K 2] in
theorem Bounded.pay {A:Type} {f:A→ E} (p:∀a,q.Bounded r b i (f a)) (rn:r≠0) (bn:b≠0)
    (tn:T≠0) {k:ℕ} (room:2*q.L+12*q.D<2*(k+T.natDegree)+i*(q.W+3*q.D))
    (c:∀a,Contact r b T (q.M-6*i) (q.M-8*i) (f a)):paid k f:=by
   let R:=r^(q.M-6*i)
   have nz:R≠0:=pow_ne_zero _ rn
   refine ⟨b^(q.M-8*i),T*R,pow_ne_zero _ bn,mul_ne_zero tn nz,fun a=>?_⟩
   obtain ⟨G,gd,hd,ge⟩:=(p a).use rn (c a)
   refine ⟨G*R^2,?_,?_,?_⟩
   · have h:=natDegree_mul_le (p:=G) (q:=R^2)
     rw [natDegree_pow] at h
     rw [natDegree_mul tn nz]
     omega
   · rw [mul_pow];exact mul_dvd_mul hd dvd_rfl
   · unfold R
     rw [map_mul,map_pow,map_pow,map_pow,←pow_mul,←pow_mul,
          mul_comm (q.M-6*i),mul_comm (q.M-8*i)]
     exact ge
end Layout
end Move51
end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
namespace Move51
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "φ("y")" => eval₂RingHom (algebraMap K[X] E) y
local notation "ψ("y")" => eval₂RingHom (algebraMap L[X] EL) y
local notation "σ" => liftRat K L
variable [CharP L 2]

omit [CharP K 2] [CharP L 2] in
theorem shadowStream (p:L→ₗ[K]K) {n:ℕ} (a:Fin n→ L):
    shadow p (stream a)=stream (fun i=>p (a i)):=by
   apply Polynomial.ext
   intro i
   rw [shadow_coeff,stream,stream,finsetSum_coeff,finsetSum_coeff,map_sum]
   apply Finset.sum_congr rfl
   intro j _
   rw [coeff_C_mul_X_pow,coeff_C_mul_X_pow]
   split <;> simp

namespace Layout
variable (q:Layout) (p:L→ₗ[K]K) (r m:K[X]) (a:q.space L)
variable (y z:FractionRing K[X]) (h f:BiPoly K)
theorem across_pol (j:Fin 4) (k:Fin 2):
    Across p (ψ(σ y) (q.pol (μ r) (μ m) j k a)) (φ(y) (q.pol r m j k (q.projSpace p a))):=by
   simp only [pol,LinearMap.comp_apply,turn,LinearMap.coe_mk,AddHom.coe_mk,
      map_sum,map_mul,map_add,map_pow,evC,evX]
   apply Across.sum
   intro i hi
   have lt:i< q.n j k+1:=Finset.mem_range.mp hi
   let x:Fin (q.n j k+1):=⟨i,lt⟩
   have sl:(q.base j k a).coeff (2*i)=stream (a j k x):=stream_coeff _ x
   have sk:(q.base j k (q.projSpace p a)).coeff (2*i)=stream (fun t=> p (a j k x t)):=stream_coeff _ x
   rw [sl,sk,←shadowStream]
   have b:=((Across.pol p (stream (a j k x))).times ((φ r)^(2*(q.M-6*j.val-2*k.val-i)))).times
      ((y+φ m)^(2*i))
   rw [map_pow,map_pow,map_add,liftRat_map,liftRat_map] at b
   exact b

theorem across_combined (j:Fin 4):
    Across p (ψ(σ y) (q.combined (h.map μ) (f.map μ) (μ r) (μ m) j a))
       (φ(y) (q.combined h f r m j (q.projSpace p a))):=by
   have b:=(q.across_pol p r m a y j 1).scale (φ(y) (R51 h f))
   rw [liftRat_eval,mapR] at b
   have s:=(q.across_pol p r m a y j 0).add b
   simpa only [combined,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_mul] using s

def constraints (q:Layout) (h f:BiPoly K) (r m b T₀ T₁ T₂:K[X]) (y z:E) (a:q.space K):=
  let F:=q.family h f r m
  Contact r b T₀ q.M q.M (F.out y z a) ∧
  Contact r b T₁ (q.M-6) (q.M-8) (F.one y z a) ∧
  Contact r b T₂ (q.M-12) (q.M-16) (F.two y z a)

variable (b T₀ T₁ T₂:K[X])
theorem descent (rn:r≠0)
    (ht:q.constraints (h.map μ) (f.map μ) (μ r) (μ m) (μ b) (μ T₀) (μ T₁) (μ T₂)
       (σ y) (σ z) a):
    q.constraints h f r m b T₀ T₁ T₂ y z (q.projSpace p a):=by
   have e:=q.across_combined p r m a y h f 0
   have c:=q.across_combined p r m a y h f 1
   have v:=q.across_combined p r m a y h f 2
   have t:=q.across_combined p r m a y h f 3
   have a2:=t.times (z^2)
   have b2:=v.times (z^2)
   have a3:=t.times (z^3)
   rw [map_pow] at a2 b2 a3
   exact ⟨(((a3.add b2).add (c.times z)).add e).project rn ht.1,
     (c.add a2).project rn ht.2.1,(v.add (t.times z)).project rn ht.2.2⟩

theorem projSub_ok (rn:r≠0) (U:Submodule L (q.space L))
    (ok:∀a∈U,q.constraints (h.map μ) (f.map μ) (μ r) (μ m) (μ b) (μ T₀) (μ T₁) (μ T₂)
       (σ y) (σ z) a):
    ∀u∈q.projSub U,q.constraints h f r m b T₀ T₁ T₂ y z u:=by
   intro u hu
   induction hu using Submodule.span_induction with
   | mem x hx=>
     obtain ⟨a,ha,p,rfl⟩:=hx
     exact q.descent p r m a y z h f b T₀ T₁ T₂ rn (ok a ha)
   | zero=>
     simp only [constraints,Four.out,Four.one,Four.two,map_zero,zero_mul,add_zero]
     exact ⟨Contact.zero,Contact.zero,Contact.zero⟩
   | add x w _ _ hx hw=>
     unfold constraints at *
     simp only [Four.out,Four.one,Four.two,map_add,add_mul] at *
     refine ⟨?_,?_,?_⟩
     · convert hx.1.add hw.1 using 1;ring
     · convert hx.2.1.add hw.2.1 using 1;ring
     · convert hx.2.2.add hw.2.2 using 1;ring
   | smul a x _ hx=>
     unfold constraints at *
     simp only [Four.out,Four.one,Four.two,map_smul,Move51.mulScalar,map_mul,evC,mul_assoc,←mul_add] at *
     exact ⟨hx.1.mul _,hx.2.1.mul _,hx.2.2.mul _⟩
#print axioms projSub_ok
end Layout
end Move51
end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

section
def row (F:Box K M) (u:M) (y R:E) (i:Fin 4):=
  V(y) (F i 0 u)+V(y) (F i 1 u)*R

def vals (F:Box K M) (u:M) (y R V₀:E):Fin 3→ E:=
  ![row F u y R 0+row F u y R 1*V₀+row F u y R 2*V₀^2+row F u y R 3*V₀^3,
    row F u y R 1+row F u y R 3*V₀^2,row F u y R 2+row F u y R 3*V₀]

omit [FiniteDimensional K M] in
theorem rowSecond (F:Box K M) (u:M) (y R:E) (W:BiPoly K) (i:Fin 4):
    row (second F W) u y (R+V(y) W) i=row F u y R i:=by
  simp only [row,second,Matrix.cons_val_zero,Matrix.cons_val_one,
    LinearMap.add_apply,scale_apply,map_add,map_mul]
  linear_combination (V(y) W*V(y) (F i 1 u))*CharTwo.two_eq_zero (R:=E)

omit [CharP K 2] [FiniteDimensional K M] in
theorem rowFirst (F:Box K M) (u:M) (y R:E) (G:BiPoly K):
    row (first F G) u y R =
      ![row F u y R 0+row F u y R 1*V(y) G+row F u y R 2*V(y) G^2+row F u y R 3*V(y) G^3,
        row F u y R 1+row F u y R 3*V(y) G^2,row F u y R 2+row F u y R 3*V(y) G,row F u y R 3]:=by
  funext i
  fin_cases i <;> simp [first,row,scale_apply] <;> ring

omit [FiniteDimensional K M] in
theorem valsFirst (F:Box K M) (u:M) (y R V₀:E) (G:BiPoly K):
    vals (first F G) u y R (V₀+V(y) G)=vals F u y R V₀:=by
  rw [vals,vals,rowFirst]
  generalize V(y) G=q
  generalize row F u y R 0=A
  generalize row F u y R 1=B
  generalize row F u y R 2=C
  generalize row F u y R 3=D
  funext i
  fin_cases i <;> simp [CharTwo.add_sq]
  · linear_combination (B*q+C*q^2+D*(q^3*2+V₀*q^2*2+q*V₀^2*2))*
      CharTwo.two_eq_zero (R:=E)
  · linear_combination D*q^2*CharTwo.two_eq_zero (R:=E)
  · linear_combination D*q*CharTwo.two_eq_zero (R:=E)

omit [FiniteDimensional K M] in
theorem valsCenter (F:Box K M) (u:M) (y R V₀:E) (G W:BiPoly K):
    vals (center F G W) u y (R+V(y) W) (V₀+V(y) G)=vals F u y R V₀:=by
  rw [center,valsFirst]
  simp only [vals,rowSecond]

end
section
def tilt (F:Box K M) (H R:BiPoly K):Box K M:=
  ![![F 0 0+scale (H*R^2) (F 1 1)+scale (H^2*R^2) (F 2 0)+scale (H^3*R^4) (F 3 1),
      F 0 1+scale H (F 1 0)+scale (H^2*R^2) (F 2 1)+scale (H^3*R^2) (F 3 0)],
    ![F 1 0+scale (H^2*R^2) (F 3 0),F 1 1+scale (H^2*R^2) (F 3 1)],
    ![F 2 0+scale (H*R^2) (F 3 1),F 2 1+scale H (F 3 0)],
    F 3]

omit [FiniteDimensional K M] in
theorem smooth.tilt {F:Box K M} (h:smooth F) (R:BiPoly K) (e:∃W:BiPoly K,A=W^2):
    smooth (Grove.tilt F A R):=by
  obtain ⟨W,rfl⟩:=e
  have v:∃x:BiPoly K,W^2*R^2=x^2:=⟨W*R,by ring⟩
  have z:∃x:BiPoly K,(W^2)^2*R^2=x^2:=⟨W^2*R,by ring⟩
  have m:∃x:BiPoly K,(W^2)^3*R^4=x^2:=⟨W^3*R^2,by ring⟩
  have n:∃x:BiPoly K,(W^2)^3*R^2=x^2:=⟨W^3*R,by ring⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact (((h 0 0).add ((h 1 1).scale v)).add ((h 2 0).scale z)).add ((h 3 1).scale m)
  · exact (((h 0 1).add ((h 1 0).scale ⟨W,rfl⟩)).add ((h 2 1).scale z)).add ((h 3 0).scale n)
  · exact (h 1 0).add ((h 3 0).scale z)
  · exact (h 1 1).add ((h 3 1).scale z)
  · exact (h 2 0).add ((h 3 1).scale v)
  · exact (h 2 1).add ((h 3 0).scale ⟨W,rfl⟩)
  · exact h 3 0
  exact h 3 1

omit [CharP K 2] [FiniteDimensional K M] in
theorem rowTilt (F:Box K M) (H R:BiPoly K) (u:M) (y:E):
    row (tilt F H R) u y (V(y) R)=row (first F (H*R)) u y (V(y) R):=by
  funext i
  fin_cases i <;> simp [tilt,row,first,scale_apply] <;> ring

omit [FiniteDimensional K M] in
theorem valsTilt (F:Box K M) (H R:BiPoly K) (u:M) (y w:E):
    vals (tilt F H R) u y (V(y) R) (w+V(y) (H*R))=vals F u y (V(y) R) w:=by
  rw [←valsFirst F u y (V(y) R) w (H*R),vals,vals,rowTilt]

end
end Grove
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

namespace high
variable {u v:FractionRing K[X]} {i j k:ℕ}
omit [CharP K 2] in
theorem ev (h:high 0 u) (A:BiPoly K):high 0 (V(u) A):=by
  induction A using Polynomial.induction_on with
  | C a=> rw [evC];exact basic _
  | add p q x y=> rw [map_add];exact x.add y
  | monomial n a _=>
    rw [map_mul,map_pow,evX,evC]
    exact ((basic a).mul (h.pow _)).down (Nat.zero_le _)

omit [CharP K 2] in
theorem split (h:high k u): ∃z:E,high 0 z∧u=φ (X^k)*z:=by
  obtain ⟨a,b,bn,x⟩:=h
  have b0:b≠0:=by intro z;rw [z,eval_zero] at bn;contradiction
  have nb:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] E)).mpr b0
  refine ⟨φ a/φ b,⟨a,b,bn,by rw [pow_zero,one_mul,mul_div_cancel₀ _ nb]⟩,?_⟩
  apply mul_left_cancel₀ nb
  rw [x,map_mul _ (X^k),mul_left_comm,mul_div_cancel₀ _ nb]

omit [CharP K 2] in
theorem chartEq (P:K[X]) (k:ℕ) (u z:E) (t:u-φ P=φ (X^k)*z) (A:BiPoly K):
    V(z) (chart P k A)=V(u) A:=by
    rw [chartApply]
    induction A using Polynomial.induction_on with
    | C a=>rw [C_comp,evC,evC]
    | add a b x y=>rw [add_comp,map_add,x,y,map_add]
    | monomial n a _=>
      have eq:V(z) (C P+C (X^k)*X)=u:=by rw [map_add,map_mul,evC,evC,evX,←t,add_sub_cancel]
      rw [mul_comp,pow_comp,C_comp,X_comp,map_mul,map_mul,evC,evC,map_pow (V(z)),
        map_pow (V(u)),evX,eq]

omit [CharP K 2] in
theorem chartOrder {P:K[X]} (f:order P k i A) (h:high k (u-φ P)):
    high i (V(u) A):=by
  obtain ⟨z,zh,t⟩:=h.split
  rw [←chartEq P k u z t A]
  rw [order] at f
  rcases f with ⟨B,hB⟩
  rw [hB,map_mul,evC]
  have v:high (i+0) (φ (X^i)*V(z) B):=(axis (K:=K) i).mul (zh.ev B)
  rw [Nat.add_zero] at v
  exact v
end high

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

variable {F:Box K M} {P:K[X]} {u:M} {k m t r:ℕ}
variable {y U V₀:FractionRing K[X]}

omit [CharP K 2] [FiniteDimensional K M] in
theorem target.row (a:target F P k m t r u)
    (hy:high k (y-φ P)) (hr:high (2*r) U) (i:Fin 4):
    high (2*(m-i.val*t)) (Grove.row F u y U i):=by
  have x:=high.chartOrder (a i 0) hy
  have z:=(high.chartOrder (a i 1) hy).mul hr
  rw [Grove.row]
  simp only [need,Fin.val_zero,Fin.val_one,zero_mul,one_mul] at x z
  exact (x.down (by omega)).add (z.down (by omega))

omit [CharP K 2] [FiniteDimensional K M] in
theorem target.done (a:target F P k m t r u)
    (hy:high k (y-φ P)) (hr:high (2*r) U) (ht:high (2*t) V₀):
    ∀j:Fin 3,high (2*(m-j.val*t)) (vals F u y U V₀ j):=by
  have x0:=a.row hy hr 0
  have x1:=a.row hy hr 1
  have x2:=a.row hy hr 2
  have x3:=a.row hy hr 3
  norm_num at x0 x1 x2 x3
  intro j
  fin_cases j
  · simp only [vals,Fin.zero_eta,Matrix.cons_val_zero,zero_mul,Nat.sub_zero]
    exact ((x0.add ((x1.mul ht).down (by omega))).add
      ((x2.mul (ht.pow 2)).down (by omega))).add ((x3.mul (ht.pow 3)).down (by omega))
  · norm_num [vals]
    exact x1.add ((x3.mul (ht.pow 2)).down (by omega))
  · norm_num [vals]
    exact x2.add ((x3.mul ht).down (by omega))

omit [FiniteDimensional K M] in
theorem Stamp.finish (p:Stamp K) (a:p.wants F u)
    (hy:high p.depth (y-φ p.P)) (hr:high (2*p.r) (U+V(y) p.W))
    (ht:high (2*p.t) (V₀+V(y) p.G)):
    ∀j:Fin 3,high (2*(p.mass-j.val*p.t)) (vals F u y U V₀ j):=by
  intro j
  rw [←valsCenter F u y U V₀ p.G p.W]
  exact target.done a hy hr ht j

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end

namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51
open Polynomial B6401ContactKerD FifthJet Jet51
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("y")" => eval₂RingHom φ y

theorem Contact.combineFactors {r b T t : K[X]} {v : E} {mr mb : ℕ}
    (u : Contact r b T mr mb v) (w : Contact r b t mr mb v)
    (rn : r ≠ 0) (cp : IsCoprime T t) : Contact r b (T*t) mr mb v := by
  obtain ⟨G,gd,ge⟩ := u
  obtain ⟨H,hd,he⟩ := w
  have kn : φ r ≠ 0 := (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr rn
  have eq : G = H := IsFractionRing.injective _ _ (mul_right_cancel₀ (pow_ne_zero _ kn) (ge.trans he.symm))
  refine ⟨G,?_,ge⟩
  rw [mul_pow]
  exact cp.pow_left.pow_right.mul_dvd gd (eq.symm ▸ hd)

namespace Layout
variable (q : Layout)

def poleOrder (v : ℕ) (j : Fin 4) (k : Fin 2) (l : ℕ) : ℕ :=
  v - (q.M-l-3*k.val-8*j.val)

def poleBudget (v : ℕ) : ℕ :=
  ∑ j, ∑ k, ∑ l : Fin (q.n j k+1), q.poleOrder v j k l.val

def poleColumns (t : K[X]) (v : ℕ) (u : q.space K) : Prop :=
  ∀ j k (l : Fin (q.n j k+1)), t^(2*q.poleOrder v j k l.val) ∣ (q.base j k u).coeff (2*l.val)

theorem reservePole (t : K[X]) (mt : t.Monic) (v : ℕ) :
    Grove.Budget K (q.poleBudget v*t.natDegree) (q.poleColumns t v) := by
  classical
  have single (j : Fin 4) (k : Fin 2) (l : Fin (q.n j k+1)) :
      Grove.Budget K (q.poleOrder v j k l.val*t.natDegree)
        (fun u : q.space K => t^(2*q.poleOrder v j k l.val) ∣ (q.base j k u).coeff (2*l.val)) := by
    let a := q.poleOrder v j k l.val
    let P : q.space K →ₗ[K] K[X] := ((lcoeff K[X] (2*l.val)).restrictScalars K).comp (q.base j k)
    let test (i : Fin (a*t.natDegree)) := (lcoeff K (2*i.val)).comp ((modByMonicHom (t^(2*a))).comp P)
    have b := Grove.Budget.tests (Fin (a*t.natDegree)) test
    rw [Fintype.card_fin] at b
    apply b.map
    intro u hu
    have flat : (P u).derivative = 0 := by
      change ((q.base j k u).coeff (2*l.val)).derivative=0
      rw [show (q.base j k u).coeff (2*l.val)=stream (u j k l) from stream_coeff _ l,stream_flat]
    have sp : Pole48.Fixed.span X (P u)=P u := by simp [Pole48.Fixed.span,flat]
    have div := Pole48.Fixed.slice_cancel X (P u) t 0 a derivative_X (by simp) mt
    rw [sp] at div
    apply div
    simp only [Nat.sub_zero,Nat.zero_mul,Nat.zero_add]
    exact hu
  have atK (j : Fin 4) (k : Fin 2) :=
    Grove.Budget.all (s:=Finset.univ) (fun (l : Fin (q.n j k+1)) _ => single j k l)
  have atJ (j : Fin 4) := Grove.Budget.all (s:=Finset.univ) (fun (k : Fin 2) _ => atK j k)
  have all := Grove.Budget.all (s:=Finset.univ) (fun (j : Fin 4) _ => atJ j)
  simp only [poleBudget,Finset.sum_mul]
  apply all.map
  intro u h j k l
  exact h j (Finset.mem_univ _) k (Finset.mem_univ _) l (Finset.mem_univ _)

theorem reservePoleOfNe (t : K[X]) (tn : t ≠ 0) (v : ℕ) :
    Grove.Budget K (q.poleBudget v*t.natDegree) (q.poleColumns t v) := by
  have p:=q.reservePole (normalize t) (monic_normalize tn) v
  rw [natDegree_normalize] at p
  apply p.map
  intro u col j k l
  exact (pow_dvd_pow_of_dvd (normalize_associated t).symm.dvd _).trans (col j k l)

variable {q} {d : Hasse (FractionRing K[X])} {h f : BiPoly K} {r m b t : K[X]} {y : FractionRing K[X]} {v : ℕ}
variable (u : Travel51 d h f r m b y q.D q.ws q.R q.W) (tb : t ∣ b)
variable (a : q.space K) (cols : q.poleColumns t v a)

include u tb cols in
theorem poleMono (j : Fin 4) (k : Fin 2) {i : ℕ} (hi : i ≤ j.val) :
    Contact r b (t^v) (q.M-6*i) (q.M-8*i)
      (V(y) (q.pol r m j k a)*V(y) (R51 h f)^k.val*(value51 h f d y)^(j.val-i)) := by
  have ii : i ≤ 3 := by have := j.isLt; omega
  obtain ⟨G,gd,_,ge⟩ := u.clearWithFactor (q.n j k) q.M j.val k.val q.L i (q.base j k a) hi
      ((Nat.mul_le_mul_right _ ii).trans q.room) (q.base_price j k a) t v tb
      (fun l hl => cols j k ⟨l,Nat.lt_succ_of_le hl⟩)
  refine ⟨G,?_,?_⟩
  · simpa only [←pow_mul,Nat.mul_comm v 2] using gd
  · simpa only [pol,LinearMap.comp_apply,mul_assoc] using ge

include u tb cols in
theorem polePart (j : Fin 4) {i : ℕ} (hi : i ≤ j.val) :
    Contact r b (t^v) (q.M-6*i) (q.M-8*i)
      (V(y) (q.combined h f r m j a)*(value51 h f d y)^(j.val-i)) := by
  have e := (poleMono u tb a cols j 0 hi).add (poleMono u tb a cols j 1 hi)
  change Contact _ _ _ _ _ (V(y) (q.pol r m j 0 a+R51 h f*q.pol r m j 1 a)*(value51 h f d y)^(j.val-i))
  rw [map_add,map_mul,add_mul,mul_comm (V(y) (R51 h f))]
  simpa only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] using e

include u tb cols in
theorem poleConstraints :
    q.constraints h f r m b (t^v) (t^v) (t^v) y (value51 h f d y) a := by
  have out (j : Fin 4) := polePart u tb a cols j (Nat.zero_le _)
  have all : Contact r b (t^v) q.M q.M (V(y) (q.combined h f r m 3 a)*value51 h f d y^3+
      V(y) (q.combined h f r m 2 a)*value51 h f d y^2+
      V(y) (q.combined h f r m 1 a)*value51 h f d y^1+
      V(y) (q.combined h f r m 0 a)*value51 h f d y^0) :=
    (((out 3).add (out 2)).add (out 1)).add (out 0)
  rw [pow_one,pow_zero,mul_one] at all
  have one : Contact r b (t^v) (q.M-6) (q.M-8) (V(y) (q.combined h f r m 1 a)*value51 h f d y^0+
      V(y) (q.combined h f r m 3 a)*value51 h f d y^2) :=
    (polePart u tb a cols 1 (i:=1) (by decide)).add (polePart u tb a cols 3 (i:=1) (by decide))
  rw [pow_zero,mul_one] at one
  have two : Contact r b (t^v) (q.M-12) (q.M-16) (V(y) (q.combined h f r m 2 a)*value51 h f d y^0+
      V(y) (q.combined h f r m 3 a)*value51 h f d y^1) :=
    (polePart u tb a cols 2 (i:=2) (by decide)).add (polePart u tb a cols 3 (i:=2) (by decide))
  rw [pow_zero,pow_one,mul_one] at two
  exact ⟨all, one, two⟩

end Layout
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51
