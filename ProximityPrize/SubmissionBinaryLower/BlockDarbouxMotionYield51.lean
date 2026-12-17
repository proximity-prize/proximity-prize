import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionLayout51
import ProximityPrize.SubmissionBinaryLower.PrefixBranch6407
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxOrdersValue51
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.Polynomial.Lifts
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxTiltPeak51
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
local notation (priority := high) "X" => Polynomial.X
namespace Grove
variable (x:K)
section

def shifted (x:K):K[X]→+*K[X]:=(taylorAlgHom x).toRingHom

def move (x:K):FractionRing K[X]→+*FractionRing K[X]:=
  IsFractionRing.lift (g:=(φ).comp (shifted x)) (by
     intro a b h;exact (taylorEquiv x).injective ((IsFractionRing.injective K[X] E) h))

omit [CharP K 2] in
theorem move_map (a:K[X]):move x (φ a)=φ (taylor x a):=by
    unfold move
    exact IsFractionRing.lift_algebraMap (K:=FractionRing K[X]) (g:=(φ).comp (shifted x))
      (by intro a b h;exact (taylorEquiv x).injective ((IsFractionRing.injective K[X] E) h)) a

omit [CharP K 2] in
theorem hasse_taylor (A:K[X]) (k:ℕ):hasseDeriv k (taylor x A)=taylor x (hasseDeriv k A):=by
  apply Polynomial.ext
  intro i
  rw [hasseDeriv_coeff,taylor_coeff,taylor_coeff,
    ←LinearMap.comp_apply,hasseDeriv_comp,LinearMap.smul_apply,Nat.choose_symm_add,
    nsmul_eq_mul,eval_mul,eval_natCast]
include N in
theorem move_d12 (y:E):
    move x (d.d1 y)=d.d1 (move x y) ∧
    move x (d.d2 y)=d.d2 (move x y):=by
  obtain ⟨a,b,bn,e⟩:=IsFractionRing.div_surjective K[X] y
  have n:φ b≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr
       (nonZeroDivisors.ne_zero bn)
  have e1:φ b*y=φ a:=by rw [←e,mul_div_cancel₀ _ n]
  have e2:φ (taylor x b)*move x y=φ (taylor x a):=by
    rw [←move_map,←move_map,←map_mul,e1]
  have n':φ (taylor x b)≠0:=by rw [←move_map];exact (_root_.map_ne_zero _).mpr n
  have h1:=congrArg (move x) (congrArg d.d1 e1)
  have h2:=congrArg d.d1 e2
  rw [d.m1,N.map1,N.map1,map_add,map_mul,map_mul,move_map,move_map,move_map] at h1
  rw [d.m1,N.map1,N.map1] at h2
  simp only [hasse_taylor] at h2
  have s:=mul_left_cancel₀ n' (add_right_cancel (h1.trans h2.symm))
  refine ⟨s,?_⟩
  have h3:=congrArg (move x) (congrArg d.d2 e1)
  have h4:=congrArg d.d2 e2
  rw [d.m2,N.map2,N.map1,N.map2] at h3
  simp only [map_add,map_mul,move_map,s] at h3
  rw [d.m2,N.map2,N.map1,N.map2] at h4
  simp only [hasse_taylor] at h4
  exact mul_left_cancel₀ n' (add_right_cancel (add_right_cancel (h3.trans h4.symm)))

theorem high_power {g:K[X]} {n:ℕ} (h:high n (move x (φ g))):
     (X-C x)^n∣g:=by
   rw [move_map] at h
   obtain ⟨a,b,bn,e⟩:=h
   rw [←map_mul] at e
   have e':b*taylor x g=X^n*a:=IsFractionRing.injective _ _ e
   have c:IsCoprime X b:=irreducible_X.coprime_iff_not_dvd.mpr (by rw [X_dvd_iff,coeff_zero_eq_eval_zero];exact bn)
   exact (B6407Prefix.taylor_power_dvd _ _ _).mp (c.pow_left.dvd_of_dvd_mul_left ⟨a,e'⟩)

theorem high_dvd [IsAlgClosed K] {T g:K[X]} (tn:T≠0)
    (h:∀x:K,T.eval x=0→ high (2*rootMultiplicity x T) (move x (φ g))):
    T^2∣g:=by
   by_cases gn:g=0
   · exact gn.symm ▸ (dvd_zero _)
   apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (pow_ne_zero _ tn)
   apply Multiset.le_iff_count.mpr
   intro a
   rw [count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero tn tn)]
   by_cases z:T.eval a=0
   · rw [←two_mul,le_rootMultiplicity_iff gn];exact high_power _ (h a z)
   · rw [rootMultiplicity_eq_zero z];simp

open Move51
theorem contact_of_high [IsAlgClosed K] {r b T G:K[X]} {mr mb:ℕ} {v:FractionRing K[X]}
    (tn:T≠0) (cop:IsCoprime T r)
    (eq:φ G*φ r^(2*mr)=φ b^(2*mb)*v)
    (hh:∀x:K,T.eval x=0→ high (2*rootMultiplicity x T) (move x v)):
    Contact r b T mr mb v:=by
   refine ⟨G,?_,eq⟩
   apply (show IsCoprime (T^2) (r^(2*mr)) from cop.pow).dvd_of_dvd_mul_right
   apply high_dvd tn
   intro x hx
   rw [map_mul,map_pow,eq,map_mul,←map_pow,move_map]
   simpa only [zero_add] using (high.basic (taylor x (b^(2*mb)))).mul (hh x hx)

#print axioms contact_of_high
#print axioms move_d12
end
section
local notation "V("y")" => eval₂RingHom φ y
local notation "χ" => shifted x

omit [CharP K 2] in
theorem move_eval (y:E) (A:BiPoly K):
    move x (V(y) A)=V(move x y) (A.map χ):=by
   induction A using Polynomial.induction_on' with
   | add a b ha hb=> rw [map_add,map_add,ha,hb,Polynomial.map_add,map_add]
   | monomial n a=>
      rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,evC,evX,map_mul,map_pow,move_map,
          Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,evC,evX]
      rfl

omit [CharP K 2] in
theorem moveDx (A:BiPoly K):(dXBi A).map χ=dXBi (A.map χ):=by
   apply Polynomial.ext
   intro i
   rw [coeff_map,coeff_dXBi,coeff_dXBi,coeff_map]
   exact (taylor_derivative _ _).symm.symm

omit [CharP K 2] in
theorem moveHxx (A:BiPoly K):(Hxx51 A).map χ=Hxx51 (A.map χ):=by
   apply Polynomial.ext
   intro i
   rw [coeff_map,coeff_Hxx51,coeff_Hxx51,coeff_map]
   exact (hasse_taylor x _ _).symm

def mShift (h f:BiPoly K):=f+X*dXBi h
def vShift (h f A:BiPoly K):=J51 h f A+(dXBi h)^2*A

omit [CharP K 2] in
theorem moveR_poly (h f:BiPoly K):
    (R51 h f).map χ =
    R51 (h.map χ) (f.map χ)+C (C x)*mShift (h.map χ) (f.map χ):=by
   have e:χ X=X+C x:=taylor_X _
   simp only [R51,mShift,Polynomial.map_mul,Polynomial.map_add,map_C,map_X,e,map_add,moveDx]
   ring

theorem moveS_poly (h f:BiPoly K):
    (S51 h f).map χ =
    S51 (h.map χ) (f.map χ)+vShift (h.map χ) (f.map χ)
       (C (C x)*mShift (h.map χ) (f.map χ)):=by
  have a:(S51 h f).map χ=vShift (h.map χ) (f.map χ) ((R51 h f).map χ):=by
    simp only [S51,vShift,J51,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
        moveDx,moveHxx,←derivative_map,←hasseDeriv_map]
  rw [a,moveR_poly]
  simp only [vShift,S51,jadd,mul_add];ring

theorem moveR (h f:BiPoly K) (y:E):
    move x (V(y) (R51 h f))=V(move x y) (R51 (h.map χ) (f.map χ))+
      V(move x y) (C (C x)*mShift (h.map χ) (f.map χ)):=by
   rw [move_eval,moveR_poly,map_add]

include N in
theorem moveValue (h f:BiPoly K) (y:E):
    move x (value51 h f d y)=value51 (h.map χ) (f.map χ) d (move x y)+
      V(move x y) (vShift (h.map χ) (f.map χ)
       (C (C x)*mShift (h.map χ) (f.map χ))):=by
   simp only [value51,«Z»,map_add,map_mul,map_pow,(move_d12 N x y).2,move_eval,moveS_poly,add_assoc]

theorem movePlane {h f:BiPoly K} (p:Plane51 h f):Plane51 (h.map χ) (f.map χ):=by
   constructor
   · rw [derivative_map,p.hy,Polynomial.map_zero]
   · rw [←moveDx,p.fx,Polynomial.map_zero]
   · rw [derivative_map,p.fy,moveDx]

theorem m_clean {h f:BiPoly K} (p:Plane51 h f):
   dXBi (C (C x)*mShift h f)=0∧(C (C x)*mShift h f).derivative=0:=by
   have q:(dXBi h).derivative=0:=by rw [←dxy,p.hy,dxzero]
   simp only [mShift,dXBi_mul,dXBi_add,dxC,dxX,p.fx,dx2,derivative_mul,derivative_add,
      derivative_C,p.fy,derivative_X,q,map_zero,mul_zero,zero_mul,add_zero,zero_add,one_mul,
      CharTwo.add_self_eq_zero,and_self]

theorem v_clean {A:BiPoly K} (h f:BiPoly K) (hp:dXBi A=0∧A.derivative=0):
    dXBi (vShift h f A)=0∧(vShift h f A).derivative=0:=by
  simp only [vShift,J51,hp.2,dxzero,mul_zero,add_zero]
  simp only [dXBi_add,derivative_add,dXBi_mul,derivative_mul,sqdx,sqdy,xx_dx,xx_dy,yy_dx,hcomm,
     hp.1,hp.2,xx_zero,map_zero,zero_mul,mul_zero,add_zero,and_self]
#print axioms moveR
#print axioms moveValue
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
local notation (priority := high) "X" => Polynomial.X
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
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {h f:BiPoly K} {r b m:K[X]} {y:FractionRing K[X]} {D ws R W:ℕ}
include N NL in
theorem Travel51.extend51 (u:Travel51 d h f r m b y D ws R W):
    Nonempty (Travel51 dL (h.map μ) (f.map μ) (μ r) (μ m) (μ b) (σ y) D ws R W):=by
   refine ⟨⟨μ u.a,μ u.e,μ u.g,natDegree_map_le.trans u.bd,natDegree_map_le.trans u.ad,
       natDegree_map_le.trans u.ed,natDegree_map_le.trans u.gd,?_,?_,?_⟩⟩
   · simpa only [map_mul,map_add,liftRat_map] using congrArg (σ) u.ae
   · simpa only [map_mul,map_pow,liftRat_map,liftRat_eval,mapR] using congrArg (σ) u.er
   · simpa only [map_mul,map_pow,liftRat_map,liftRat_value N NL] using congrArg (σ) u.gw

open Grove
namespace Layout

def highAt (T:K[X]) (v:E):= ∀x:K,T.eval x=0→ high (2*rootMultiplicity x T) (move x v)

def impact (q:Layout) (h f:BiPoly K) (r m T₀ T₁ T₂:K[X]) (y z:E) (a:q.space K):=
  let F:=q.family h f r m
  highAt T₀ (F.out y z a)∧highAt T₁ (F.one y z a)∧highAt T₂ (F.two y z a)

variable {q:Layout} {T₀ T₁ T₂:K[X]}

theorem constrain [IsAlgClosed K] (tt:Travel51 d h f r m b y q.D q.ws q.R q.W)
    (n₀:T₀≠0) (n₁:T₁≠0) (n₂:T₂≠0)
    (c₀:IsCoprime T₀ r) (c₁:IsCoprime T₁ r) (c₂:IsCoprime T₂ r) (a:q.space K)
    (hig:q.impact h f r m T₀ T₁ T₂ y (value51 h f d y) a):
    q.constraints h f r m b T₀ T₁ T₂ y (value51 h f d y) a:=by
   obtain ⟨G,_,eg⟩:=q.out tt a
   obtain ⟨J,_,ej⟩:=q.one tt a
   obtain ⟨S,_,es⟩:=q.two tt a
   exact ⟨contact_of_high n₀ c₀ eg hig.1,contact_of_high n₁ c₁ ej hig.2.1,contact_of_high n₂ c₂ es hig.2.2⟩

theorem clip {k j:ℕ} (tt:Travel51 d h f r m b y q.D q.ws q.R q.W)
    (rn:r≠0) (bn:b≠0)
    (n₀:T₀≠0) (n₁:T₁≠0) (n₂:T₂≠0)
    (p₀:2*q.L+12*q.D<2*T₀.natDegree)
    (p₁:2*q.L+12*q.D<2*(k+T₁.natDegree)+q.W+3*q.D)
    (p₂:2*q.L+12*q.D<2*(j+T₂.natDegree)+2*(q.W+3*q.D))
    (U:Submodule K (q.space K))
    (ok:∀a∈U,q.constraints h f r m b T₀ T₁ T₂ y (value51 h f d y) a):
    let F:=q.family h f r m
    let z:=value51 h f d y
    (∀a:U,F.out y z a.val=0)∧paid k (fun a:U=>F.one y z a.val) ∧
        paid j (fun a:U=>F.two y z a.val):=by
   exact ⟨fun a=>(q.out tt a.val).vanish rn bn n₀ p₀ (ok _ a.property).1,
      Bounded.pay (fun a:U=>q.one tt a.val) rn bn n₁ (by omega) (fun a=>(ok _ a.property).2.1),
      Bounded.pay (fun a:U=>q.two tt a.val) rn bn n₂ p₂ (fun a=>(ok _ a.property).2.2)⟩

include N NL in
theorem clip_over [IsAlgClosed L] {k j:ℕ} (tt:Travel51 d h f r m b y q.D q.ws q.R q.W)
    (rn:r≠0) (bn:b≠0)
    (n₀:T₀≠0) (n₁:T₁≠0) (n₂:T₂≠0)
    (c₀:IsCoprime T₀ r) (c₁:IsCoprime T₁ r) (c₂:IsCoprime T₂ r)
    (p₀:2*q.L+12*q.D<2*T₀.natDegree)
    (p₁:2*q.L+12*q.D<2*(k+T₁.natDegree)+q.W+3*q.D)
    (p₂:2*q.L+12*q.D<2*(j+T₂.natDegree)+2*(q.W+3*q.D))
    (U:Submodule L (q.space L))
    (ok:∀a∈U,q.impact (h.map μ) (f.map μ) (μ r) (μ m) (μ T₀) (μ T₁) (μ T₂)
       (σ y) (value51 (h.map μ) (f.map μ) dL (σ y)) a):
    let F:=q.family h f r m
    let z:=value51 h f d y
    let V:=q.projSub (K:=K) U
    (∀a:V,F.out y z a.val=0)∧paid k (fun a:V=>F.one y z a.val) ∧
        paid j (fun a:V=>F.two y z a.val):=by
   apply clip tt rn bn n₀ n₁ n₂ p₀ p₁ p₂
   apply projSub_ok _ _ _ _ _ _ _ _ _ _ _ rn U
   obtain ⟨tl⟩:=tt.extend51 N NL
   intro a ha
   rw [liftRat_value N NL]
   exact constrain tl (Polynomial.map_ne_zero n₀) (Polynomial.map_ne_zero n₁)
       (Polynomial.map_ne_zero n₂) (c₀.map μ) (c₁.map μ) (c₂.map μ) a (ok a ha)
#print axioms clip_over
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
local notation (priority := high) "X" => Polynomial.X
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
theorem liftFixed [IsGalois K L] (P:L[X])
    (fixed:∀s:L≃ₐ[K]L,P.map s.toRingEquiv.toRingHom=P):
    ∃A:K[X],A.map ι=P:=by
   apply (lifts_iff_set_range P).mp
   apply (lifts_iff_coeff_lifts P).mpr
   intro i
   apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
   intro s
   have e:=congrArg (fun q:L[X]=>q.coeff i) (fixed s)
   rw [coeff_map] at e
   exact e

def makeLoc (V:Finset L) (w:L→ℕ):L[X]:= ∏x∈V,(X-C x)^w x

omit [CharP L 2] in
theorem loc_nonzero (V:Finset L) (w:L→ℕ):makeLoc V w≠0:=
  Finset.prod_ne_zero_iff.mpr (fun x _=> pow_ne_zero _ (X_sub_C_ne_zero x))

omit [CharP L 2] in
theorem loc_deg (V:Finset L) (w:L→ℕ):
    (makeLoc V w).natDegree=∑x∈V,w x:=by
   rw [makeLoc,natDegree_prod V (fun x=>(X-C x)^w x) (fun x _=>pow_ne_zero _ (X_sub_C_ne_zero x))]
   simp only [natDegree_pow,natDegree_X_sub_C,mul_one]

omit [CharP L 2] in
theorem loc_order (V:Finset L) (w:L→ℕ) (x:L):
    rootMultiplicity x (makeLoc V w)=if x∈V then w x else 0:=by
   induction V using Finset.induction_on with
   | empty=>simp [makeLoc]
   | @insert a V ha ih=>
     have eq:makeLoc (insert a V) w=(X-C a)^w a*makeLoc V w:=Finset.prod_insert ha
     rw [eq,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) (loc_nonzero V w)),ih]
     by_cases ne:x=a
     · subst a
       simp [ha,rootMultiplicity_X_sub_C_pow]
     · have z:¬IsRoot ((X-C a)^w a) x:=by
         rw [IsRoot,eval_pow,eval_sub,eval_X,eval_C];exact pow_ne_zero _ (sub_ne_zero.mpr ne)
       rw [rootMultiplicity_eq_zero z,zero_add];simp [ne]

omit [CharP K 2] [CharP L 2] in
theorem loc_fixed (V:Finset L) (w:L→ℕ)
    (inv:∀s:L≃ₐ[K]L,∀x∈V,s x∈V∧w (s x)=w x)
    (s:L≃ₐ[K]L):
    (makeLoc V w).map s.toRingEquiv.toRingHom=makeLoc V w:=by
   unfold makeLoc
   rw [Polynomial.map_prod]
   apply Finset.prod_bij (fun i _=>s i)
   · exact fun i hi=>(inv s i hi).1
   · exact fun _ _ _ _ h=>s.injective h
   · intro x hx
     exact ⟨s.symm x,(inv s.symm x hx).1,s.apply_symm_apply x⟩
   · intro x hx
     rw [(inv s x hx).2,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
     rfl

omit [CharP K 2] [CharP L 2] in
theorem locator [IsGalois K L] (V:Finset L) (w:L→ℕ)
    (inv:∀s:L≃ₐ[K]L,∀x∈V,s x∈V∧w (s x)=w x):
    ∃A:K[X],A≠0∧A.natDegree=∑x∈V,w x ∧
       ∀x:L,rootMultiplicity x (A.map ι)=if x∈V then w x else 0:=by
   obtain ⟨A,eq⟩:=liftFixed (makeLoc V w) (loc_fixed V w inv)
   refine ⟨A,?_,?_,by rw [eq];exact loc_order V w⟩
   · intro z;rw [z,Polynomial.map_zero] at eq
     exact loc_nonzero V w eq.symm
   · rw [←natDegree_map_eq_of_injective (ι).injective,eq,loc_deg]

open Grove
theorem toll [IsGalois K L] [IsAlgClosed L] (r:K[X]) (V:Finset L) (w:L→ℕ)
    (inv:∀s:L≃ₐ[K]L,∀x∈V,s x∈V∧w (s x)=w x)
    (unit:∀x∈V,(μ r).eval x≠0):
    ∃A:K[X],A≠0∧IsCoprime A r∧A.natDegree=∑x∈V,w x ∧
       ∀z:EL,(∀x∈V,high (2*w x) (move x z))→ Layout.highAt (μ A) z:=by
   obtain ⟨A,an,ad,am⟩:=locator V w inv
   have sub (x:L) (e:(μ A).eval x=0):x∈V:=by
      have h:0< rootMultiplicity x (A.map ι):=(rootMultiplicity_pos (Polynomial.map_ne_zero an)).mpr e
      rw [am] at h
      by_contra no
      rw [if_neg no] at h
      exact (lt_irrefl _ h)
   refine ⟨A,an,?_,ad,?_⟩
   · rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L]
     simp only [aeval_def,eval₂_eq_eval_map]
     intro x
     exact or_iff_not_imp_left.mpr fun h=>unit x (sub x (not_not.mp h))
   · intro z hz x hx
     have ok:=sub x hx
     rw [coe_mapRingHom,am,if_pos ok]
     exact hz x ok
#print axioms toll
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
local notation (priority := high) "X" => Polynomial.X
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

open Grove
structure Bill (K L:Type) [Field K] [Field L] [Algebra K L] where
  sites:Finset L
  mass:L→ℕ
  rate:L→ℕ
  invariant: ∀s:L≃ₐ[K]L,∀x∈sites,s x∈sites∧mass (s x)=mass x∧rate (s x)=rate x

namespace Bill
variable (b:Bill K L)

def scale (i:ℕ) (x:L):=b.mass x - i*b.rate x

def funded (r:K[X]) (S T:ℕ):=
  (∀x∈b.sites,(μ r).eval x≠0)∧S≤∑x∈b.sites,b.mass x ∧
  ∑x∈b.sites,b.rate x≤ T

def enforces (i:ℕ) (z:EL):=
  ∀x∈b.sites,high (2*(b.scale i x)) (move x z)

theorem realize [IsGalois K L] [IsAlgClosed L] {r:K[X]} {S T:ℕ}
    (fee:b.funded r S T) (i:ℕ):
    ∃A:K[X],A≠0∧IsCoprime A r∧S-i*T≤ A.natDegree ∧
       ∀z:EL,b.enforces i z→ Layout.highAt (μ A) z:=by
   have inv: ∀s:L≃ₐ[K]L,∀x∈b.sites,s x∈b.sites∧b.scale i (s x)=b.scale i x:=by
      intro s x hx
      obtain ⟨o,m,d⟩:=b.invariant s x hx
      exact ⟨o,by simp only [scale,m,d]⟩
   obtain ⟨A,an,ac,ad,atop⟩:=toll r b.sites _ inv fee.1
   refine ⟨A,an,ac,?_,atop⟩
   rw [ad,Nat.sub_le_iff_le_add]
   apply fee.2.1.trans
   refine le_trans ?_ (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ fee.2.2))
   rw [Finset.mul_sum,←Finset.sum_add_distrib]
   apply Finset.sum_le_sum
   intro x _
   unfold scale
   omega

variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)

def localOrders {q:Layout} (F:Four L (q.space L)) (U:Submodule L (q.space L)) (y z:EL):=
   ∀a∈U,b.enforces 0 (F.out y z a)∧b.enforces 1 (F.one y z a)∧b.enforces 2 (F.two y z a)

include N NL in
theorem pay [IsGalois K L] [IsAlgClosed L] {q:Layout} {h f:BiPoly K} {r m B:K[X]}
    {y:E} {k j S T:ℕ} (tt:Travel51 d h f r m B y q.D q.ws q.R q.W)
    (rn:r≠0) (bn:B≠0) (fee:b.funded r S T)
    (p₀:2*q.L+12*q.D<2*S)
    (p₁:2*q.L+12*q.D<2*(k+(S-T))+q.W+3*q.D)
    (p₂:2*q.L+12*q.D<2*(j+(S-2*T))+2*(q.W+3*q.D))
    (U:Submodule L (q.space L))
    (ok:b.localOrders (q.family (h.map μ) (f.map μ) (μ r) (μ m)) U (σ y)
       (value51 (h.map μ) (f.map μ) dL (σ y))):
    let F:=q.family h f r m
    let z:=value51 h f d y
    let V:=q.projSub (K:=K) U
    (∀a:V,F.out y z a.val=0)∧paid k (fun a:V=>F.one y z a.val) ∧
        paid j (fun a:V=>F.two y z a.val):=by
   obtain ⟨A,an,ac,ad,av⟩:=b.realize fee 0
   obtain ⟨B',bn',bc,bd,bv⟩:=b.realize fee 1
   obtain ⟨C,cn,cc,cd,cv⟩:=b.realize fee 2
   refine Layout.clip_over N NL tt rn bn an bn' cn ac bc cc (k:=k) (j:=j)
      (by omega) (by omega) (by omega) U ?_
   intro a ha
   have e:=ok a ha
   exact ⟨av _ e.1,bv _ e.2.1,cv _ e.2.2⟩

#print axioms pay
end Bill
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
local notation (priority := high) "X" => Polynomial.X
local notation "V("y")" => eval₂RingHom φ y
namespace Move51
open Grove

structure Planting (L:Type) [Field L] (I J:Type) where
  rows:Finset J
  site:J→ L
  plot:J→ Garden L I

namespace Planting
variable {I J:Type} (P:Planting K I J)

def cost:= ∑i∈P.rows,(P.plot i).cost

def provides (h f:BiPoly K) (d:Hasse E) (y:E) (x:K) (m t:ℕ):=
   let h':=h.map (shifted x)
   let f':=f.map (shifted x)
   ∃i∈P.rows,P.site i=x∧(P.plot i).serves (R51 h' f') (move x y)
      (value51 h' f' d (move x y)) m t

end Planting

theorem root51 [IsAlgClosed K] (P:K[X]) (h:P.derivative=0): ∃Q,P=Q^2:=by
   have term: ∀n,∃Q:K[X],monomial n (P.coeff n)=Q^2:=by
     intro n
     by_cases hn:n%2=0
     · obtain ⟨x,e⟩:=IsAlgClosed.exists_pow_nat_eq (P.coeff n) (show 0<2 by decide)
       exact ⟨monomial (n/2) x,by rw [pow_two,monomial_mul_monomial,show n/2+n/2=n by omega,←pow_two,e]⟩
     · have e:=congrArg (fun z:K[X]=>z.coeff (n-1)) h
       rw [coeff_derivative,←Nat.cast_succ,show Nat.succ (n-1)=n by omega,CharTwo.natCast_eq_mod,
           show n%2=1 by omega,Nat.cast_one,mul_one,coeff_zero,show n-1+1=n by omega] at e
       exact ⟨0,by rw [e,map_zero,zero_pow (by decide:(2:ℕ)≠0)]⟩
   have all:∀s:Finset ℕ,∃Q:K[X],(∑n∈s,monomial n (P.coeff n))=Q^2:=by
     intro s
     induction s using Finset.induction_on with
     | empty=> exact ⟨0,by simp⟩
     | @insert n s hn ih=>
       obtain ⟨a,ae⟩:=term n
       obtain ⟨b,be⟩:=ih
       exact ⟨a+b,by rw [Finset.sum_insert hn,ae,be,CharTwo.add_sq]⟩
   simpa only [←as_sum_support] using all P.support

namespace Layout

variable (q:Layout) (r m:K[X]) (h f:BiPoly K) (x:K)

def shiftedBox (q:Layout) (r m:K[X]) (x:K):Box K (q.space K):=fun j k=>{
  toFun:=fun u=>(q.pol r m j k u).map (shifted x)
  map_add':=by intro u v;rw [map_add,Polynomial.map_add]
  map_smul':=by
    intro a u
    have e:shifted x (C a)=C a:=taylor_C _ _
    rw [map_smul,Move51.mulScalar,RingHom.id_apply,Move51.mulScalar,Polynomial.map_mul,map_C,e]
}

def WBox (h f:BiPoly K) (x:K):=
   C (C x)* mShift (h.map (shifted x)) (f.map (shifted x))
def GBox (h f:BiPoly K) (x:K):=
   vShift (h.map (shifted x)) (f.map (shifted x)) (WBox h f x)
def translated (q:Layout) (r m:K[X]) (h f:BiPoly K) (x:K):=
   center (q.shiftedBox r m x) (GBox h f x) (WBox h f x)

theorem shiftedSmooth [IsAlgClosed K]:
    Grove.smooth (q.shiftedBox r m x):=by
   intro j k a
   obtain ⟨A,e⟩:=square_of_flat root51 _ (q.clean r m j k a).2 (q.clean r m j k a).1
   exact ⟨A.map (shifted x),by
      change (q.pol r m j k a).map (shifted x)=_
      rw [e,Polynomial.map_pow]⟩

theorem translatedSmooth [IsAlgClosed K] (p:Plane51 h f):
    Grove.smooth (q.translated r m h f x):=by
   have w:=m_clean x (movePlane x p)
   have g:=v_clean (h.map (shifted x)) (f.map (shifted x)) w
   apply (q.shiftedSmooth r m x).center
   · exact square_of_flat root51 _ g.2 g.1
   · exact square_of_flat root51 _ w.2 w.1

theorem rowShift (a:q.space K) (y:E) (j:Fin 4):
   row (q.shiftedBox r m x) a (move x y) (move x (V(y) (R51 h f))) j =
       move x (V(y) (q.combined h f r m j a)):=by
   change V(move x y) ((q.pol r m j 0 a).map (shifted x))+
          V(move x y) ((q.pol r m j 1 a).map (shifted x))*move x (V(y) (R51 h f)) =
          move x (V(y) (q.pol r m j 0 a+R51 h f*q.pol r m j 1 a))
   rw [map_add,map_mul,map_add,map_mul,←move_eval,←move_eval,mul_comm _ (move x _)]

include N in
theorem valsShift (a:q.space K) (y:E):
    let F:=q.family h f r m
    let z:=value51 h f d y
    let h':=h.map (shifted x)
    let f':=f.map (shifted x)
    let w:=move x y
    vals (q.translated r m h f x) a w (V(w) (R51 h' f')) (value51 h' f' d w) =
      ![move x (F.out y z a),move x (F.one y z a),move x (F.two y z a)]:=by
   intro F z h' f' w
   have r0:move x (V(y) (R51 h f))+V(w) (WBox h f x)=V(w) (R51 h' f'):=by
     rw [moveR]
     change _+V(w) (WBox h f x)+V(w) (WBox h f x)=_
     rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
   have v0:move x z+V(w) (GBox h f x)=value51 h' f' d w:=by
     unfold z
     rw [moveValue N]
     change _+V(w) (GBox h f x)+V(w) (GBox h f x)=_
     rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
   rw [translated,←r0,←v0,valsCenter]
   unfold w
   rw [vals]
   simp only [rowShift,Four.out,Four.one,Four.two,family,F,map_add,map_mul,map_pow]
   funext i;fin_cases i <;> simp
   all_goals ring

end Layout
#print axioms Layout.valsShift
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
local notation (priority := high) "X" => Polynomial.X
local notation "V("y")" => eval₂RingHom φ y
namespace Move51
open Grove
namespace Planting
variable {I J:Type} (P:Planting K I J)
variable (q:Layout) (r m:K[X]) (h f:BiPoly K) (x:K)

def collects (d:Hasse E) (i:J) (a:q.space K):=
   let x:=P.site i
   let h':=h.map (shifted x)
   let f':=f.map (shifted x)
   let R:=R51 h' f'
   ∀(y z:E) (m₀ t:ℕ),(P.plot i).serves R y z m₀ t →
      ∀j:Fin 3,high (2*(m₀-j.val*t)) (vals (q.translated r m h f x) a y (V(y) R) z j)

theorem reserve [IsAlgClosed K] (p:Plane51 h f) (d:Hasse E):
    Budget K P.cost (fun a=>∀i∈P.rows,P.collects q r m h f d i a):=by
   apply Budget.all P.rows
   intro i _
   exact (P.plot i).reserve (q.translated r m h f (P.site i))
     (q.translatedSmooth r m h f (P.site i) p)
     (R51 (h.map (shifted (P.site i))) (f.map (shifted (P.site i))))

include N in
theorem yield51 (a:q.space K) (all:∀i∈P.rows,P.collects q r m h f d i a) (y:E)
    (M t:ℕ) (g:P.provides h f d y x M t):
    let F:=q.family h f r m
    let z:=value51 h f d y
    high (2*M) (move x (F.out y z a))∧high (2*(M-t)) (move x (F.one y z a)) ∧
     high (2*(M-2*t)) (move x (F.two y z a)):=by
   obtain ⟨i,hi,rfl,s⟩:=g
   have e:=all i hi _ _ M t s
   have w:=q.valsShift N r m h f (P.site i) a y
   dsimp only at w
   rw [w] at e
   have A:=e 0
   have B:=e 1
   have C:=e 2
   norm_num at A B C
   exact ⟨A,B,C⟩

end Planting
#print axioms Planting.reserve
#print axioms Planting.yield51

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
local notation (priority := high) "X" => Polynomial.X
local notation "V("y")" => eval₂RingHom φ y
namespace Move51
open Grove
open Module
variable {L:Type} [Field L] [Algebra K L] [CharP L 2]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "σ" => liftRat K L
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {I J:Type}

namespace Planting
variable (P:Planting L I J)

def provided (h f:BiPoly K) (r:K[X]) (dL:Hasse EL) (y:E) (S T:ℕ):=
   ∃b:Bill K L,b.funded r S T ∧
     ∀x∈b.sites,P.provides (h.map μ) (f.map μ) dL (σ y) x (b.mass x) (b.rate x)

variable [IsAlgClosed L] [IsGalois K L]

include N NL in
theorem genericPay {q:Layout} {h f:BiPoly K} {r m B:K[X]} {y:E} {k j S T:ℕ}
    (tt:Travel51 d h f r m B y q.D q.ws q.R q.W) (rn:r≠0) (bn:B≠0)
    (p₀:2*q.L+12*q.D<2*S)
    (p₁:2*q.L+12*q.D<2*(k+(S-T))+q.W+3*q.D)
    (p₂:2*q.L+12*q.D<2*(j+(S-2*T))+2*(q.W+3*q.D))
    (ok:P.provided h f r dL y S T) (U:Submodule L (q.space L))
    (all:∀a∈U,∀i∈P.rows,P.collects q (μ r) (μ m) (h.map μ) (f.map μ) dL i a):
    let F:=q.family h f r m
    let z:=value51 h f d y
    let V:=q.projSub (K:=K) U
    (∀a:V,F.out y z a.val=0)∧paid k (fun a:V=>F.one y z a.val) ∧
        paid j (fun a:V=>F.two y z a.val):=by
   obtain ⟨b,fee,sc⟩:=ok
   refine b.pay N NL tt rn bn fee p₀ p₁ p₂ U ?_
   intro a ha
   have e (x:L) (hx:x∈b.sites):=P.yield51 NL q (μ r) (μ m) (h.map μ) (f.map μ)
        x a (all _ ha) (σ y) _ _ (sc x hx)
   refine ⟨?_,?_,?_⟩
   · intro x hx;simpa only [Bill.scale,zero_mul,Nat.sub_zero] using (e x hx).1
   · intro x hx;simpa only [Bill.scale,one_mul] using (e x hx).2.1
   · exact fun x hx=>(e x hx).2.2
end Planting
#print axioms Planting.genericPay
end Move51
end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
