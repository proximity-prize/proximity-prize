import ProximityPrize.SubmissionLower.QuadMoveSlope
import ProximityPrize.SubmissionLower.PlanePrepared
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Polynomial.Eval.Degree
import ProximityPrize.SubmissionLower.PlaneTwist
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Quad.Dense
open MvPolynomial QuadTaylor
open scoped Classical
variable{k K E:Type} [Field k][Field K][Field E][Algebra K E]
variable{P Q:Form k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
local notation "j" => algebraMap K E
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
private theorem constant_at{t:E}(ht:Transcendental K t)
  (ι:k →+* K)(ξ y v:K)(u r:E)
  (hu:IsIntegral K u)(hr:IsIntegral K r)
  (he:u*eval₂Hom ((algebraMap K E).comp ι) ![j ξ,j y,j v,t] Q =
   r*eval₂Hom ((algebraMap K E).comp ι) ![j ξ,j y,j v,t] P) (s:E):
  u*eval₂Hom ((algebraMap K E).comp ι) ![j ξ,j y,j v,s] Q =
   r*eval₂Hom ((algebraMap K E).comp ι) ![j ξ,j y,j v,s] P:=by
 let R:=integralClosure K E
 let h:K →+* R:=algebraMap K R
 let e:Form k →+* Polynomial R:=eval₂Hom (Polynomial.C.comp (h.comp ι)) ![pc (h ξ),pc (h y),pc (h v),px]
 have hv (a:E) (F:Form k):
   Polynomial.aeval a (e F)=eval₂Hom ((algebraMap K E).comp ι) ![j ξ,j y,j v,a] F:=by
  induction F using MvPolynomial.induction_on with
  | C c=>simp[e]<;>rfl
  | add f g hf hg=>rw[map_add,map_add,hf,hg,map_add]
  | mul_X f i hf=>
   rw[map_mul,map_mul,hf,map_mul,eval₂Hom_X']
   fin_cases i<;>simp[e]<;>first | rfl | left<;>rfl
 let d:R:=⟨u,hu⟩
 let c:R:=⟨r,hr⟩
 have id:pc d*e Q=pc c*e P:=by
  apply transcendental_iff_injective.mp ht.integralClosure
  rw[map_mul,map_mul,hv,hv,Polynomial.aeval_C,Polynomial.aeval_C]
  exact he
 have hs:=congrArg (Polynomial.aeval s) id
 rw[map_mul,map_mul,hv,hv,Polynomial.aeval_C,Polynomial.aeval_C] at hs
 exact hs

private theorem eval_int{U:Polynomial E}(ha:∀i,IsAlgebraic K (U.coeff i))
  (r:K):IsIntegral K (U.eval (j r)):=by
 change U.eval (j r)∈integralClosure K E
 rw[Polynomial.eval_eq_sum_range]
 exact Subalgebra.sum_mem _ fun i _=>Subalgebra.mul_mem _
  (isAlgebraic_iff_isIntegral.mp (ha i))
  (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ r) _)

open FormalFlow

private theorem move_at(ι:k →+* K)(ξ y γ:K)(t:E)(r:K)(F:Form k):
  (move ι ξ y γ t F).eval (j r) =
   eval₂Hom ((algebraMap K E).comp ι) ![j ξ,j y,j (r+γ),t] F:=by
 have h:(Polynomial.evalRingHom (j r)).comp (move ι ξ y γ t) =
   eval₂Hom ((algebraMap K E).comp ι) ![j ξ,j y,j (r+γ),t]:=by
  ext i
  · simp[move]
  fin_cases i<;>simp[move]
 exact DFunLike.congr_fun h F

theorem free_parameter[Infinite K](ι:k →+* K)(ξ y γ:K)(t:E)
  (ht:Transcendental K t)(m:ℕ)(U:Polynomial E)
  (hu:U*move ι ξ y γ t Q=px^m*move ι ξ y γ t P)
  (ha:∀i,IsAlgebraic K (U.coeff i))(s:E):
  U*move ι ξ y γ s Q=px^m*move ι ξ y γ s P:=by
 apply Polynomial.eq_of_infinite_eval_eq
 apply(Set.infinite_range_of_injective (algebraMap K E).injective).mono
 rintro _ ⟨r,rfl⟩
 change Polynomial.eval (j r) _=Polynomial.eval (j r) _
 have h:=congrArg (Polynomial.eval (j r)) hu
 simp only[Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,move_at] at h ⊢
 exact constant_at ht ι ξ y (r+γ) _ _ (eval_int ha r)
  (show IsIntegral K ((j r)^m) from (isIntegral_algebraMap).pow _) h s

private theorem unshift[Infinite K](ι:k →+* K)(ξ y γ:K)(s t:E)
  (h:move ι ξ y γ s P*move ι ξ y γ t Q =
   move ι ξ y γ t P*move ι ξ y γ s Q) (r:K):
  eval₂Hom ((algebraMap K E).comp ι) ![j ξ,j y,j r,s] P *
   eval₂Hom ((algebraMap K E).comp ι) ![j ξ,j y,j r,t] Q =
  eval₂Hom ((algebraMap K E).comp ι) ![j ξ,j y,j r,t] P *
   eval₂Hom ((algebraMap K E).comp ι) ![j ξ,j y,j r,s] Q:=by
 have hv:=congrArg (Polynomial.eval (j (r-γ))) h
 simpa only[Polynomial.eval_mul,move_at,sub_add_cancel] using hv

private def restrict(v z:k):Form k →+* MvPolynomial (Fin 2) k:=
 eval₂Hom C ![X 0,X 1,C v,C z]

private theorem restrict_eq(ι:k →+* K)(f:K →+* E)(ξ y:K)(v z:k)(F:Form k):
  f (eval₂Hom ι ![ξ,y] (restrict v z F)) =
   eval₂Hom (f.comp ι) ![f ξ,f y,f (ι v),f (ι z)] F:=by
 have h:f.comp ((eval₂Hom ι ![ξ,y]).comp (restrict v z)) =
   eval₂Hom (f.comp ι) ![f ξ,f y,f (ι v),f (ι z)]:=by
  ext i
  · simp[restrict]
  fin_cases i<;>simp[restrict]
 exact DFunLike.congr_fun h F

private theorem symmetric[Infinite K](ι:k →+* K)(ξ y γ:K)(t:E)
  (hι:Function.Injective (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))
  (ht:Transcendental K t)(m:ℕ)(U:Polynomial E)
  (hu:U*move ι ξ y γ t Q=px^m*move ι ξ y γ t P)
  (ha:∀i,IsAlgebraic K (U.coeff i))(v z w:k):
  restrict v z P*restrict v w Q=restrict v w P*restrict v z Q:=by
 have he:move ι ξ y γ (j (ι z)) P*move ι ξ y γ (j (ι w)) Q =
   move ι ξ y γ (j (ι w)) P*move ι ξ y γ (j (ι z)) Q:=by
  apply mul_left_cancel₀ (pow_ne_zero m Polynomial.X_ne_zero)
  rw[←mul_assoc,←mul_assoc,←free_parameter ι ξ y γ t ht m U hu ha,
    ←free_parameter ι ξ y γ t ht m U hu ha]
  ring
 apply hι
 apply(algebraMap K E).injective
 rw[map_mul,map_mul,map_mul,map_mul,restrict_eq,restrict_eq,restrict_eq,restrict_eq]
 exact unshift ι ξ y γ _ _ he (ι v)

private def fixed(z:k):Form k →+* Form k:=
 eval₂Hom C ![X 0,X 1,X 2,C z]

private lemma fixed_twice(z s:k)(P:Form k):
  fixed s (fixed z P)=fixed z P:=by
 have h:(fixed s).comp (fixed z)=fixed z:=by
  ext i
  · simp[fixed]
  fin_cases i<;>simp[fixed]
 exact DFunLike.congr_fun h P

private lemma fixed_val{Φ L:Type} [Field Φ][Field L](ν:Polynomial k →+* Φ)
  (ρ:Φ →+* L)(y v w:Φ)(t:L)(z:k)(F:Form k):
  eval₂Hom (ρ.comp ν) ![ρ y,ρ v,t] (restore (fixed z F)) =
   ρ (eval₂Hom ν ![y,v,w] (restore (fixed z F))):=by
 have h:(eval₂Hom (ρ.comp ν) ![ρ y,ρ v,t]).comp (restore.comp (fixed z)) =
   ρ.comp ((eval₂Hom ν ![y,v,w]).comp (restore.comp (fixed z))):=by
  ext i
  · simp[fixed,restore]
  fin_cases i<;>simp[fixed,restore]
  change eval₂ _ _ (X 1)=ρ (eval₂ _ _ (X 1))
  simp
 exact DFunLike.congr_fun h F

private lemma fixed_at(u:Fin 4→k)(z:k)(F:Form k):
  eval u (fixed z F)=eval ![u 0,u 1,u 2,z] F:=by
 have h:(eval u).comp (fixed z)=eval ![u 0,u 1,u 2,z]:=by
  ext i
  · simp[fixed]
  fin_cases i<;>simp[fixed]
 exact DFunLike.congr_fun h F

private theorem free_cross[Infinite k]
  (h:∀v z w:k,
    restrict v z P*restrict v w Q=restrict v w P*restrict v z Q)
  (z:k):fixed z P*Q=P*fixed z Q:=by
 apply MvPolynomial.funext
 intro u
 have hu: ![u 0,u 1,u 2,u 3]=u:=by funext i;fin_cases i<;>rfl
 have hv (F:Form k) (w:k):
   eval₂Hom (RingHom.id k) ![u 0,u 1] (restrict (u 2) w F) =
    eval ![u 0,u 1,u 2,w] F:=by
  have he:(eval₂Hom (RingHom.id k) ![u 0,u 1]).comp (restrict (u 2) w) =
    eval ![u 0,u 1,u 2,w]:=by
   ext i
   · simp[restrict]
   fin_cases i<;>simp[restrict]
  exact DFunLike.congr_fun he F
 have he:=congrArg (eval₂Hom (RingHom.id k) ![u 0,u 1]) (h (u 2) z (u 3))
 rw[map_mul,map_mul,hv,hv,hv,hv,hu] at he
 rw[map_mul,map_mul,fixed_at,fixed_at]
 exact he

private lemma lower_restore(F:Form k):lower (restore F)=F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp[lower,restore,insertTime]
 | add A B ha hb=>simp only[map_add,ha,hb]
 | mul_X F i hf=>
  rw[map_mul,map_mul,hf,restore,eval₂Hom_X']
  cases i using Fin.cases
  · rw[Fin.cons_zero,lower_C,insert_X]
  · rw[Fin.cons_succ,lower_X]

theorem forbidden[Infinite k][Infinite K](ι:k →+* K)(ξ y γ:K)(t:E)
  (hι:Function.Injective (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))
  (ht:Transcendental K t)(hpq:Prepared P Q)(m:ℕ)(U:Polynomial E)
  (hu:U*move ι ξ y γ t Q=px^m*move ι ξ y γ t P)
  (ha:∀i,IsAlgebraic K (U.coeff i)):False:=by
 have hc:=free_cross (symmetric ι ξ y γ t hι ht m U hu ha)
 obtain⟨Φ,hΦ,ν,_,_,_,_,_,_,_,_,⟨Y,v,w,hi,L,hL,ρ,s,hq,he⟩,_⟩:=hpq 0
 let μ:=eval₂Hom (ρ.comp ν) ![ρ Y,ρ v,s]
 change μ (restore Q)≠0 at hq
 change μ (restore P)=ρ w*μ (restore Q) at he
 have hzero (z:k):fixed z Q=0:=by
  have hf (F:Form k):μ (restore (fixed z F)) =
    ρ (eval₂Hom ν ![Y,v,w] (restore (fixed z F))):=
   fixed_val ν ρ Y v w s z F
  have hp:=congrArg μ (congrArg restore (hc z))
  rw[map_mul,map_mul,map_mul,map_mul,he,mul_right_comm (ρ w)] at hp
  have hm:=mul_right_cancel₀ hq hp
  have hr:restore (fixed z P)=X 2*restore (fixed z Q):=by
   apply hi
   apply ρ.injective
   rw[map_mul,eval₂Hom_X',map_mul,←hf,←hf]
   exact hm
  have hg:=congrArg lower hr
  rw[lower_restore,map_mul,lower_X,lower_restore] at hg
  change fixed z P=X 3*fixed z Q at hg
  have h0:=congrArg (fixed 0) hg
  have h1:=congrArg (fixed 1) hg
  rw[fixed_twice,map_mul,fixed_twice] at h0 h1
  rw[show fixed (0:k) (X 3)=0 by simp[fixed],zero_mul] at h0
  rw[show fixed (1:k) (X 3)=1 by simp[fixed],one_mul,h0] at h1
  exact h1.symm
 have hz:Q=0:=by
  apply MvPolynomial.funext
  intro u
  have hv:=fixed_at u (u 3) Q
  rw[show ![u 0,u 1,u 2,u 3]=u by funext i;fin_cases i<;>rfl,hzero,map_zero] at hv
  rw[map_zero]
  exact hv.symm
 exact hq (by rw[hz,map_zero,map_zero])

end Aster71.Plane.Quad.Dense
end
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
noncomputable section
namespace Aster71.Plane.Quad.Dense
open MvPolynomial
open scoped Classical
variable{k K:Type} [Field k][Field K]
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

namespace Fractional

def Cleared{R T:Type} [CommRing R][CommRing T](e:R →+* T)(w:T):=
 ∃a b:R,e b≠0∧w*e b=e a

section
variable{R T:Type} [CommRing R][CommRing T][IsDomain T]
variable{e:R →+* T}{w u:T}

theorem take(e:R →+* T)(b:R):Cleared e (e b):=
 ⟨b,1,by simp,by simp⟩

theorem plus(h:Cleared e w)(h':Cleared e u):Cleared e (w+u):=by
 obtain⟨a,b,hb,ha⟩:=h
 obtain⟨c,d,hd,hc⟩:=h'
 exact⟨a*d+b*c,b*d,by rw[map_mul];exact mul_ne_zero hb hd,
  by rw[map_add,map_mul,map_mul,map_mul,←ha,←hc];ring⟩

theorem neg(h:Cleared e w):Cleared e (-w):=by
 obtain⟨a,b,hb,ha⟩:=h
 exact⟨-a,b,hb,by rw[neg_mul,ha,map_neg]⟩

theorem times(h:Cleared e w)(h':Cleared e u):Cleared e (w*u):=by
 obtain⟨a,b,hb,ha⟩:=h
 obtain⟨c,d,hd,hc⟩:=h'
 exact⟨a*c,b*d,by rw[map_mul];exact mul_ne_zero hb hd,
  by rw[map_mul,map_mul,←ha,←hc];ring⟩

end

abbrev Tower(K:Type) [Field K]:=Polynomial (Polynomial K)
def double:K →+* Tower K:=Polynomial.C.comp Polynomial.C
def coeffMap(ι:k →+* K)(ξ:K):Polynomial k →+* Tower K:=
 Polynomial.eval₂RingHom (double.comp ι) (double ξ)
def upper(ι:k →+* K)(ξ y γ:K):Aux k →+* Tower K:=
 eval₂Hom (coeffMap ι ξ) ![double y,pc (px+pc γ),px]

def pin:MvPolynomial (Fin 2) k →+* Aux k:=
 eval₂Hom (C.comp Polynomial.C) ![C px,X 0]

theorem upper_pin(ι:k →+* K)(ξ y γ:K)(J:MvPolynomial (Fin 2) k):
  upper ι ξ y γ (pin J)=double (eval₂Hom ι ![ξ,y] J):=by
 have h:(upper ι ξ y γ).comp pin=double.comp (eval₂Hom ι ![ξ,y]):=by
  ext i
  · simp[pin,upper,coeffMap]
  fin_cases i<;>simp[pin,upper,coeffMap]
 exact DFunLike.congr_fun h J

variable{ι:k →+* K}{ξ y:K}

def Full(ι:k →+* K)(ξ y:K):Prop:=
 ∀a:K, ∃p q:MvPolynomial (Fin 2) k,
  eval₂Hom ι ![ξ,y] q≠0∧a*eval₂Hom ι ![ξ,y] q=eval₂Hom ι ![ξ,y] p

theorem all_coeff(hgen:Full ι ξ y)(γ a:K):
  Cleared (upper ι ξ y γ) (double a):=by
 obtain⟨p,q,hq,hp⟩:=hgen a
 exact⟨pin p,pin q,by rw[upper_pin];exact(map_ne_zero double).mpr hq,
  by rw[upper_pin,upper_pin,←map_mul,hp]⟩

theorem all_poly(hgen:Full ι ξ y)(γ:K)(p:Polynomial K):
  Cleared (upper ι ξ y γ) (pc p):=by
 have hpx:Cleared (upper ι ξ y γ) (pc px):=by
  have h:=plus (take (upper ι ξ y γ) (X 1)) (neg (all_coeff hgen γ γ))
  simpa[upper,double] using h
 induction p using Polynomial.induction_on with
 | C a=>exact all_coeff hgen γ a
 | add p q hp hq=>rw[map_add];exact plus hp hq
 | monomial n a hp=>rw[pow_succ,←mul_assoc,map_mul];exact times hp hpx

theorem all_line(hgen:Full ι ξ y)(γ:K)(D F:Polynomial K):
  Cleared (upper ι ξ y γ) (-pc D*px-pc F):=by
 have h:Cleared (upper ι ξ y γ) px:=by simpa[upper] using take (upper ι ξ y γ) (X 2)
 rw[sub_eq_add_neg]
 exact plus (times (neg (all_poly hgen γ D)) h) (neg (all_poly hgen γ F))

open Aster71.Plane.QuadTaylor
private def ground(v t:k):Form k →+* MvPolynomial (Fin 2) k:=
 eval₂Hom C ![X 0,X 1,C v,C t]

private theorem ground_eval(ι:k →+* K)(ξ y γ:K)(v t:k)(F:Form k):
  ((upper ι ξ y γ (restore F)).eval (pc (ι t))).eval (ι v-γ) =
   eval₂Hom ι ![ξ,y] (ground v t F):=by
 have h:
   (Polynomial.evalRingHom (ι v-γ)).comp ((Polynomial.evalRingHom (pc (ι t))).comp
     ((upper ι ξ y γ).comp restore))=(eval₂Hom ι ![ξ,y]).comp (ground v t):=by
  ext i
  · simp[upper,coeffMap,restore,ground,double]
  cases i using Fin.cases
  · simp[upper,coeffMap,restore,ground,double]
  · rename_i i
    rw[RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,restore,eval₂Hom_X',
     Fin.cons_succ,upper,eval₂Hom_X']
    fin_cases i<;>simp[ground,double]
 exact DFunLike.congr_fun h F

theorem upper_inj[Infinite k](hι:Function.Injective
  (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))(γ:K):
  Function.Injective (upper ι ξ y γ):=by
 intro A B h
 suffices lower A=lower B by simpa only[restore_lower] using congrArg restore this
 apply MvPolynomial.funext
 intro u
 have hg:ground (u 2) (u 3) (lower A)=ground (u 2) (u 3) (lower B):=by
  apply hι
  rw[←ground_eval ι ξ y γ,←ground_eval ι ξ y γ,restore_lower,restore_lower,h]
 have hd:(eval ![u 0,u 1]).comp (ground (u 2) (u 3))=eval u:=by
  ext i
  · simp[ground]
  fin_cases i<;>simp[ground]
 exact(DFunLike.congr_fun hd (lower A)).symm.trans ((congrArg (eval ![u 0,u 1]) hg).trans
  (DFunLike.congr_fun hd (lower B)))

end Fractional
end Aster71.Plane.Quad.Dense
