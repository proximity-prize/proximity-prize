import ProximityPrize.SubmissionLower.QuadLift
import ProximityPrize.SubmissionLower.QuadFocusPlus
import ProximityPrize.SubmissionLower.QuadRayCoeffs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Quad.RayField
open MvPolynomial
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
set_option maxHeartbeats 700000
def ratio(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(x:Φ):Prop:=
 ∃p q:A E,frontMap φ q≠0∧frontMap φ p=x*frontMap φ q

theorem from_image(p:A E):ratio φ (frontMap φ p):=
 ⟨p,1,by simp,by simp⟩

theorem from_axis(i:Fin 3):ratio φ (φ (X i.castSucc)):=by
 simpa[frontMap] using from_image (φ:=φ) (X i)

theorem plus{x y:Φ}(hx:ratio φ x)(hy:ratio φ y):ratio φ (x+y):=by
 obtain⟨p,q,hq,hp⟩:=hx
 obtain⟨u,v,hv,hu⟩:=hy
 refine⟨p*v+q*u,q*v,by rw[map_mul];exact mul_ne_zero hq hv, ?_⟩
 rw[map_add,map_mul,map_mul,map_mul,hp,hu]
 ring

theorem times{x y:Φ}(hx:ratio φ x)(hy:ratio φ y):ratio φ (x*y):=by
 obtain⟨p,q,hq,hp⟩:=hx
 obtain⟨u,v,hv,hu⟩:=hy
 refine⟨p*u,q*v,by rw[map_mul];exact mul_ne_zero hq hv, ?_⟩
 rw[map_mul,map_mul,hp,hu]
 ring

theorem inverse{x:Φ}(hx:ratio φ x):ratio φ x⁻¹:=by
 by_cases h:x=0
 · simpa[h] using hx
 obtain⟨p,q,hq,hp⟩:=hx
 exact⟨q,p,by rw[hp];exact mul_ne_zero h hq,by rw[hp,←mul_assoc,inv_mul_cancel₀ h,one_mul]⟩

theorem extend{s:Set Φ}(hs:∀x∈s,ratio φ x)
  (z:IntermediateField.adjoin E s):ratio φ (z:Φ):=by
 refine IntermediateField.adjoin_induction (F:=E) (motive:=fun x _=>ratio φ x)
  hs ?_ (fun _ _ _ _=>plus) (fun _ _=>inverse) (fun _ _ _ _=>times) z.property
 intro e
 simpa[frontMap] using from_image (φ:=φ) (C e)

variable{L:IntermediateField E Φ}

theorem eval_ratio(he:∀z:L,ratio φ (z:Φ))(f:Polynomial L):
  ratio φ (Polynomial.eval₂ (algebraMap L Φ) (φ (X 2)) f):=by
 change ratio φ (Polynomial.eval₂RingHom (algebraMap L Φ) (φ (X 2)) f)
 induction f using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add];exact plus hp hq
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
  change ratio φ (Polynomial.eval₂ _ _ (Polynomial.C _)*Polynomial.eval₂ _ _ Polynomial.X^_)
  rw[Polynomial.eval₂_C,Polynomial.eval₂_X]
  refine times (he _) ?_
  induction n with
  | zero=>simpa using from_image (φ:=φ) 1
  | succ n hn=>rw[pow_succ];exact times hn (from_axis 2)

theorem no_linear(he:∀z:L,ratio φ (z:Φ))
  (ht:Transcendental L (φ (X 2)))
  (hp:∀F,φ F=0→H∣F)(hy:H.degreeOf 3=2)
  (U T:Polynomial L)
  (hc:Polynomial.eval₂ (algebraMap L Φ) (φ (X 2)) U*φ (X 3) +
   Polynomial.eval₂ (algebraMap L Φ) (φ (X 2)) T=0):
  U=0∧T=0:=by
 obtain⟨p,q,hq,hu⟩:=eval_ratio he U
 obtain⟨a,b,hb,ha⟩:=eval_ratio he T
 obtain⟨h₁,h₂⟩:=front_linear_independent φ hp hy (p*b) (a*q) (by
  rw[map_mul,map_mul,hu,ha,finalJet]
  linear_combination frontMap φ b*frontMap φ q*hc)
 have hp₀:p=0:=(mul_eq_zero.mp h₁).resolve_right fun e=>hb (by rw[e,map_zero])
 have ha₀:a=0:=(mul_eq_zero.mp h₂).resolve_right fun e=>hq (by rw[e,map_zero])
 rw[hp₀,map_zero] at hu
 rw[ha₀,map_zero] at ha
 have hC:=transcendental_iff_injective.mp ht
 constructor
 · apply hC
   rw[map_zero,Polynomial.aeval_def]
   exact(mul_eq_zero.mp hu.symm).resolve_right hq
 · apply hC
   rw[map_zero,Polynomial.aeval_def]
   exact(mul_eq_zero.mp ha.symm).resolve_right hb

variable{k:Type} [Field k]
def swap(k:Type)[Field k]:A k →+* MvPolynomial (Fin 3) (Polynomial k):=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
  ![C Polynomial.X,X 0,X 1]

theorem swap_injective(k:Type)[Field k]:Function.Injective (swap k):=by
 let r:MvPolynomial (Fin 3) (Polynomial k) →+* A k:=
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (X 0))
   ![X 1,X 2,0]
 have h:r.comp (swap k)=RingHom.id _:=by
  ext c
  · simp[swap,r]
  · fin_cases c<;>simp[swap,r]
 exact Function.LeftInverse.injective (g:=r) (fun x=>DFunLike.congr_fun h x)

variable(ν:Polynomial k →+* E)(L:IntermediateField E Φ)

def coeffs:k →+* L:=(algebraMap E L).comp (ν.comp Polynomial.C)
def time:L:=algebraMap E L (ν Polynomial.X)
def y₀(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(hy:φ (X 0)∈L):L:=⟨_,hy⟩
def v₀(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(hv:φ (X 1)∈L):L:=⟨_,hv⟩

theorem evaluation(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)
  (hi:Function.Injective (frontMap φ))(hν:Function.Injective ν):
  Function.Injective (MvPolynomial.eval₂Hom (coeffs ν L)
   ![time ν L,y₀ L φ hy,v₀ L φ hv]:A k →+* L):=by
 let f:=MvPolynomial.eval₂Hom (coeffs ν L) ![time ν L,y₀ L φ hy,v₀ L φ hv]
 have hw:(algebraMap L Φ).comp f =
   (frontMap φ).comp ((MvPolynomial.map ν).comp (swap k)):=by
  ext c
  · simp[f,frontMap,swap,coeffs]
  · fin_cases c<;>simp[f,frontMap,swap,time,y₀,v₀]
 have hinj:=hi.comp ((MvPolynomial.map_injective ν hν).comp (swap_injective k))
 intro a b hab
 exact hinj (by
  change ((frontMap φ).comp ((MvPolynomial.map ν).comp (swap k))) a =
   ((frontMap φ).comp ((MvPolynomial.map ν).comp (swap k))) b
  rw[←hw]
  exact congrArg (algebraMap L Φ) hab)

theorem scalar:
  (algebraMap L Φ).comp (coeffs ν L)=((algebraMap E Φ).comp ν).comp Polynomial.C:=rfl

theorem pullback(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)
  (R:MvPolynomial (Fin 4) (Polynomial k)):
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom ((algebraMap L Φ).comp (coeffs ν L))
   (algebraMap L Φ (time ν L)))
   ![algebraMap L Φ (y₀ L φ hy),algebraMap L Φ (v₀ L φ hv),φ (X 2),φ (X 3)] R =
  φ (MvPolynomial.map ν R):=by
 let f:=MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom ((algebraMap L Φ).comp (coeffs ν L))
   (algebraMap L Φ (time ν L)))
   ![algebraMap L Φ (y₀ L φ hy),algebraMap L Φ (v₀ L φ hv),φ (X 2),φ (X 3)]
 have hw:f=φ.toRingHom.comp (MvPolynomial.map ν):=by
  ext c
  · simp[f,coeffs]
  · simp[f,time]
  · fin_cases c<;>simp[f,y₀,v₀]
 exact DFunLike.congr_fun hw R

open Aster71.Plane.QuadTaylor

theorem collect{P Q:Form k}
  {R:MvPolynomial (Fin 4) (Polynomial k)}
  (hν:Function.Injective ν)(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)
  (he:∀z:L,ratio φ (z:Φ))
  (ht:Transcendental L (φ (X 2)))
  (hp:∀F,φ F=0→H∣F)(hh:H.degreeOf 3=2)
  (hwt:weightedTotalDegree Fin.val R≤7)(hR:degreeOf 3 R=2)
  (hker:∀S,φ (MvPolynomial.map ν S)=0↔R∣S)
  (hi:Function.Injective (frontMap φ))
  (hm:Ranked (((algebraMap E Φ).comp ν).comp Polynomial.C)
   (algebraMap E Φ (ν Polynomial.X)) (φ (X 0)) (φ (X 1)) P Q)
  (hr:Rooted (((algebraMap E Φ).comp ν).comp Polynomial.C)
   (algebraMap E Φ (ν Polynomial.X)) (φ (X 0)) (φ (X 1)) (φ (X 2)) (φ (X 3)) P Q):
  Ray.Data P Q:=by
 obtain⟨e,b₂,b,d,he₀,hb,hd,h₂,h₁,h₀⟩:=Ray.coeff_extract
  (coeffs ν L) (time ν L) (y₀ L φ hy) (v₀ L φ hv) (algebraMap L Φ)
  (φ (X 2)) (φ (X 3)) R hwt hR (fun S=>by rw[pullback ν L hy hv];exact hker S)
 exact⟨Φ,L,inferInstance,inferInstance,coeffs ν L,time ν L,y₀ L φ hy,v₀ L φ hv,
  algebraMap L Φ,φ (X 2),φ (X 3),e,b₂,b,d,evaluation ν L hy hv hi hν,
  no_linear he ht hp hh,he₀,hb,hd,h₂,h₁,h₀,hm,hr⟩

open Aster71.Plane.QuadTaylor


end Aster71.Plane.Quad.RayField
end
noncomputable section
namespace Aster71.Plane.QuadTaylor
open MvPolynomial Aster71.Plane.Quad
variable{k E Φ K:Type} [Field k][Field E][Field Φ][Field K]
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
/-- The generic graph satisfies the equation, including its differentiated
coordinate. The four input coordinates are algebraically independent. -/
def FormalFlow(P Q:Form k)(H:MvPolynomial (Fin 4) (Polynomial k)):Prop:=
 ∃(K:Type) (_:Field K) (ι:k →+* K) (x y v s:K),
  let ev:=MvPolynomial.eval₂Hom ι ![x,y,v,s]
  Function.Injective ev∧ev Q≠0 ∧
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom ι x)
   ![y,v,ev P/ev Q,ev (Ray.chartJetFull P Q)/(ev Q)^3] H=0

private theorem focus_inj(ι:k →+* E)(x y v:E)
  (hi:Function.Injective (MvPolynomial.eval₂Hom ι ![x,y,v])):
  Function.Injective (focus ι x y v):=by
 let ev:=MvPolynomial.eval₂Hom ι ![x,y,v]
 have hf:focus ι x y v =
   (Polynomial.mapRingHom ev).comp lastEquiv.toRingEquiv.toRingHom:=by
  ext c
  · simp[focus,ev]
  · have hd (j:Fin 3):=lastEquiv_X_lower (E:=k) j
    have h0:lastEquiv (X (0:Fin 4):Form k)=Polynomial.C (X (0:Fin 3)):=hd 0
    have h1:lastEquiv (X (1:Fin 4):Form k)=Polynomial.C (X (1:Fin 3)):=hd 1
    have h2:lastEquiv (X (2:Fin 4):Form k)=Polynomial.C (X (2:Fin 3)):=hd 2
    fin_cases c<;>simp[focus,ev,h0,h1,h2]
 rw[hf]
 exact(Polynomial.map_injective ev hi).comp lastEquiv.injective

private theorem generic_param[Algebra E Φ]{P Q:Form k}
  (ι:k →+* E)(x y v:E)
  (hi:Function.Injective (MvPolynomial.eval₂Hom ι ![x,y,v]))
  (ρ:Φ →+* K)(s:K)(V:Φ)(ht:Transcendental E V)
  (h:let κ:=ρ.comp (algebraMap E Φ)
     let ev:=MvPolynomial.eval₂Hom (κ.comp ι) ![κ x,κ y,κ v,s]
     ρ V=ev P/ev Q):
  let κ:=ρ.comp (algebraMap E Φ)
  Function.Injective (MvPolynomial.eval₂Hom (κ.comp ι) ![κ x,κ y,κ v,s]):=by
 let κ:=ρ.comp (algebraMap E Φ)
 letI:Algebra E K:=κ.toAlgebra
 let ψ:Φ →ₐ[E] K:={ ρ with commutes':=fun _=>rfl }
 let ev:=MvPolynomial.eval₂Hom (κ.comp ι) ![κ x,κ y,κ v,s]
 have he:ev=(Polynomial.eval₂RingHom κ s).comp (focus ι x y v):=by
  ext c
  · simp[ev,focus]
  · fin_cases c<;>simp[ev,focus]
 have hs:Transcendental E s:=by
  intro hbad
  let B:=algebraicClosure E K
  have hv':s∈B:=mem_algebraicClosure_iff.mpr hbad
  have mem (U:Polynomial E):Polynomial.eval₂RingHom κ s U∈B:=by
   induction U using Polynomial.induction_on' with
   | add a b ha hb=>rw[map_add];exact B.add_mem ha hb
   | monomial n a=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
    change Polynomial.eval₂ κ s (Polynomial.C a)*Polynomial.eval₂ κ s Polynomial.X^n∈B
    rw[Polynomial.eval₂_C,Polynomial.eval₂_X]
    exact B.mul_mem (B.algebraMap_mem a) (pow_mem hv' n)
  apply ht
  apply(isAlgebraic_algHom_iff ψ ψ.injective).mp
  apply mem_algebraicClosure_iff.mp
  change ρ V∈B
  change ρ V=ev P/ev Q at h
  rw[h,he]
  exact B.div_mem (mem _) (mem _)
 change Function.Injective ev
 rw[he]
 have ht':Function.Injective (Polynomial.eval₂RingHom κ s):=by
  intro a b hab
  apply transcendental_iff_injective.mp hs
  rw[Polynomial.aeval_def,Polynomial.aeval_def]
  exact hab
 exact ht'.comp (focus_inj ι x y v hi)


variable[Algebra E Φ]{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
open Aster71.Plane.Quad.RayField

theorem formal_of_rooted(ν:Polynomial k →+* E)(L:IntermediateField E Φ)
  {P Q:Form k}{R:MvPolynomial (Fin 4) (Polynomial k)}
  (hν:Function.Injective ν)(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)
  (ht:Transcendental L (φ (X 2)))
  (hker:∀S,φ (MvPolynomial.map ν S)=0↔R∣S)
  (hi:Function.Injective (frontMap φ))
  (hr:RootedFull (((algebraMap E Φ).comp ν).comp Polynomial.C)
   (algebraMap E Φ (ν Polynomial.X)) (φ (X 0)) (φ (X 1)) (φ (X 2)) (φ (X 3)) P Q):
  FormalFlow P Q R:=by
 obtain⟨K,hK,ρ,s,hQ,hP,hW⟩:=hr
 let κ:=(algebraMap E Φ).comp ν
 let ι:=κ.comp Polynomial.C
 let x:=κ Polynomial.X
 let y:=φ (X 0)
 let v:=φ (X 1)
 let ev:=MvPolynomial.eval₂Hom (ρ.comp ι) ![ρ x,ρ y,ρ v,s]
 have hev:ev=(Polynomial.eval₂RingHom ρ s).comp (focus ι x y v):=by
  ext c
  · simp[ev,focus]
  · fin_cases c<;>simp[ev,focus]
 have hq:ev Q≠0:=by rw[hev];exact hQ
 have hV:ρ (φ (X 2))=ev P/ev Q:=by
  rw[eq_div_iff hq,hev]
  exact Eq.symm hP
 have hw:ρ (φ (X 3))=ev (Ray.chartJetFull P Q)/ev Q^3:=by
  rw[eq_div_iff (pow_ne_zero _ hq),hev]
  exact Eq.symm hW
 refine⟨K,hK,ρ.comp ι,ρ x,ρ y,ρ v,s,?_,hq,?_⟩
 · exact generic_param (P:=P) (Q:=Q) (coeffs ν L) (time ν L)
    (y₀ L φ hy) (v₀ L φ hv) (evaluation ν L hy hv hi hν) ρ s _ ht hV
 · change MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (ρ.comp ι) (ρ x))
    ![ρ y,ρ v,ev P/ev Q,ev (Ray.chartJetFull P Q)/ev Q^3] R=0
   rw[←hV,←hw]
   have hmap:MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (ρ.comp ι) (ρ x))
     ![ρ y,ρ v,ρ (φ (X 2)),ρ (φ (X 3))] =
     ρ.comp (φ.toRingHom.comp (MvPolynomial.map ν)):=by
    ext c
    · simp[ι,κ]
    · simp[x,κ]
    · fin_cases c<;>simp[y,v]
   rw[hmap,RingHom.comp_apply,RingHom.comp_apply]
   have hR:=(hker R).mpr dvd_rfl
   exact(congrArg ρ hR).trans (map_zero ρ)


end Aster71.Plane.QuadTaylor
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial Aster71.Plane.Quad
variable{k S:Type} [Field k][CommRing S]
variable{P Q:Form k}{H:MvPolynomial (Fin 4) (Polynomial k)}
private def seed:Polynomial k →+* Form k:=
 Polynomial.eval₂RingHom C (X 0)

def part(H:MvPolynomial (Fin 4) (Polynomial k))(i j:ℕ):Form k:=
 ∑d∈H.support,if d 2=i∧d 3=j then
  seed (H.coeff d)*X 1^d 0*X 2^d 1 else 0

def image(ω:Form k →+* S)(V W:S):
  MvPolynomial (Fin 4) (Polynomial k) →+* S:=
 eval₂Hom (Polynomial.eval₂RingHom (ω.comp C) (ω (X 0))) ![ω (X 1),ω (X 2),V,W]

private theorem term_weight(hw:weightedTotalDegree Fin.val H≤7)
  {d:Fin 4 →₀ ℕ}(hd:d∈H.support):d 1+2*d 2+3*d 3≤7:=by
 have h:Finsupp.weight Fin.val d≤7:=
  (Finset.le_sup (f:=Finsupp.weight Fin.val) hd).trans hw
 rw[Finsupp.weight_eq_sum] at h
 simp[Fin.sum_univ_succ,smul_eq_mul] at h
 omega

theorem expand(hw:weightedTotalDegree Fin.val H≤7)(ω:Form k →+* S)(V W:S):
  image ω V W H=ω (part H 0 2)*W^2 +
   (ω (part H 2 1)*V^2+ω (part H 1 1)*V+ω (part H 0 1))*W +
   (ω (part H 3 0)*V^3+ω (part H 2 0)*V^2+ω (part H 1 0)*V+ω (part H 0 0)):=by
 have he:ω.comp seed=Polynomial.eval₂RingHom (ω.comp C) (ω (X 0)):=by
  ext c<;>simp[seed]
 conv_lhs=>rw[H.as_sum,map_sum]
 simp only[part,map_sum,Finset.sum_mul,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun d hd=> ?_
 have ht:=term_weight hw hd
 have hc:(d 2=0∧d 3=2)∨(d 2=2∧d 3=1)∨(d 2=1∧d 3=1) ∨
   (d 2=0∧d 3=1)∨(d 2=3∧d 3=0)∨(d 2=2∧d 3=0) ∨
   (d 2=1∧d 3=0)∨(d 2=0∧d 3=0):=by omega
 rw[image,eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four,←he,RingHom.comp_apply]
 rcases hc with ⟨h,l⟩|⟨h,l⟩|⟨h,l⟩|⟨h,l⟩|⟨h,l⟩|⟨h,l⟩|⟨h,l⟩|⟨h,l⟩ <;>
  simp[h,l,mul_assoc]

def cleared(P Q:Form k)(H:MvPolynomial (Fin 4) (Polynomial k)):Form k:=
 let J:=Ray.chartJetFull P Q
 part H 0 2*J^2 +
  (part H 2 1*P^2+part H 1 1*P*Q+part H 0 1*Q^2)*Q*J +
  (part H 3 0*P^3+part H 2 0*P^2*Q+part H 1 0*P*Q^2+part H 0 0*Q^3)*Q^3

theorem image_cleared(hw:weightedTotalDegree Fin.val H≤7)(ω:Form k →+* S)
  (V W:S)(hV:ω P=ω Q*V)(hW:ω (Ray.chartJetFull P Q)=ω Q^3*W):
  ω (cleared P Q H)=(ω Q)^6*image ω V W H:=by
 rw[expand hw ω V W]
 simp only[cleared,map_add,map_mul,map_pow,hV,hW]
 ring

theorem cleared_eq_zero(h:FormalFlow P Q H)(hw:weightedTotalDegree Fin.val H≤7):
  cleared P Q H=0:=by
 obtain⟨K,_,ι,x,y,v,s,hi,hq,he⟩:=h
 let ω:=eval₂Hom ι ![x,y,v,s]
 let V:=ω P/ω Q
 let W:=ω (Ray.chartJetFull P Q)/(ω Q)^3
 have hv:ω P=ω Q*V:=(mul_div_cancel₀ (ω P) hq).symm
 have hj:ω (Ray.chartJetFull P Q)=ω Q^3*W:=
  (mul_div_cancel₀ _ (pow_ne_zero 3 hq)).symm
 have hι:ω.comp C=ι:=by ext c;simp[ω]
 have hi':image ω V W H=0:=by
  unfold image
  rw[hι]
  simp only[ω,eval₂Hom_X',Matrix.cons_val_zero,Matrix.cons_val_one,
   Matrix.cons_val_succ]
  exact he
 apply hi
 change ω (cleared P Q H)=ω 0
 rw[image_cleared hw ω V W hv hj,hi',map_zero,mul_zero]

theorem specialize[IsDomain S](h:FormalFlow P Q H)
  (hw:weightedTotalDegree Fin.val H≤7)(ω:Form k →+* S)
  (V W:S)(hQ:ω Q≠0)(hV:ω P=ω Q*V)
  (hW:ω (Ray.chartJetFull P Q)=ω Q^3*W):
  image ω V W H=0:=by
 have h':=image_cleared hw ω V W hV hW
 rw[h.cleared_eq_zero hw,map_zero] at h'
 exact(mul_eq_zero.mp h'.symm).resolve_left (pow_ne_zero _ hQ)

private theorem seed_degree(t:Fin 4)(ht:t≠0)(c:Polynomial k):
  degreeOf t (seed c)≤0:=by
 induction c using Polynomial.induction_on' with
 | add a b ha hb=>
  rw[map_add]
  exact(degreeOf_add_le _ _ _).trans (max_le ha hb)
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial]
  have hC:seed (Polynomial.C a)=C a:=by simp[seed]
  have hX:seed (Polynomial.X:Polynomial k)=X 0:=by simp[seed]
  rw[map_mul,map_pow,hC,hX]
  refine(degreeOf_mul_le t (C a) (X 0^n)).trans ((Nat.add_le_add (Nat.le_refl _)
   (degreeOf_pow_le t _ _)).trans ?_)
  simp[degreeOf_X,ht]

private theorem term_degree(t:Fin 4)(ht:t≠0)(ht':t≠1)(c:Polynomial k)
  (a b:ℕ):degreeOf t (seed c*X 1^a*X 2^b)≤ if t=2 then b else 0:=by
 refine(degreeOf_mul_le t _ _).trans ((Nat.add_le_add ((degreeOf_mul_le t _ _).trans
  (Nat.add_le_add (seed_degree t ht c) (degreeOf_pow_le t _ _)))
  (degreeOf_pow_le t _ _)).trans ?_)
 by_cases h:t=2<;>simp[degreeOf_X,ht',h]

theorem part_free(H:MvPolynomial (Fin 4) (Polynomial k))(i j:ℕ):
  degreeOf 3 (part H i j)=0:=by
 apply Nat.eq_zero_of_le_zero
 refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd=> ?_)
 split
 · exact(term_degree 3 (by decide) (by decide) _ _ _).trans (by simp)
 · simp

theorem part_degree(hw:weightedTotalDegree Fin.val H≤7){i j:ℕ}
  (hp:part H i j≠0):degreeOf 2 (part H i j)+2*i+3*j≤7:=by
 have hij:2*i+3*j≤7:=by
  by_contra hm
  apply hp
  exact Finset.sum_eq_zero fun d hd=>if_neg (by have:=term_weight hw hd;omega)
 suffices degreeOf 2 (part H i j)≤7-2*i-3*j by omega
 refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd=> ?_)
 split
 · refine(term_degree 2 (by decide) (by decide) _ _ _).trans ?_
   simp
   have:=term_weight hw hd
   omega
 · simp

theorem part_pderiv(H:MvPolynomial (Fin 4) (Polynomial k))(i j:ℕ):
  pderiv 3 (part H i j)=0:=
 pderiv_eq_zero_of_notMem_vars fun h=>mem_vars_iff_degreeOf_ne_zero.mp h (part_free H i j)

theorem degree_part_y(hd:H.totalDegree≤18)(i j:ℕ):
  degreeOf 1 (part H i j)≤18:=by
 refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hm=> ?_)
 split
 · have hy:=(le_degreeOf_of_mem_support 0 hm).trans ((degreeOf_le_totalDegree ..).trans hd)
   refine(degreeOf_mul_le ..).trans ((Nat.add_le_add ((degreeOf_mul_le ..).trans
    (Nat.add_le_add (seed_degree 1 (by decide) _) (degreeOf_pow_le ..)))
    (degreeOf_pow_le ..)).trans ?_)
   simpa[degreeOf_X] using hy
 · simp


theorem scaled(h:FormalFlow P Q H)(hw:weightedTotalDegree Fin.val H≤7)
  (ω:Form k →+* S):
  let p:=ω P
  let q:=ω Q
  let J:=ω (Ray.chartJetFull P Q)
  let M:=ω (pderiv 3 P)*q-p*ω (pderiv 3 Q)
  let Z:=ω (pderiv 3 (Ray.chartJetFull P Q))*q-3*J*ω (pderiv 3 Q)
  let E:=ω (part H 0 2)
  let B₂:=ω (part H 2 1)
  let B₁:=ω (part H 1 1)
  let B₀:=ω (part H 0 1)
  let C₃:=ω (part H 3 0)
  let C₂:=ω (part H 2 0)
  let C₁:=ω (part H 1 0)
  let C₀:=ω (part H 0 0)
  let B:=B₂*p^2+B₁*p*q+B₀*q^2
  let D:=C₃*p^3+C₂*p^2*q+C₁*p*q^2+C₀*q^3
  E*J^2+B*q*J+D*q^3=0 ∧
   ((2*B₂*p+B₁*q)*J*q+(3*C₃*p^2+2*C₂*p*q+C₁*q^2)*q^3)*M +
    (2*E*J+B*q)*Z=0:=by
 have h₀:ω (cleared P Q H)=0:=by rw[h.cleared_eq_zero hw,map_zero]
 have h₁:ω (pderiv 3 (cleared P Q H))=0:=by
  rw[h.cleared_eq_zero hw,map_zero,map_zero]
 simp only[cleared,map_mul,map_pow,map_add] at h₀
 simp only[cleared,pderiv_mul,pderiv_pow,part_pderiv,map_mul,map_add,map_pow,
  map_zero,map_natCast] at h₁
 norm_num at h₁
 refine⟨h₀,?_⟩
 linear_combination ω Q*h₁-6*ω (pderiv 3 Q)*h₀

private def tangent{R:Type} [CommRing R]
  (f:MvPolynomial (Fin 4) R →+* S)(a b:S):
  MvPolynomial (Fin 4) R →+* TrivSqZeroExt S S where
 toFun t:=(f t,f (pderiv 2 t)*a+f (pderiv 3 t)*b)
 map_one':=by apply TrivSqZeroExt.ext<;>simp[pderiv_one]
 map_zero':=by apply TrivSqZeroExt.ext<;>simp
 map_add':=by
  intro x y
  apply TrivSqZeroExt.ext<;>simp<;>ring
 map_mul':=by
  intro x y
  apply TrivSqZeroExt.ext<;>simp[pderiv_mul,smul_eq_mul]<;>ring

private theorem tangent_fst{R:Type} [CommRing R]
  (f:MvPolynomial (Fin 4) R →+* S)(a b:S)(t:MvPolynomial (Fin 4) R):
  (tangent f a b t).fst=f t:=rfl

private theorem tangent_snd{R:Type} [CommRing R]
  (f:MvPolynomial (Fin 4) R →+* S)(a b:S)(t:MvPolynomial (Fin 4) R):
  (tangent f a b t).snd=f (pderiv 2 t)*a+f (pderiv 3 t)*b:=rfl

private theorem image_tangent(ω:Form k →+* S)(V W a b t:S):
  image (tangent ω 0 t) (V,a) (W,b)=tangent (image ω V W) a b:=by
 ext c
 all_goals first
  | (simp[image,tangent_fst,tangent_snd,pderiv_C,Pi.single_apply];done)
  | (fin_cases c<;>simp[image,tangent_fst,tangent_snd,pderiv_C,Pi.single_apply])

theorem slope[IsDomain S](h:FormalFlow P Q H)(hw:weightedTotalDegree Fin.val H≤7)
  (ω:Form k →+* S)(V W:S)(hQ:ω Q≠0)(hV:ω P=ω Q*V)
  (hW:ω (Ray.chartJetFull P Q)=ω Q^3*W):
  image ω V W (pderiv 2 H)*(ω Q)^2*(ω (pderiv 3 P)-V*ω (pderiv 3 Q)) +
  image ω V W (pderiv 3 H)*(ω (pderiv 3 (Ray.chartJetFull P Q)) -
   3*W*(ω Q)^2*ω (pderiv 3 Q))=0:=by
 let a:=(ω Q)^2*(ω (pderiv 3 P)-V*ω (pderiv 3 Q))
 let b:=ω (pderiv 3 (Ray.chartJetFull P Q))-3*W*(ω Q)^2*ω (pderiv 3 Q)
 let φ:=tangent ω 0 ((ω Q)^3)
 let vj:TrivSqZeroExt S S:=(V,a)
 let wj:TrivSqZeroExt S S:=(W,b)
 have hp:φ P=φ Q*vj:=by
  apply TrivSqZeroExt.ext <;>
   simp[φ,vj,wj,tangent_fst,tangent_snd,smul_eq_mul,hV,a]<;>ring
 have hj:φ (Ray.chartJetFull P Q)=φ Q^3*wj:=by
  apply TrivSqZeroExt.ext <;>
   simp[φ,vj,wj,tangent_fst,tangent_snd,smul_eq_mul,hW,b,pow_succ]<;>ring
 have he:=image_cleared hw φ (V,a) (W,b) hp hj
 rw[h.cleared_eq_zero hw,map_zero,image_tangent] at he
 have hs:=congrArg TrivSqZeroExt.snd he
 simp only[TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_mul,TrivSqZeroExt.fst_pow,
  tangent_fst,tangent_snd,h.specialize hw ω V W hQ hV hW] at hs
 have hk:(ω Q)^6*(image ω V W (pderiv 2 H)*a+image ω V W (pderiv 3 H)*b)=0:=by
  simpa[φ,tangent_fst,smul_eq_mul] using hs.symm
 simpa only[a,b,mul_assoc] using (mul_eq_zero.mp hk).resolve_left (pow_ne_zero _ hQ)


end Aster71.Plane.QuadTaylor.FormalFlow
end
