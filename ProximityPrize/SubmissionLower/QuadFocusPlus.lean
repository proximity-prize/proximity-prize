import ProximityPrize.SubmissionLower.QuadOrbit
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import ProximityPrize.SubmissionLower.QuadRayRing
import Mathlib.RingTheory.AdjoinRoot
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Quad
set_option backward.isDefEq.respectTransparency false
section
open Polynomial Submodule Module
variable{Φ:Type} [Field Φ]{U V P Q R S T:Polynomial Φ}
set_option maxHeartbeats 360000
set_option maxRecDepth 6500
def layers(U V:Polynomial Φ)(n:ℕ):Submodule Φ (Polynomial Φ):=
 span Φ (Set.range (fun i:Fin (n+1)=>U^(n-i.val)*V^i.val))

theorem in_layers(n i:ℕ)(hi:i≤n):
  U^(n-i)*V^i∈layers U V n:=subset_span ⟨⟨i,by omega⟩,rfl⟩

theorem Pencil.layer(hp:Pencil U V P):P∈layers U V 2:=by
 obtain⟨a,b,c,rfl⟩:=hp
 have h0:U^2∈layers U V 2:=by
  simpa using in_layers (U:=U) (V:=V) 2 0 (by decide)
 have h1:U*V∈layers U V 2:=by
  simpa using in_layers (U:=U) (V:=V) 2 1 (by decide)
 have h2:V^2∈layers U V 2:=by
  simpa using in_layers (U:=U) (V:=V) 2 2 (by decide)
 rw[mul_assoc (C b),C_mul',C_mul',C_mul']
 exact add_mem (add_mem (smul_mem _ _ h0) (smul_mem _ _ h1)) (smul_mem _ _ h2)

theorem mul_layers{m n:ℕ}(hp:P∈layers U V m)(hq:Q∈layers U V n):
  P*Q∈layers U V (m+n):=by
 unfold layers at hp hq
 refine span_induction₂ (p:=fun x y _ _=>x*y∈layers U V (m+n))
  ?_ (by simp) (by simp) ?_ ?_ ?_ ?_ hp hq
 · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
   rw[mul_mul_mul_comm,←pow_add,←pow_add,show m-i.val+(n-j.val)=m+n-(i.val+j.val) by omega]
   exact in_layers _ _ (by omega)
 · intros x y z _ _ _ hx hy
   rw[add_mul]
   exact add_mem hx hy
 · intros x y z _ _ _ hy hz
   rw[mul_add]
   exact add_mem hy hz
 · intros a x y _ _ h
   rw[smul_mul_assoc]
   exact smul_mem _ _ h
 · intros a x y _ _ h
   rw[mul_smul_comm]
   exact smul_mem _ _ h

theorem layers_le{n:ℕ}{u:Fin (n+1)→ Polynomial Φ}
  (hu:LinearIndependent Φ u)(hx:∀i,u i∈layers U V n):
  layers U V n≤ span Φ (Set.range u):=by
 have h:span Φ (Set.range u)≤layers U V n:=by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact hx i
 unfold layers at *
 letI:=FiniteDimensional.span_of_finite Φ (Set.finite_range (fun i:Fin (n+1)=>U^(n-i.val)*V^i.val))
 exact(eq_of_le_of_finrank_le h ((finrank_range_le_card _).trans_eq
  (linearIndependent_iff_card_eq_finrank_span.mp hu))).ge


def pair₅(P Q R:Polynomial Φ):Fin 5→ Polynomial Φ:=
 ![Q^2,Q*P,P^2,Q*R,P*R]

def pair₇(P Q R:Polynomial Φ):Fin 7→ Polynomial Φ:=
 ![Q^3,Q^2*P,Q*P^2,P^3,Q^2*R,Q*P*R,P^2*R]

theorem span_five(hp:Pencil U V P)(hq:Pencil U V Q)(hr:Pencil U V R)
  (hi:LinearIndependent Φ (pair₅ P Q R)):
  R^2∈span Φ (Set.range (pair₅ P Q R)):=by
 refine layers_le (U:=U) (V:=V) (n:=4) hi ?_ ?_
 · intro i
   fin_cases i
   · change Q^2∈_;rw[sq];exact mul_layers (m:=2) (n:=2) hq.layer hq.layer
   · exact mul_layers (m:=2) (n:=2) hq.layer hp.layer
   · change P^2∈_;rw[sq];exact mul_layers (m:=2) (n:=2) hp.layer hp.layer
   · exact mul_layers (m:=2) (n:=2) hq.layer hr.layer
   · exact mul_layers (m:=2) (n:=2) hp.layer hr.layer
 · rw[sq]
   exact mul_layers (m:=2) (n:=2) hr.layer hr.layer

theorem span_seven(hp:Pencil U V P)(hq:Pencil U V Q)(hr:Pencil U V R)
  (ht:T∈layers U V 6)(hi:LinearIndependent Φ (pair₇ P Q R)):
  T∈span Φ (Set.range (pair₇ P Q R)):=by
 refine layers_le (U:=U) (V:=V) (n:=6) hi ?_ ht
 have h₁:P^2∈layers U V 4:=by rw[sq];exact mul_layers (m:=2) (n:=2) hp.layer hp.layer
 have h₂:Q^2∈layers U V 4:=by rw[sq];exact mul_layers (m:=2) (n:=2) hq.layer hq.layer
 intro i
 fin_cases i
 · change Q^3∈_
   rw[pow_succ]
   exact mul_layers (m:=4) (n:=2) h₂ hq.layer
 · exact mul_layers (m:=4) (n:=2) h₂ hp.layer
 · exact mul_layers (m:=2) (n:=4) hq.layer h₁
 · change P^3∈_
   rw[pow_succ]
   exact mul_layers (m:=4) (n:=2) h₁ hp.layer
 · exact mul_layers (m:=4) (n:=2) h₂ hr.layer
 · exact mul_layers (m:=4) (n:=2) (mul_layers (m:=2) (n:=2) hq.layer hp.layer) hr.layer
 · exact mul_layers (m:=4) (n:=2) h₁ hr.layer

end
section
open MvPolynomial
variable{Φ:Type} [Field Φ]{U V:Polynomial Φ}
open Aster71.Plane.QuadTaylor Rank
variable{k:Type} [Field k]{P Q:Form k}
variable{F:Subfield Φ}{δ:Derivation ℤ Φ Φ}
  {T:Derivation ℤ (Polynomial Φ) (Polynomial Φ)}
local notation "pc" => Polynomial.C
variable{ι:k →+* Φ}{x y v a:Φ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
section
def focus(ι:k →+* Φ)(x y v:Φ):Form k →+* Polynomial Φ:=
 eval₂Hom (Polynomial.C.comp ι) ![pc x,pc y,pc v,Polynomial.X]

theorem focus_coeff
  (hc:∀c,ι c∈F)(hx:x∈F)(hy:y∈F)(hv:v∈F)
  (P:Form k)(n:ℕ):(focus ι x y v P).coeff n∈F:=by
 have hC (a:Φ) (ha:a∈F) (i:ℕ):(pc a).coeff i∈F:=by
  rw[Polynomial.coeff_C]
  split
  · exact ha
  · exact F.zero_mem
 induction P using MvPolynomial.induction_on generalizing n with
 | C a=>
  rw[focus,eval₂Hom_C,RingHom.comp_apply]
  exact hC _ (hc _) _
 | add P Q hp hq=>rw[map_add,Polynomial.coeff_add];exact F.add_mem (hp n) (hq n)
 | mul_X P i hp=>
  rw[map_mul,Polynomial.coeff_mul]
  refine F.sum_mem fun j _=>F.mul_mem (hp _) ?_
  rw[focus,eval₂Hom_X']
  fin_cases i
  · exact hC _ hx _
  · exact hC _ hy _
  · exact hC _ hv _
  · simp[Polynomial.coeff_X,apply_ite]

theorem focus_derivative(hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hc:∀c,δ (ι c)=0)(hx:δ x=1)(hy:δ y=v)(hv:δ v=a)
  (P:Form k):T (focus ι x y v P) =
    focus ι x y v (side P)+pc a*focus ι x y v (pderiv 2 P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[focus,hT,hc,side]
 | add P Q hp hq=>
  rw[map_add,map_add,hp,hq,side_add,map_add,map_add,map_add]
  ring
 | mul_X P i hp=>
  have hX (j:Fin 4):T (focus ι x y v (X j)) =
    focus ι x y v (side (X j))+pc a*focus ι x y v (pderiv 2 (X j)):=by
   fin_cases j<;>simp[focus,hT,h₀,hc,hx,hy,hv,side,pderiv_X,Pi.single_apply]
  rw[map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hp,hX]
  simp only[side,map_add,pderiv_mul,map_mul]
  ring


theorem focus_data
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hc:∀c,ι c∈F)(hx:x∈F)(hy:y∈F)(hv:v∈F)(ha:a∉F)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hδ:∀R i,(T R).coeff i=δ (R.coeff i))
  (hc₀:∀c,δ (ι c)=0)(hx₀:δ x=1)(hy₀:δ y=v)(hv₀:δ v=a)
  (hp:Pencil U V (focus ι x y v P))(hq:Pencil U V (focus ι x y v Q)):
  Pencil U V (focus ι x y v (pderiv 1 P)) ∧
   focus ι x y v (Ray.chartJet P Q)∈layers U V 6:=by
 have aux (R:Form k) (h:Pencil U V (focus ι x y v R)):
   Pencil U V (focus ι x y v (side R))∧Pencil U V (focus ι x y v (pderiv 2 R)):=by
  have hh:=h.differentiate hU hV (hδ _)
  rw[focus_derivative hT h₀ hc₀ hx₀ hy₀ hv₀] at hh
  exact Pencil.separate hU hV ha (focus_coeff hc hx hy hv _) (focus_coeff hc hx hy hv _) hh
 obtain⟨hp₀,hp₁⟩:=aux _ hp
 obtain⟨hq₀,hq₁⟩:=aux _ hq
 constructor
 · have hh:=(aux _ hp₀).2.sub (aux _ hp₁).1
   rwa[pd2_side,map_add,add_sub_cancel_left] at hh
 · have hm:=mul_layers (m:=2) (n:=2) hp.layer hq.layer
   simp only[Ray.chartJet,map_sub,map_add,map_mul,map_pow,sq]
   refine sub_mem (add_mem ?_ ?_) ?_
   · exact mul_layers (m:=4) (n:=2) (mul_layers (m:=2) (n:=2) hq.layer hq.layer) hp₀.layer
   · exact mul_layers (m:=4) (n:=2) hm hp₁.layer
   · exact mul_layers (m:=4) (n:=2) hm hq₀.layer

variable{E:Type} [Field E][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
local notation "κ" => RingHom.comp (algebraMap E Φ) (algebraMap (Polynomial k) E)

theorem focus_back(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(P:Form k):
  focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) P =
   back φ (map (algebraMap (Polynomial k) E) (restore P)):=by
 induction P using MvPolynomial.induction_on with
 | C a=>simp[focus,restore,back_C]
 | add P Q hp hq=>simp only[map_add,hp,hq]
 | mul_X P i hp=>
  rw[map_mul,map_mul,map_mul,map_mul,hp]
  cases i using Fin.cases
  · simp[focus,restore,back_C]
  · rw[show restore (X (Fin.succ _):Form k)=X _ from eval₂Hom_X' ..,map_X,back_X]
    rename_i i
    fin_cases i<;>simp[focus]

end
section
def Ranked(ι:k →+* Φ)(x y v:Φ)(P Q:Form k):Prop:=
 let ε:=focus ι x y v
 let p:=ε P
 let q:=ε Q
 let r:=ε (pderiv 1 P)
 let t:=ε (Ray.chartJet P Q)
 (LinearIndependent Φ (pair₅ p q r)→ r^2∈Submodule.span Φ (Set.range (pair₅ p q r))) ∧
 (LinearIndependent Φ (pair₇ p q r)→t∈Submodule.span Φ (Set.range (pair₇ p q r)))

variable{E:Type} [Field E][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
local notation "κ" => RingHom.comp (algebraMap E Φ) (algebraMap (Polynomial k) E)

theorem ranked_of_marked
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hc:∀c:E,algebraMap E Φ c∈F)
  (hy:φ (X 0)∈F)(hv:φ (X 1)∈F)(ha:φ (X 2)∉F)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hδ:∀R i,(T R).coeff i=δ (R.coeff i))
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hy₀:δ (φ (X 0))=φ (X 1))(hv₀:δ (φ (X 1))=φ (X 2))
  (hp:Marked φ U V P)(hq:Marked φ U V Q):
  Ranked (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) P Q:=by
 have hp':Pencil U V (focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) P):=by
  rw[focus_back];exact hp
 have hq':Pencil U V (focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) Q):=by
  rw[focus_back];exact hq
 obtain⟨hr,ht⟩:=focus_data hU hV (ι:=RingHom.comp κ pc) (fun c=>hc _)
  (x:=κ Polynomial.X) (hc _) hy hv ha hT h₀ hδ
  (fun c=>by rw[RingHom.comp_apply,hd,Polynomial.derivative_C,map_zero])
  (by rw[hd,Polynomial.derivative_X,map_one]) hy₀ hv₀ hp' hq'
 exact⟨span_five hp' hq' hr,span_seven hp' hq' hr ht⟩
end
end
end Aster71.Plane.Quad
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Ray
open Polynomial Aster71.Plane
variable{k:Type} [Field k]
def Data(P Q:Form k):Prop:=
 ∃(Φ L:Type) (_:Field Φ) (_:Field L) (ι:k →+* L) (x y v:L)
  (ν:L →+* Φ)(V W:Φ)(E B₂:L)(B D:Polynomial L),
  Function.Injective (MvPolynomial.eval₂Hom ι ![x,y,v]:
   MvPolynomial (Fin 3) k →+* L) ∧
  (∀U T:Polynomial L,eval₂ ν V U*W+eval₂ ν V T=0→U=0∧T=0) ∧
  E≠0∧B.natDegree≤2∧D.natDegree≤3∧B.coeff 2=B₂ ∧
  ν E*W^2=eval₂ ν V B*W-eval₂ ν V D ∧
  (∃A C:MvPolynomial (Fin 2) (Polynomial k),
   let M:=MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom ι x) ![y,v]
   A≠0∧MvPolynomial.degreeOf 1 A≤1∧MvPolynomial.degreeOf 1 C=0 ∧
    ∀z:L,E*z=B₂→M A*z=M C) ∧
  Quad.Ranked (ν.comp ι) (ν x) (ν y) (ν v) P Q ∧
  ∃(K:Type) (_:Field K) (ρ:Φ →+* K) (z₀:K),
   let ev:=eval₂ ρ z₀
   let M:=Quad.focus (ν.comp ι) (ν x) (ν y) (ν v)
   ev (M Q)≠0∧ev (M P)=ρ V*ev (M Q) ∧
    ev (M (chartJet P Q))=ρ W*(ev (M Q))^3

end Aster71.Plane.QuadTaylor.Ray
end
noncomputable section
namespace Aster71.Plane.Quad
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Aster71.Plane.QuadTaylor Rank
variable{Φ k E:Type} [Field Φ][Field k][Field E][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
 {P Q:Form k}{G:B E}{f:Polynomial Φ}
 {F:Subfield Φ}{δ:Derivation ℤ Φ Φ}
 {T:Derivation ℤ (Polynomial Φ) (Polynomial Φ)}
local notation "pc" => Polynomial.C
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => RingHom.comp (algebraMap E Φ) ν
local notation "μ" => focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1))
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
theorem orbit_focus(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(P:Form k):
  orbit φ (axes P)=focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) P:=by
 induction P using MvPolynomial.induction_on with
 | C a=>simp[orbit,axes,focus]
 | add P Q hp hq=>simp only[axes,map_add] at *;rw[hp,hq]
 | mul_X P i hp=>
  simp only[axes,map_mul] at *
  rw[hp,rename_X]
  fin_cases i<;>simp[orbit,focus]

theorem lower_restore(P:Form k):lower (restore P)=P:=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[restore,lower_C,insert_C]
 | add P Q hp hq=>rw[map_add,map_add,hp,hq]
 | mul_X P i hp=>
  rw[map_mul,map_mul,hp]
  cases i using Fin.cases
  · simp[restore,lower_C,insert_X]
  · simp[restore,lower_X]

theorem mk_focus_ne(hc:∀c:E,algebraMap E Φ c∈F)
  (hy:φ (X 0)∈F)(hv:φ (X 1)∈F)
  (hinj:Function.Injective (frontMap φ))
  (hm:f.Monic)(ht:¬∀i,IsAlgebraic F (f.coeff i))(hQ:Q≠0):
  AdjoinRoot.mk f (μ Q)≠0:=by
 intro h
 rw[focus_back] at h
 have hz:=back_faithful hc hy hv hinj hm ht h
 have hw:restore Q=0:=by
  apply MvPolynomial.map_injective ν (IsFractionRing.injective ..)
  rw[hz,map_zero]
 exact hQ ((lower_restore Q).symm.trans (by rw[hw,map_zero]))

def Rooted(ι:k →+* Φ)(x y v a b:Φ)(P Q:Form k):Prop:=
 ∃(K:Type) (_:Field K) (ρ:Φ →+* K) (z₀:K),
  let M:=focus ι x y v
  let ev:=Polynomial.eval₂ ρ z₀
  ev (M Q)≠0∧ev (M P)=ρ a*ev (M Q) ∧
  ev (M (Ray.chartJet P Q))=ρ b*(ev (M Q))^3

theorem mk_is_eval(f:Polynomial Φ)[Fact (Irreducible f)]:
  Polynomial.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) =
   (AdjoinRoot.mk f:Polynomial Φ→ AdjoinRoot f):=by
 have he:Polynomial.eval₂RingHom (AdjoinRoot.of f) (AdjoinRoot.root f)=AdjoinRoot.mk f:=by
  ext
  · rename_i x
    change Polynomial.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) (pc x)=AdjoinRoot.of f x
    rw[Polynomial.eval₂_C]
  · change Polynomial.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) Polynomial.X=AdjoinRoot.root f
    rw[Polynomial.eval₂_X]
 exact congrArg DFunLike.coe he

theorem rooted_of_aligned(h:Aligned φ G P Q)
  (hc:∀c:E,algebraMap E Φ c∈F)
  (hy:φ (X 0)∈F)(hv:φ (X 1)∈F)
  (hinj:Function.Injective (frontMap φ))
  (hm:f.Monic)(ht:¬∀i,IsAlgebraic F (f.coeff i))(hi:Irreducible f)
  (hs:f∣G.map (frontMap φ))(hf:T f=0)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hy₀:δ (φ (X 0))=φ (X 1))(hv₀:δ (φ (X 1))=φ (X 2))
  (hw₀:δ (φ (X 2))=φ (X 3))(hQ:Q≠0)(hdeg:Q.degreeOf 2=0):
  Rooted (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1))
   (φ (X 2)) (φ (X 3)) P Q:=by
 letI:Fact (Irreducible f):=⟨hi⟩
 refine⟨AdjoinRoot f,inferInstance,AdjoinRoot.of f,AdjoinRoot.root f,?_⟩
 dsimp only
 rw[mk_is_eval]
 refine⟨mk_focus_ne hc hy hv hinj hm ht hQ,?_⟩
 have hq:pderiv 2 Q=0:=
  pderiv_eq_zero_of_notMem_vars (fun h'=>mem_vars_iff_degreeOf_ne_zero.mp h' hdeg)
 have hh:f∣μ Q*pc (φ (X 2))-μ P:=by
  obtain⟨a,_,he⟩:=h
  rw[baseRow,map_sub,map_mul,orbit_focus,orbit_focus,
   show orbit φ (X 4:Six k)=pc (φ (X 2)) from by simp[orbit]] at he
  rw[he]
  exact dvd_mul_of_dvd_right hs _
 have hh':f∣T (μ Q*pc (φ (X 2))-μ P):=by
  obtain⟨g,hg⟩:=hh
  rw[hg,Derivation.leibniz,hf,smul_zero,add_zero,smul_eq_mul]
  exact dvd_mul_right ..
 have e₀:=AdjoinRoot.mk_eq_zero.mpr hh
 have e₁:=AdjoinRoot.mk_eq_zero.mpr hh'
 have hd' (R:Form k):=focus_derivative (ι:=RingHom.comp κ pc)
  (x:=κ Polynomial.X) hT h₀
  (fun c=>by rw[RingHom.comp_apply,hd,Polynomial.derivative_C,map_zero])
  (by rw[hd,Polynomial.derivative_X,map_one]) hy₀ hv₀ R
 rw[map_sub,map_mul,sub_eq_zero] at e₀
 rw[map_sub,Derivation.leibniz,hT,hw₀,hd',hd',hq,map_zero,mul_zero,add_zero,
  smul_eq_mul,smul_eq_mul] at e₁
 simp only[map_sub,map_mul,map_add] at e₁
 constructor
 · rw[←e₀,mul_comm];rfl
 · change AdjoinRoot.mk f (μ (Ray.chartJet P Q)) =
    AdjoinRoot.mk f (pc (φ (X 3)))*(AdjoinRoot.mk f (μ Q))^3
   simp only[Ray.chartJet,map_sub,map_mul,map_add,map_pow,←e₀]
   linear_combination -(AdjoinRoot.mk f (μ Q))^2*e₁

end Aster71.Plane.Quad
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Plane.QuadTaylor.Ray
open MvPolynomial
def chartJetFull{k:Type} [Field k](P Q:Form k):Form k:=
 chartJet P Q-P^2*pderiv 2 Q
end Aster71.Plane.QuadTaylor.Ray

namespace Aster71.Plane.Quad
open MvPolynomial
variable{Φ:Type} [Field Φ]{U V:Polynomial Φ}

open Aster71.Plane.QuadTaylor Rank
variable{k:Type} [Field k]{P Q:Form k}
variable{F:Subfield Φ}{δ:Derivation ℤ Φ Φ}
  {T:Derivation ℤ (Polynomial Φ) (Polynomial Φ)}
local notation "pc" => Polynomial.C
variable{ι:k →+* Φ}{x y v a:Φ}


theorem focus_data_full
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hc:∀c,ι c∈F)(hx:x∈F)(hy:y∈F)(hv:v∈F)(ha:a∉F)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hδ:∀R i,(T R).coeff i=δ (R.coeff i))
  (hc₀:∀c,δ (ι c)=0)(hx₀:δ x=1)(hy₀:δ y=v)(hv₀:δ v=a)
  (hp:Pencil U V (focus ι x y v P))(hq:Pencil U V (focus ι x y v Q)):
  Pencil U V (focus ι x y v (pderiv 1 P)) ∧
   focus ι x y v (Ray.chartJetFull P Q)∈layers U V 6:=by
 obtain⟨hr,ht⟩:=focus_data hU hV hc hx hy hv ha hT h₀ hδ hc₀ hx₀ hy₀ hv₀ hp hq
 have hq₂:=hq.differentiate hU hV (hδ _)
 rw[focus_derivative hT h₀ hc₀ hx₀ hy₀ hv₀] at hq₂
 have hq':=(Pencil.separate hU hV ha (focus_coeff hc hx hy hv _)
  (focus_coeff hc hx hy hv _) hq₂).2
 refine⟨hr,?_⟩
 rw[Ray.chartJetFull,map_sub,map_mul,map_pow,sq]
 exact sub_mem ht (mul_layers (m:=4) (n:=2) (mul_layers (m:=2) (n:=2) hp.layer hp.layer) hq'.layer)

def RankedFull(ι:k →+* Φ)(x y v:Φ)(P Q:Form k):Prop:=
 let ε:=focus ι x y v
 let p:=ε P
 let q:=ε Q
 let r:=ε (pderiv 1 P)
 let t:=ε (Ray.chartJetFull P Q)
 (LinearIndependent Φ (pair₅ p q r)→ r^2∈Submodule.span Φ (Set.range (pair₅ p q r))) ∧
 (LinearIndependent Φ (pair₇ p q r)→t∈Submodule.span Φ (Set.range (pair₇ p q r)))

variable{E:Type} [Field E][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
local notation "κ" => RingHom.comp (algebraMap E Φ) (algebraMap (Polynomial k) E)

theorem ranked_full_of_marked
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hc:∀c:E,algebraMap E Φ c∈F)
  (hy:φ (X 0)∈F)(hv:φ (X 1)∈F)(ha:φ (X 2)∉F)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hδ:∀R i,(T R).coeff i=δ (R.coeff i))
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hy₀:δ (φ (X 0))=φ (X 1))(hv₀:δ (φ (X 1))=φ (X 2))
  (hp:Marked φ U V P)(hq:Marked φ U V Q):
  RankedFull (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) P Q:=by
 have hp':Pencil U V (focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) P):=by
  rw[focus_back];exact hp
 have hq':Pencil U V (focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) Q):=by
  rw[focus_back];exact hq
 obtain⟨hr,ht⟩:=focus_data_full hU hV (ι:=RingHom.comp κ pc) (fun c=>hc _)
  (x:=κ Polynomial.X) (hc _) hy hv ha hT h₀ hδ
  (fun c=>by rw[RingHom.comp_apply,hd,Polynomial.derivative_C,map_zero])
  (by rw[hd,Polynomial.derivative_X,map_one]) hy₀ hv₀ hp' hq'
 exact⟨span_five hp' hq' hr,span_seven hp' hq' hr ht⟩
variable{G:B E}{f:Polynomial Φ}
local notation "μ" => focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1))

def RootedFull(ι:k →+* Φ)(x y v a b:Φ)(P Q:Form k):Prop:=
 ∃(K:Type) (_:Field K) (ρ:Φ →+* K) (z₀:K),
  let M:=focus ι x y v
  let ev:=Polynomial.eval₂ ρ z₀
  ev (M Q)≠0∧ev (M P)=ρ a*ev (M Q) ∧
  ev (M (Ray.chartJetFull P Q))=ρ b*(ev (M Q))^3

theorem rooted_full_of_aligned(h:Aligned φ G P Q)
  (hc:∀c:E,algebraMap E Φ c∈F)
  (hy:φ (X 0)∈F)(hv:φ (X 1)∈F)
  (hinj:Function.Injective (frontMap φ))
  (hm:f.Monic)(ht:¬∀i,IsAlgebraic F (f.coeff i))(hi:Irreducible f)
  (hs:f∣G.map (frontMap φ))(hf:T f=0)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hy₀:δ (φ (X 0))=φ (X 1))(hv₀:δ (φ (X 1))=φ (X 2))
  (hw₀:δ (φ (X 2))=φ (X 3))(hQ:Q≠0):
  RootedFull (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1))
   (φ (X 2)) (φ (X 3)) P Q:=by
 letI:Fact (Irreducible f):=⟨hi⟩
 refine⟨AdjoinRoot f,inferInstance,AdjoinRoot.of f,AdjoinRoot.root f,?_⟩
 dsimp only
 rw[mk_is_eval]
 refine⟨mk_focus_ne hc hy hv hinj hm ht hQ,?_⟩
 have hh:f∣μ Q*pc (φ (X 2))-μ P:=by
  obtain⟨a,_,he⟩:=h
  rw[baseRow,map_sub,map_mul,orbit_focus,orbit_focus,
   show orbit φ (X 4:Six k)=pc (φ (X 2)) from by simp[orbit]] at he
  rw[he]
  exact dvd_mul_of_dvd_right hs _
 have hh':f∣T (μ Q*pc (φ (X 2))-μ P):=by
  obtain⟨g,hg⟩:=hh
  rw[hg,Derivation.leibniz,hf,smul_zero,add_zero,smul_eq_mul]
  exact dvd_mul_right ..
 have e₀:=AdjoinRoot.mk_eq_zero.mpr hh
 have e₁:=AdjoinRoot.mk_eq_zero.mpr hh'
 have hd' (R:Form k):=focus_derivative (ι:=RingHom.comp κ pc)
  (x:=κ Polynomial.X) hT h₀
  (fun c=>by rw[RingHom.comp_apply,hd,Polynomial.derivative_C,map_zero])
  (by rw[hd,Polynomial.derivative_X,map_one]) hy₀ hv₀ R
 rw[map_sub,map_mul,sub_eq_zero] at e₀
 rw[map_sub,Derivation.leibniz,hT,hw₀,hd',hd',
  smul_eq_mul,smul_eq_mul] at e₁
 simp only[map_sub,map_mul,map_add] at e₁
 constructor
 · rw[←e₀,mul_comm];rfl
 · change AdjoinRoot.mk f (μ (Ray.chartJetFull P Q)) =
    AdjoinRoot.mk f (pc (φ (X 3)))*(AdjoinRoot.mk f (μ Q))^3
   simp only[Ray.chartJetFull,Ray.chartJet,map_sub,map_mul,map_add,map_pow,←e₀]
   linear_combination -(AdjoinRoot.mk f (μ Q))^2*e₁

end Aster71.Plane.Quad
end
