-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.BendRows
import Mathlib.RingTheory.Polynomial.Resultant.Basic
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
section
section
/-! Divided differences in the last coordinate and the separant at a smooth sample. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Z₀:Polynomial k}{y₀ y₁:Coord→MvPolynomial Coord E}
 {ψ:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E}
 {u₀:MvPolynomial Coord E}{Φ:Type} [Field Φ]
 {φ:MvPolynomial Coord E →+* Φ}
variable{σ₀:ahI k →+* MvPolynomial Coord E}
theorem aNn(hc:∀a,σ₀ (cc a)=CE (ν a))(hu:eval (point E P) u₀=0)
  (ht:∀i,σ₀ (xx i)=XE i+toE (pderiv 3 (xx i))*u₀)(F:ahI k):
  ∃U:MvPolynomial Coord E,σ₀ F=toE F+U*u₀ ∧
   eval (point E P) U=eval (point E P) (toE (pderiv 3 F)):=by
 induction F using MvPolynomial.induction_on with
 | C p=>exact⟨0,by simp[hc],by simp⟩
 | add F G h₁ h₂=>
  obtain⟨U,hU,eU⟩:=h₁
  obtain⟨V,hV,eV⟩:=h₂
  refine⟨U+V,?_,?_⟩
  · rw[map_add,map_add,hU,hV,add_mul,add_add_add_comm]
  simp only[map_add,eU,eV]
 | mul_X F i ih=>
  obtain⟨U,hU,eU⟩:=ih
  refine⟨U*XE i+σ₀ F*toE (pderiv 3 (xx i)),?_,?_⟩
  · rw[map_mul,map_mul,map_X,ht,hU]
    ring
  simp only[pderiv_mul,map_add,map_mul,map_X,eU,hU,hu,mul_zero,add_zero]
theorem transfer(hc:∀a,σ₀ (cc a)=CE (ν a))(hu:eval (point E P) u₀=0)
  (ht:∀i,σ₀ (xx i)=XE i+toE (pderiv 3 (xx i))*u₀)
  (hreg:eval (state P) (pderiv 3 H)≠0)(hφ:φ (toE H)=0)
  (hh:σ₀ H∈afE (point E P) n)(hf:σ₀ F∈afE (point E P) n):
  ajV φ (point E P) n (toE F):=by
 obtain⟨U,hU,eU⟩:=aNn hc hu ht H
 obtain⟨V,hV,_⟩:=aNn hc hu ht F
 have hs:ajV φ (point E P) n (U*u₀):=by
  rw[eq_sub_of_add_eq' hU.symm]
  exact Ideal.sub_mem _ (Ideal.mem_sup_right hh) (Ideal.mem_sup_left (RingHom.mem_ker.mpr hφ))
 have hx:=hs.cancel (show eval (point E P) U≠0 by rw[eU];exact mt aK2.mp hreg)
 rw[eq_sub_of_add_eq hV.symm]
 exact Ideal.sub_mem _ (Ideal.mem_sup_right hf) (Ideal.mul_mem_left _ _ hx)
end aaa.aeV
end
end
section
/-! Vanishing on the corrected chart becomes intrinsic order on the hypersurface. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Z₀:Polynomial k}{y₀ y₁:Coord→MvPolynomial Coord E}
 {ψ:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E}
 {u₀:MvPolynomial Coord E}{Φ:Type} [Field Φ]
 {φ:MvPolynomial Coord E →+* Φ}
variable{δ ε γ:ℕ}
theorem Lift.aM0[CharP k 2130706433]
  (hl:Lift P Z₀ W H γ g p n A Q)(hz:Z₀≠0)
  (hreg:eval (state P) (pderiv 3 H)≠0)(hφ:φ (toE H)=0)
  (hf:aLr (n+1) (aeval (aLC P Z₀ A W Q) F)):
  ajV φ (point E P) (n+1) (toE F):=by
 obtain⟨ψ,hψ,ht⟩:=aMa (E:=E) hz hl.ne P
 let u₀:=ψ (toE (cc W*Q))
 let σ₀:ahI k →+* MvPolynomial Coord E:=
  ψ.toRingHom.comp ((toE).comp (aeval (aLC P Z₀ A W Q)).toRingHom)
 have hu:u₀∈afE (point E P) 1:=
  hψ _ _ ((aLG.mpr hl.zero).left _)
 rw[afF,aeval_eq_eval] at hu
 refine transfer (σ₀:=σ₀) ?_ hu ?_ hreg hφ (hψ _ _ hl.depth) (hψ _ _ hf)
 · intro a
   change ψ (toE (aeval (aLC P Z₀ A W Q) (cc a)))=_
   rw[aeval_C,algebraMap_eq,map_C,algHom_C,algebraMap_eq]
 intro i
 change ψ (toE (aeval (aLC P Z₀ A W Q) (xx i)))=_
 rw[aeval_X,aLC]
 fin_cases i<;>simp[raise,pderiv_X,ht,u₀]
end aaa.aeV
end
end
section
/-! Weighted contact in the label chart and the jet chart at a regular sample. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open aab
variable{v₀:Coord→ahI k}{T:ahJ k}{S:ajz k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem aMV(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈axa (aKo pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b) H l a w d b r)
  (hb:b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:ε*j≤e):
  ajV φ.toRingHom (point E P) (j+1) (toE (aHC z i T)):=by
 obtain⟨A,Q,hl⟩:=ctx.lift hh he j
 refine hl.aM0 hz ctx.regular hφ (aLF.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.cancel hl hd hz' hs hc hr hp hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left ε hu).trans h₂)
end Hit
theorem aMX(φ:MvPolynomial Coord E →ₐ[E] Φ)(T:ahJ k)(z:k)(i:ℕ):
  (Polynomial.taylor (algebraMap E Φ (ν (Polynomial.C z))) (project k φ T)).coeff i=
   φ (toE (aHC z i T)):=by
 have h:aLA k φ (cc (Polynomial.C z))=algebraMap E Φ (ν (Polynomial.C z)):=by
  rw[aLA,RingHom.comp_apply,map_C]
  exact φ.commutes _
 rw[←h,aIg]
 have hx:=(show((Polynomial.taylor (cc (Polynomial.C z)) T).map (aLA k φ)).coeff i =
  aLA k φ ((Polynomial.taylor (cc (Polynomial.C z)) T).coeff i)
   from Polynomial.coeff_map ..)
 rw[Polynomial.map_taylor] at hx
 exact hx
end aaa.aeV
end
end
section
/-! Subspace of label polynomials with one specified Taylor coefficient vanishing. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
def germ(φ:MvPolynomial Coord E →ₐ[E] Φ)(y:Coord→E)(n:ℕ):=
 ((afE y n).restrictScalars E).map φ.toLinearMap
def afM(φ:MvPolynomial Coord E →ₐ[E] Φ)(y:Coord→E)(ζ:Φ)(i n:ℕ):=
 (germ φ y n).comap (((Polynomial.lcoeff Φ i).comp (Polynomial.taylor ζ)).restrictScalars E)
theorem aNu:U∈afM φ y₀ ζ i n↔
  (Polynomial.taylor ζ U).coeff i∈germ φ y₀ n:=Iff.rfl
theorem aMU{u₀:MvPolynomial Coord E}:
  φ u₀∈germ φ y₀ n↔ajV φ.toRingHom y₀ n u₀:=by
 constructor
 · rintro ⟨F,hF,h⟩
   exact akZ (q:=F) (Eq.symm h) hF
 intro hu
 obtain⟨F,hF,G,hG,he⟩:=Submodule.mem_sup.mp hu
 refine⟨G,hG,?_⟩
 change φ F=0 at hF
 change φ G=φ u₀
 rw[←he,map_add,hF,zero_add]
end aaa.aeV
end
end
section
/-! Pass the local contact triangle to the full rational span used for dimension comparison. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open aab
variable{v₀:Coord→ahI k}{T:ahJ k}{S:ajz k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem triangle(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hb:b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:ε*j≤e):
  ajy φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b r ≤
   afM φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 rw[SetLike.mem_coe,aNu,aMX,aMU]
 exact ctx.aMV hz hφ hh he hd hz' hs hc hr hT hb h₁ h₂
end Hit
end aaa.aeV
end
end
section
/-! Reduction of a product of coefficient spaces to coefficients of the product. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
theorem times(h₁:S≤T)(h₂:U≤V):S*U≤T*V:=
 Submodule.mul_le.mpr fun _ ha _ hb=>Submodule.mul_mem_mul (h₁ ha) (h₂ hb)
theorem aNt(h:S≤T)(n:ℕ):S^n≤T^n:=by
 induction n with
 | zero=>rw[pow_zero,pow_zero]
 | succ n ih=>rw[pow_succ,pow_succ];exact times ih h
def Small(S T U:Submodule E Φ):=U≤S∧ ∃n:ℕ,U^n*S≤T*S^n
theorem Small.mono(ha:Small S T U)(hb:V≤U):Small S T V:=by
 obtain⟨ha,n,he⟩:=ha
 exact⟨hb.trans ha,n,(times (aNt hb _) le_rfl).trans he⟩
theorem Small.refl(h:T≤S):Small S T T:=⟨h,1,by rw[pow_one,pow_one]⟩
theorem Small.square(hu:U≤S)(hv:Small S T V)(he:U^2≤V*S):
  Small S T U:=by
 obtain⟨_,n,hv⟩:=hv
 refine⟨hu,2*n,?_⟩
 rw[pow_mul,pow_mul,sq S,mul_pow]
 apply(times (aNt he n) (le_refl S)).trans
 rw[mul_pow,mul_right_comm,←mul_assoc T]
 exact times hv le_rfl
theorem aM6(ha:A≤S)(hb:B≤S)(m n:ℕ):
  (A⊔B)^(m+n)≤A^m*S^n⊔B^n*S^m:=by
 induction m generalizing n with
 | zero=>
  rw[zero_add,pow_zero,one_mul]
  exact(aNt (sup_le ha hb) n).trans le_sup_left
 | succ m ih=>
  induction n with
  | zero=>
   rw[add_zero,pow_zero B,one_mul]
   exact(aNt (sup_le ha hb) (m+1)).trans le_sup_right
  | succ n jh=>
   rw[←add_assoc,pow_succ (A⊔B),Submodule.mul_sup]
   apply sup_le
   · rw[show m+1+n=m+(n+1) by omega]
     refine(times (ih (n+1)) (le_refl A)).trans ?_
     rw[Submodule.sup_mul,pow_succ A,pow_succ S m,mul_right_comm (A^m),mul_assoc (B^(n+1))]
     exact sup_le_sup le_rfl (times le_rfl (times le_rfl ha))
   refine(times jh (le_refl B)).trans ?_
   rw[Submodule.sup_mul,pow_succ B,pow_succ S n,mul_right_comm (B^n),mul_assoc (A^(m+1))]
   exact sup_le_sup (times le_rfl (times le_rfl hb)) le_rfl
theorem Small.sup(ha:Small S T A)(hb:Small S T B):Small S T (A⊔B):=by
 obtain⟨ha,m,hm⟩:=ha
 obtain⟨hb,n,hn⟩:=hb
 refine⟨sup_le ha hb,m+n,(times (aM6 ha hb m n) (le_refl S)).trans ?_⟩
 rw[Submodule.sup_mul,pow_add S,mul_right_comm (A^m),mul_right_comm (B^n)]
 apply sup_le
 · rw[←mul_assoc T]
   exact times hm le_rfl
 rw[mul_comm (S^m),←mul_assoc T]
 exact times hn le_rfl
end aaa.abm
end
end
section
/-! Elementary rules for replacing coefficient spaces up to one fixed denominator. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
def aMz(S T:Submodule E Φ):=T≤S∧ ∃n:ℕ,S^(n+1)≤T*S^n
theorem aMT(h:S^(n+1)≤T*S^n)(k:ℕ):
  S^(n+k)≤T^k*S^n:=by
 induction k with
 | zero=>rw[add_zero,pow_zero,one_mul]
 | succ k ih=>
  rw[←add_assoc,pow_succ S]
  refine(times ih (le_refl S)).trans ?_
  rw[mul_assoc,←pow_succ,pow_succ T,mul_assoc]
  exact times le_rfl h
theorem aMS(h:S^(n+1)≤T*S^n)(k:ℕ):
  S^(n+k+1)≤T*S^(n+k):=by
 rw[add_right_comm n k 1,pow_add,pow_add S n k,←mul_assoc]
 exact times h le_rfl
namespace aMz
theorem refl(S:Submodule E Φ):aMz S S:=
 ⟨le_rfl,0,by rw[pow_zero,pow_one,mul_one]⟩
theorem mul(h₁:aMz S T)(h₂:aMz U V):aMz (S*U) (T*V):=by
 obtain⟨h₁,m,hm⟩:=h₁
 obtain⟨h₂,n,hn⟩:=h₂
 refine⟨times h₁ h₂,m+n,?_⟩
 have ht:=aMS hn m
 rw[add_comm n m] at ht
 rw[mul_pow,mul_pow,mul_mul_mul_comm T]
 exact times (aMS hm n) ht
theorem trans(h₁:aMz S T)(h₂:aMz T U):aMz S U:=by
 obtain⟨h₁,m,hm⟩:=h₁
 obtain⟨h₂,n,hn⟩:=h₂
 refine⟨h₂.trans h₁,m+n,?_⟩
 rw[add_assoc]
 refine(aMT hm (n+1)).trans ((times hn (le_refl (S^m))).trans ?_)
 rw[mul_assoc,add_comm m n,pow_add]
 exact times le_rfl (times (aNt h₁ n) le_rfl)
theorem pow(ha:aMz S T)(n:ℕ):aMz (S^n) (T^n):=by
 induction n with
 | zero=>simp only[pow_zero];exact refl _
 | succ n ih=>rw[pow_succ,pow_succ];exact ih.mul ha
theorem clear(ha:aMz S T)(hx:x∈T)(hx':x≠0):
  ∃d:ℕ,x^d≠0∧ ∀n:ℕ,∀y∈S^n,x^d*y∈T^n*S^d:=by
 obtain⟨ht,d,h⟩:=ha
 refine⟨d,pow_ne_zero _ hx',fun n y hy=>aMT h n ?_⟩
 rw[pow_add]
 exact Submodule.mul_mem_mul (Submodule.pow_mem_pow S (ht hx) _) hy
end aMz
end aaa.abm
end
end
section
/-! The subspace of coefficient products below a chosen total index. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
theorem Small.span{s:Set Φ}(hs:s.Finite)
  (h:∀x∈s,Small S T (Submodule.span E {x})):Small S T (Submodule.span E s):=by
 induction s,hs using Set.Finite.induction_on with
 | empty=>
  rw[Submodule.span_empty]
  exact⟨bot_le,1,by rw[pow_one,Submodule.bot_mul];exact bot_le⟩
 | @insert x s hx hfin ih=>
  rw[Submodule.span_insert]
  exact(h x (Set.mem_insert ..)).sup (ih fun y hy=>h _ (Set.mem_insert_of_mem _ hy))
def agT(E:Type)[Field E][Algebra E Φ](f:Polynomial Φ):=
 Submodule.span E (Set.range f.coeff)
theorem aMB(E:Type)[Field E][Algebra E Φ](f:Polynomial Φ)(i:ℕ):
  f.coeff i∈agT E f:=Submodule.subset_span ⟨_,rfl⟩
theorem agU:agT E f≤S↔ ∀i,f.coeff i∈S:=by
 constructor
 · exact fun h i=>h (aMB E _ i)
 refine fun h=>Submodule.span_le.mpr ?_
 rintro _ ⟨i,rfl⟩
 exact h i
theorem aME(E:Type)[Field E][Algebra E Φ](f g:Polynomial Φ):
  agT E (f*g)≤agT E f*agT E g:=by
 apply agU.mpr
 intro i
 rw[coeff_mul]
 exact Submodule.sum_mem _ fun _ _=>Submodule.mul_mem_mul (aMB E _ _) (aMB E _ _)
instance aMD:Module.Finite E (agT E f):=
 Module.Finite.span_of_finite E f.finite_range_coeff
def aE7(f g:Polynomial Φ)(n:ℕ):=
 {x | ∃i j:ℕ,i+j<n∧x=f.coeff i*g.coeff j}
theorem aM9(f g:Polynomial Φ)(n:ℕ):(aE7 f g n).Finite:=by
 refine(f.finite_range_coeff.mul g.finite_range_coeff).subset ?_
 rintro _ ⟨i,j,_,rfl⟩
 exact⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
theorem cross{i j a b:ℕ}(h:a+b=i+j)(he:(a,b)≠(i,j)):
  f.coeff a*g.coeff b*(f.coeff i*g.coeff j) ∈
   Submodule.span E (aE7 f g (i+j))*(agT E f*agT E g):=by
 rcases lt_or_ge a i with ha|ha
 · rw[show ∀x y z w:Φ,x*y*(z*w)=x*w*(z*y) by intros;ring]
   exact Submodule.mul_mem_mul (Submodule.subset_span ⟨a,j,by omega,rfl⟩)
    (Submodule.mul_mem_mul (aMB E _ _) (aMB E _ _))
 have hb:b<j:=by
  by_contra! h'
  exact he (Prod.ext (by change a=i;omega) (by change b=j;omega))
 rw[mul_mul_mul_comm,show ∀x y z w:Φ,x*y*(z*w)=y*z*(x*w) by intros;ring]
 exact Submodule.mul_mem_mul (Submodule.subset_span ⟨i,b,by omega,rfl⟩)
  (Submodule.mul_mem_mul (aMB E _ _) (aMB E _ _))
end aaa.abm
end
end
section
/-! Squaring any coefficient pair lowers one of the total indices modulo a product coefficient. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
theorem diagonal{i j:ℕ}:
  Submodule.span E {f.coeff i*g.coeff j}^2 ≤
   (agT E (f*g)⊔Submodule.span E (aE7 f g (i+j)))*(agT E f*agT E g):=by
 rw[sq,Submodule.span_mul_span,Set.singleton_mul_singleton,Submodule.span_singleton_le_iff_mem,
  Submodule.sup_mul]
 have h:=Submodule.mul_mem_mul (aMB E (f*g) (i+j))
  (Submodule.mul_mem_mul (aMB E f i) (aMB E g j))
 rw[coeff_mul,←sum_erase_add _ _ (show(i,j)∈antidiagonal (i+j) from mem_antidiagonal.mpr rfl),
  add_mul,sum_mul] at h
 suffices ∑p∈(antidiagonal (i+j)).erase (i,j),
   f.coeff p.1*g.coeff p.2*(f.coeff i*g.coeff j) ∈
   Submodule.span E (aE7 f g (i+j))*(agT E f*agT E g) by
  simpa only[add_sub_cancel_left] using sub_mem (Submodule.mem_sup_left h)
   (Submodule.mem_sup_right this)
 exact Submodule.sum_mem _ fun x hx=>
  cross (mem_antidiagonal.mp (mem_erase.mp hx).2) (mem_erase.mp hx).1
theorem pair(i j:ℕ):
  Small (agT E f*agT E g) (agT E (f*g))
   (Submodule.span E {f.coeff i*g.coeff j}):=by
 generalize h:i+j=n
 induction n using Nat.strong_induction_on generalizing i j with
 | ind n ih=>
  refine Small.square (Submodule.span_singleton_le_iff_mem .. |>.mpr
   (Submodule.mul_mem_mul (aMB E _ _) (aMB E _ _)))
   ((Small.refl (aME E _ _)).sup (Small.span (aM9 f g (i+j)) ?_)) diagonal
  rintro _ ⟨r,s,hs,rfl⟩
  exact ih (r+s) (by omega) r s rfl
theorem product(E:Type)[Field E][Algebra E Φ](f g:Polynomial Φ):
  aMz (agT E f*agT E g) (agT E (f*g)):=by
 have hs:Small (agT E f*agT E g) (agT E (f*g)) (agT E f*agT E g):=by
  conv=>arg 3;unfold agT;rw[Submodule.span_mul_span]
  refine Small.span ((Finsupp.finite_range f.coeff).mul (Finsupp.finite_range g.coeff)) ?_
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  exact pair i j
 obtain⟨_,n,h⟩:=hs
 exact⟨aME E _ _,n,by rw[pow_succ];exact h⟩
end aaa.abm
end
end
section
/-! Distinct monic factors and multiplicity budgets. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
open UniqueFactorizationMonoid
def parts(h:Polynomial Φ):=(normalizedFactors h).toFinset
def agW(h f:Polynomial Φ):=(normalizedFactors h).count f
theorem good(hh:h≠0)(hf:f∈parts h):Irreducible f∧f.Monic∧f∣h:=
 (Polynomial.mem_normalizedFactors_iff hh).mp (Multiset.mem_toFinset.mp hf)
theorem size_pos(hh:h≠0)(hf:f∈parts h):0<f.natDegree:=
 Irreducible.natDegree_pos (good hh hf).1
theorem agX(hf:f∈parts h):0<agW h f:=
 Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hf)
theorem rebuild(h:Polynomial Φ):
  C h.leadingCoeff*(∏f∈parts h,f^(agW h f))=h:=by
 have hx:=h.leadingCoeff_mul_prod_normalizedFactors
 rw[←(normalizedFactors h).map_id,Finset.prod_multiset_map_count] at hx
 exact hx
theorem budget(h:Polynomial Φ):
  (∑f∈parts h,agW h f*f.natDegree)=h.natDegree:=by
 have hx:=h.sum_natDegree_normalizedFactors
 rw[Finset.sum_multiset_map_count] at hx
 simpa only[smul_eq_mul,parts,agW] using hx
theorem size_le(hf:f∈parts h):agW h f*f.natDegree≤h.natDegree:=by
 conv=>rhs;rw[←budget]
 exact Finset.single_le_sum (f:=fun f=>agW h f*f.natDegree) (fun _ _=>Nat.zero_le _) hf
theorem aML(hh:h≠0)(hf:f∈parts h):agW h f≤h.natDegree:=
 (Nat.le_mul_of_pos_right _ (size_pos hh hf)).trans (size_le hf)
theorem distinct(hh:h≠0)(hf:f∈parts h)(hg:g∈parts h)(he:f≠g):IsCoprime f g:=by
 have h₁:=(good hh hf).1
 have h₂:=(good hh hg).1
 apply(h₁.coprime_iff_not_dvd).mpr
 intro hd
 exact he (eq_of_monic_of_associated (good hh hf).2.1 (good hh hg).2.1
  (h₁.associated_of_dvd h₂ hd))
end aaa.abm
end
end
section
/-! A single reduced subspace contains the simultaneous choices of factor coefficients. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{ι:Type}{I:Finset ι}
theorem aNb{v:ι→Φ}{U:ι→ Submodule E Φ}(hv:∀i∈I,v i∈U i):
  ∏i∈I,v i∈ ∏i∈I,U i:=by
 induction I using Finset.induction_on with
 | empty=>rw[prod_empty,prod_empty];exact Submodule.one_le.mp le_rfl
 | @insert i I hi ih=>
  rw[prod_insert hi,prod_insert hi]
  exact Submodule.mul_mem_mul (hv i (mem_insert_self ..))
   (ih (fun j hj=>hv _ (mem_insert_of_mem hj)))
theorem aNc{U:ι→ Submodule E Φ}(hv:∀i∈I,1∈U i):
  (1:Φ)∈ ∏i∈I,U i:=by
 simpa using aNb (v:=fun _=>1) hv
theorem aM5(h:(1:Φ)∈S)(hm:m≤n):S^m≤S^n:=by
 obtain⟨n,rfl⟩:=Nat.exists_eq_add_of_le hm
 rw[pow_add]
 exact(mul_one (S^m)).symm.le.trans (times le_rfl (Submodule.one_le.mpr
  (by simpa using Submodule.pow_mem_pow S h n)))
theorem aM2(E:Type)[Field E][Algebra E Φ](hf:Monic f):
  (1:Φ)∈agT E f:=by rw[←show f.leadingCoeff=1 from hf];exact aMB E f f.natDegree
theorem aMC(E:Type)[Field E][Algebra E Φ](x:Φ):
  agT E (C x)=Submodule.span E {x}:=by
 apply le_antisymm
 · refine agU.mpr fun i=> ?_
   rw[coeff_C]
   split
   · exact Submodule.mem_span_singleton_self _
   exact zero_mem _
 rw[Submodule.span_singleton_le_iff_mem]
 simpa using aMB E (C x) 0
theorem aMF(E:Type)[Field E][Algebra E Φ]:
  agT E (1:Polynomial Φ)=1:=by
 rw[←map_one (C (R:=Φ)),aMC,Submodule.one_eq_span]
theorem aMG(E:Type)[Field E][Algebra E Φ](f:Polynomial Φ)(n:ℕ):
  aMz (agT E f^n) (agT E (f^n)):=by
 induction n with
 | zero=>rw[pow_zero,pow_zero,aMF];exact aMz.refl _
 | succ n ih=>
  rw[pow_succ,pow_succ]
  exact(ih.mul (aMz.refl _)).trans (product E _ _)
theorem aMH(E:Type)[Field E][Algebra E Φ](I:Finset ι)
  (f:ι→ Polynomial Φ)(m:ι→ℕ):
  aMz (∏i∈I,agT E (f i)^m i) (agT E (∏i∈I,f i^m i)):=by
 induction I using Finset.induction_on with
 | empty=>rw[prod_empty,prod_empty,aMF];exact aMz.refl _
 | @insert i I hi ih=>
  rw[prod_insert hi,prod_insert hi]
  exact((aMG E _ _).mul ih).trans (product E _ _)
def aNp(E:Type)[Field E][Algebra E Φ](h:Polynomial Φ):=
 Submodule.span E {h.leadingCoeff} * ∏f∈parts h,agT E f^agW h f
theorem anE(E:Type)[Field E][Algebra E Φ](h:Polynomial Φ):
  aMz (aNp E h) (agT E h):=by
 unfold aNp
 rw[←aMC]
 have hu:=((aMz.refl (agT E (C h.leadingCoeff))).mul
  (aMH E (parts h) id (agW h))).trans (product E _ _)
 simp only[id_eq,rebuild] at hu
 exact hu
end aaa.abm
end
end
section
/-! The Sylvester determinant uses exactly the indicated numbers of columns from each space. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
theorem aNa{v:Fin m→Φ}(hv:∀i,v i∈S):(∏i,v i)∈S^m:=by
 simpa using aNb (I:=univ) (v:=v) (U:=fun _=>S) (fun i _=>hv i)
theorem aNj(hf:agT E f≤S)(hg:agT E g≤T)(m n:ℕ):
  resultant f g m n∈S^n*T^m:=by
 rw[resultant,Matrix.det_apply,mul_comm (S^n)]
 apply Submodule.sum_mem
 intro σ _
 rw[Units.smul_def,Fin.prod_univ_add]
 rw[←Int.cast_smul_eq_zsmul E]
 apply Submodule.smul_mem
 apply Submodule.mul_mem_mul
 · refine aNa fun i=> ?_
   rw[sylvester,Matrix.of_apply,Fin.addCases_left]
   split
   · exact agU.mp hg _
   exact zero_mem _
 refine aNa fun i=> ?_
 rw[sylvester,Matrix.of_apply,Fin.addCases_right]
 split
 · exact agU.mp hf _
 exact zero_mem _
theorem aMO(E:Type)[Field E][Algebra E Φ](f:Polynomial Φ):
  agT E (derivative f)≤agT E f:=by
 refine agU.mpr fun i=> ?_
 rw[coeff_derivative,mul_comm,←Nat.cast_succ,←nsmul_eq_mul,←Nat.cast_smul_eq_nsmul E]
 exact Submodule.smul_mem _ _ (aMB E _ _)
theorem determinant(E:Type)[Field E][Algebra E Φ](f g:Polynomial Φ):
  resultant f g∈agT E f^g.natDegree*agT E g^f.natDegree:=
 aNj le_rfl le_rfl _ _
end aaa.abm
end
end
section
/-! Translation of both label forms preserves the resultant, including redundant degrees on the right. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
theorem aNm(hf:f.Splits)(hg:g.natDegree≤n)(z:Φ):
  resultant (taylor z f) (taylor z g) f.natDegree n=resultant f g f.natDegree n:=by
 have hx:(taylor z f).roots.map (fun x=>x+z)=f.roots:=by
  simpa only[map_one,one_mul,taylor_apply] using
   f.map_roots_comp_C_mul_X_add_C 1 z isUnit_one
 have ht:=resultant_eq_prod_eval (taylor z f) (taylor z g) n (by simpa using hg)
  (hf.taylor z)
 rw[natDegree_taylor,leadingCoeff_taylor] at ht
 rw[ht,resultant_eq_prod_eval _ _ _ hg hf,←hx,Multiset.map_map]
 congr 2
 exact congrArg (fun w=>(taylor z f).roots.map w) (funext fun x=>taylor_eval z g x)
theorem aNl(f:Polynomial Φ)(hg:g.natDegree≤n)(z:Φ):
  resultant (taylor z f) (taylor z g) f.natDegree n=resultant f g f.natDegree n:=by
 let ι:=algebraMap Φ (SplittingField f)
 apply ι.injective
 have ht:=aNm (SplittingField.splits f)
  (show(g.map ι).natDegree≤n by simpa using hg) (ι z)
 rw[natDegree_map] at ht
 rw[←resultant_map_map,←resultant_map_map,map_taylor,map_taylor]
 exact ht
end aaa.abm
end
end
section
/-! A square array of pair resultants with padded derivative resultants on its diagonal. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
theorem aNi(hf:f≠0)(hg:g.natDegree≤n)(hc:IsCoprime f g):
  resultant f g f.natDegree n≠0:=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hg
 rw[resultant_add_right_deg _ _ _ _ _ le_rfl]
 exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf)) (resultant_ne_zero _ _ hc)
theorem aMP[CharP Φ 2130706433](hf:Irreducible f)
  (h:f.natDegree<2130706433):IsCoprime f (derivative f):=by
 have hd:0<f.natDegree:=Irreducible.natDegree_pos hf
 have he:(f.natDegree:Φ)≠0:=
  (CharP.cast_eq_zero_iff Φ 2130706433 f.natDegree).not.mpr
   (Nat.not_dvd_of_pos_of_lt hd h)
 have hn:derivative f≠0:=by
  intro hz
  have hx:=coeff_derivative f (f.natDegree-1)
  rw[hz,coeff_zero,←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hd] at hx
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero) he hx.symm
 refine hf.coprime_iff_not_dvd.mpr fun h'=> ?_
 have h₁:=natDegree_le_of_dvd h' hn
 have h₂:=natDegree_derivative_le f
 omega
def aM7(f g:Polynomial Φ):=if f=g then derivative g else g
def aNd(f g:Polynomial Φ):=resultant f (aM7 f g) f.natDegree g.natDegree
theorem aM8(f g:Polynomial Φ):(aM7 f g).natDegree≤g.natDegree:=by
 unfold aM7
 split
 · exact(natDegree_derivative_le _).trans (Nat.sub_le ..)
 exact le_rfl
theorem aNf(E:Type)[Field E][Algebra E Φ](f g:Polynomial Φ):
  aNd f g∈agT E f^g.natDegree*agT E g^f.natDegree:=by
 apply aNj le_rfl
 unfold aM7
 split
 · exact aMO _ _
 exact le_rfl
theorem aNe[CharP Φ 2130706433](hh:h≠0)(hd:h.natDegree<2130706433)
  (hf:f∈parts h)(hg:g∈parts h):aNd f g≠0:=by
 apply aNi (good hh hf).1.ne_zero (aM8 f g)
 unfold aM7
 split
 next he=>
  subst g
  exact aMP (good hh hf).1
   ((natDegree_le_of_dvd (good hh hf).2.2 hh).trans_lt hd)
 next he=>exact distinct hh hf hg he
def cluster(h:Polynomial Φ):=
 ∏f∈parts h,∏g∈parts h,aNd f g^(agW h f*agW h g)
def collision(h:Polynomial Φ)(l:ℕ):=h.leadingCoeff^(2*l)*cluster h
theorem aMJ[CharP Φ 2130706433](hh:h≠0)(hd:h.natDegree<2130706433)
  (l:ℕ):collision h l≠0:=
 mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hh))
  (prod_ne_zero_iff.mpr fun _ hf=>prod_ne_zero_iff.mpr fun _ hg=>
   pow_ne_zero _ (aNe hh hd hf hg))
end aaa.abm
end
end
section
/-! Both copies of the coefficient degree budget suffice for every pair resultant. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
theorem aNq{M ι:Type} [CommMonoid M](s:Finset ι)
  (v:ι→M)(p q:ι→ℕ):
  (∏i∈s, ∏j∈s,(v i^q j*v j^q i)^(p i*p j))=
   (∏i∈s,v i^p i)^(2*∑i∈s,p i*q i):=by
 have h:(∏i∈s,∏j∈s,(v i^p i)^(p j*q j))=
   (∏i∈s,v i^p i)^(∑j∈s,p j*q j):=by
  simp_rw [prod_pow_eq_pow_sum]
  rw[prod_pow]
 have h':(∏j∈s,∏i∈s,(v i^p i)^(p j*q j))=
   (∏i∈s,v i^p i)^(∑j∈s,p j*q j):=by rw[prod_comm,h]
 have h'' (i j:ι):(v i^q j*v j^q i)^(p i*p j)=
   (v i^p i)^(p j*q j)*(v j^p j)^(p i*q i):=by
  simp only[mul_pow,←pow_mul]
  congr 2<;>ring
 simp_rw [h'',prod_mul_distrib]
 rw[h,h',two_mul,pow_add]
def aNr(E:Type)[Field E][Algebra E Φ](h:Polynomial Φ):=
 ∏f∈parts h,agT E f^agW h f
theorem aMI(E:Type)[Field E][Algebra E Φ](h:Polynomial Φ):
  cluster h∈aNr E h^(2*h.natDegree):=by
 unfold aNr cluster
 rw[←budget h,←aNq]
 exact aNb fun f _=>aNb fun g _=>
  Submodule.pow_mem_pow _ (aNf E f g) _
theorem aNs(E:Type)[Field E][Algebra E Φ](hh:h≠0):
  (1:Φ)∈aNr E h:=by
 refine aNc fun f hf=> ?_
 simpa using Submodule.pow_mem_pow _ (aM2 E (good hh hf).2.1) (agW h f)
theorem aMK(E:Type)[Field E][Algebra E Φ](hh:h≠0)
  (hl:h.natDegree≤l):collision h l∈aNp E h^(2*l):=by
 change h.leadingCoeff^(2*l)*cluster h∈(Submodule.span E {h.leadingCoeff}*aNr E h)^(2*l)
 rw[mul_pow]
 exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) _)
  (aM5 (aNs E hh) (Nat.mul_le_mul_left 2 hl) (aMI E _))
end aaa.abm
end
end
section
/-! Repeated differentiation detects exactly the multiplicity of a moving factor. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{δ:Derivation ℤ Φ Φ}
def aNz(δ:Derivation ℤ Φ Φ)(n:ℕ)(f:Polynomial Φ):=
 (ab0 δ)^[n] f
theorem aNA(δ:Derivation ℤ Φ Φ)(n:ℕ)(f:Polynomial Φ)(i:ℕ):
  (aNz δ n f).coeff i=δ^[n] (f.coeff i):=by
 unfold aNz
 induction n with
 | zero=>rfl
 | succ n ih=>
  rw[Function.iterate_succ_apply',ab2,ih,Function.iterate_succ_apply']
theorem aNB(δ:Derivation ℤ Φ Φ)(n:ℕ)(f:Polynomial Φ):
  (aNz δ n f).natDegree≤f.natDegree:=by
 refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
 rw[aNA,coeff_eq_zero_of_natDegree_lt hi]
 exact Function.iterate_fixed (map_zero δ) _
theorem smaller(hm:Monic f)(hp:0<f.natDegree)(δ:Derivation ℤ Φ Φ):
  (ab0 δ f).natDegree<f.natDegree:=by
 have h:(ab0 δ f).natDegree≤f.natDegree:=aNB δ 1 f
 by_contra! h'
 have he:=le_antisymm h h'
 have hn:ab0 δ f ≠0:=fun hz=>by rw[hz,natDegree_zero] at he;omega
 apply leadingCoeff_ne_zero.mpr hn
 rw[leadingCoeff,he,ab2,coeff_natDegree,hm.leadingCoeff]
 exact δ.map_one_eq_zero
theorem regular(hi:Irreducible f)(hm:Monic f)(ha:ab0 δ f ≠0):
  IsCoprime f (ab0 δ f):=by
 exact hi.coprime_iff_not_dvd.mpr fun hd=>
  (smaller hm (Irreducible.natDegree_pos hi) δ).not_ge (natDegree_le_of_dvd hd ha)
theorem peel(D:Derivation ℤ (Polynomial Φ) (Polynomial Φ))(f g:Polynomial Φ)(n:ℕ):
  ∃v,D^[n] (f^n*g)=(n.factorial:Polynomial Φ)*(D f)^n*g+f*v:=by
 induction n generalizing g with
 | zero=>exact⟨0,by simp⟩
 | succ n ih=>
  have he:D (f^(n+1)*g)=f^n*(f*D g+(n+1:Polynomial Φ)*D f*g):=by
   rw[D.leibniz,D.leibniz_pow,smul_eq_mul,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
   ring
  rw[Function.iterate_succ_apply,he]
  obtain⟨v,hv⟩:=ih (f*D g+(n+1:Polynomial Φ)*D f*g)
  refine⟨v+(n.factorial:Polynomial Φ)*D f^n*D g,?_⟩
  rw[hv,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  ring
end aaa.abm
end
end
section
/-! Moving factors are coprime to the first derivative of the product that can detect them. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{δ:Derivation ℤ Φ Φ}
def adu(h f:Polynomial Φ):=
 C h.leadingCoeff*∏g∈(parts h).erase f,g^agW h g
theorem join(hf:f∈parts h):f^agW h f*adu h f=h:=by
 rw[adu,mul_left_comm,Finset.mul_prod_erase _ (fun g=>g^agW h g) hf,rebuild]
theorem aMM(f:Polynomial Φ)(hx:x≠0):IsCoprime f (C x):=by
 refine⟨0,C x⁻¹,?_⟩
 rw[zero_mul,zero_add,←map_mul,inv_mul_cancel₀ hx,map_one]
theorem aMN(hh:h≠0)(hf:f∈parts h):IsCoprime f (adu h f):=
 (aMM f (leadingCoeff_ne_zero.mpr hh)).mul_right
  (IsCoprime.prod_right fun _ hg=>(distinct hh hf (mem_erase.mp hg).2
   (Ne.symm (mem_erase.mp hg).1)).pow_right)
theorem aMQ[CharP Φ 2130706433](hn:n<2130706433):
  (n.factorial:Φ)≠0:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Nat.factorial_succ,Nat.cast_mul]
  exact mul_ne_zero ((CharP.cast_eq_zero_iff Φ 2130706433 _).not.mpr
   (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hn)) (ih (by omega))
def aNw(δ:Derivation ℤ Φ Φ)(h f:Polynomial Φ)(l:ℕ):=
 resultant f (aNz δ (agW h f) h) f.natDegree l
theorem aMR(hf:f∈parts h)(δ:Derivation ℤ Φ Φ):
  ∃v,aNz δ (agW h f) h=
   C ((agW h f).factorial:Φ)*(ab0 δ f)^(agW h f)*adu h f+f*v:=by
 have he:=peel (ab0 δ) f (adu h f) (agW h f)
 rw[join hf] at he
 simpa only[aNz,map_natCast] using he
theorem aNy[CharP Φ 2130706433](hh:h≠0)(hd:h.natDegree<2130706433)
  (hf:f∈parts h)(ha:ab0 δ f≠0)(hl:h.natDegree≤l):aNw δ h f l≠0:=by
 have h₀:=regular (good hh hf).1 (good hh hf).2.1 ha
 refine aNi (good hh hf).1.ne_zero ((aNB _ _ _).trans hl) ?_
 obtain⟨v,hv⟩:=aMR hf δ
 rw[hv]
 exact(((aMM _ (aMQ ((aML hh hf).trans_lt hd))).mul_right
  h₀.pow_right).mul_right (aMN hh hf)).add_mul_left_right _
end aaa.abm
end
end
section
/-! The derivative resultant decomposes into a power and a complementary resultant over the field. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{δ:Derivation ℤ Φ Φ}
variable{p₀ v:Polynomial Φ}
theorem aNo(hs:f.Splits)(hf:f.Monic)
  (hg:g.natDegree≤m)(hh:h.natDegree≤n)(hp:p₀.natDegree≤l)
  (he:p₀=C x*g^k*h+f*v):
  resultant f p₀ f.natDegree l=
   x^f.natDegree*(resultant f g f.natDegree m)^k*resultant f h f.natDegree n:=by
 rw[resultant_eq_prod_eval _ _ _ hp hs,resultant_eq_prod_eval _ _ _ hg hs,
   resultant_eq_prod_eval _ _ _ hh hs,hf.leadingCoeff]
 have ht:f.roots.map p₀.eval=f.roots.map (fun z=>x*(g.eval z)^k*h.eval z):=by
  apply Multiset.map_congr rfl
  intro z hz
  have hx:f.eval z=0:=(mem_roots hf.ne_zero).mp hz
  rw[he,eval_add,eval_mul,eval_mul,eval_mul,eval_C,eval_pow,hx,zero_mul,add_zero]
 rw[ht,Multiset.prod_map_mul,Multiset.prod_map_mul,Multiset.prod_map_pow,
  Multiset.map_const',Multiset.prod_replicate,←hs.natDegree_eq_card_roots]
 simp
theorem aNk(hf:f.Monic)
  (hg:g.natDegree≤m)(hh:h.natDegree≤n)(hp:p₀.natDegree≤l)
  (he:p₀=C x*g^k*h+f*v):
  resultant f p₀ f.natDegree l=
   x^f.natDegree*(resultant f g f.natDegree m)^k*resultant f h f.natDegree n:=by
 let ι:=algebraMap Φ (SplittingField f)
 have ht:=aNo (SplittingField.splits f) (hf.map ι)
  (show(g.map ι).natDegree≤m by simpa using hg)
  (show(h.map ι).natDegree≤n by simpa using hh)
  (show(p₀.map ι).natDegree≤l by simpa using hp)
  (x:=ι x) (k:=k) (v:=v.map ι)
  (by rw[he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_pow])
 apply ι.injective
 simp only[map_mul,map_pow,←resultant_map_map]
 simp only[natDegree_map] at ht
 exact ht
theorem aNx(hh:h≠0)(hf:f∈parts h)(hl:h.natDegree≤l)
  (δ:Derivation ℤ Φ Φ):aNw δ h f l =
  ((agW h f).factorial:Φ)^f.natDegree *
   (resultant f (ab0 δ f) f.natDegree f.natDegree)^(agW h f) *
   resultant f (adu h f):=by
 obtain⟨v,hv⟩:=aMR hf δ
 exact aNk (good hh hf).2.1 (aNB δ 1 _) le_rfl
  ((aNB δ _ _).trans hl) hv
end aaa.abm
end
end
section
/-! One product of derivative resultants for all moving factors of large multiplicity. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{δ:Derivation ℤ Φ Φ}
def aNg(δ:Derivation ℤ Φ Φ)(h:Polynomial Φ)(a:ℕ)(f:Polynomial Φ):=
 if ab0 δ f≠0 then min a (agW h f) else 0
theorem aNh(δ:Derivation ℤ Φ Φ)(h:Polynomial Φ)(a:ℕ)(f:Polynomial Φ):
  aNg δ h a f≤agW h f∧aNg δ h a f≤a:=by
 unfold aNg
 split
 next h=>exact⟨min_le_right ..,min_le_left ..⟩
 exact⟨Nat.zero_le _,Nat.zero_le _⟩
def agu(δ:Derivation ℤ Φ Φ)(h:Polynomial Φ)(l a:ℕ):=
 h.leadingCoeff^l*∏f∈parts h,aNw δ h f l^aNg δ h a f
def aNv(E:Type)[Field E][Algebra E Φ](δ:Derivation ℤ Φ Φ)(h:Polynomial Φ)(a:ℕ):=
 ∏f∈parts h,agT E (aNz δ (agW h f) h)^(f.natDegree*aNg δ h a f)
theorem aM3[CharP Φ 2130706433](hh:h≠0)(hd:h.natDegree<2130706433)
  (hl:h.natDegree≤l)(δ:Derivation ℤ Φ Φ)(a:ℕ):agu δ h l a≠0:=by
 refine mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hh))
  (prod_ne_zero_iff.mpr fun f hf=> ?_)
 unfold aNg
 split
 next he=>exact pow_ne_zero _ (aNy hh hd hf he hl)
 rw[pow_zero]
 exact one_ne_zero
theorem aM4(E:Type)[Field E][Algebra E Φ](hh:h≠0)
  (δ:Derivation ℤ Φ Φ)(l a:ℕ):
  agu δ h l a∈aNp E h^l*aNv E δ h a:=by
 unfold agu aNp aNv
 rw[mul_pow,mul_assoc,←prod_pow,←prod_mul_distrib]
 refine Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) _)
  (aNb fun f hf=> ?_)
 have he:aNw δ h f l∈agT E f^l*agT E (aNz δ (agW h f) h)^f.natDegree:=
  aNj le_rfl le_rfl _ _
 have ht:=Submodule.pow_mem_pow _ he (aNg δ h a f)
 rw[mul_pow,←pow_mul,←pow_mul] at ht
 rw[←pow_mul,mul_comm (agW h f)]
 exact times (aM5 (aM2 E (good hh hf).2.1)
  (Nat.mul_le_mul_left _ (aNh δ h a f).1)) le_rfl ht
end aaa.abm
end
end
section
/-! Discrete orders on rational sections. An inequality at zero is automatic. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
structure abn(Φ:Type) [Field Φ] where
 val:Φ→ℚ
 integral:∀x,∃m:ℤ,val x=m
 times:∀x y,x≠0→y≠0→val (x*y)=val x+val y
 plus:∀x y,x≠0→y≠0→x+y≠0→min (val x) (val y)≤val (x+y)
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem abn.one(v:abn Φ):v.val 1=0:=by
 have h:=v.times _ _ one_ne_zero one_ne_zero
 rw[one_mul] at h
 linarith
theorem abn.aM1(v:abn Φ):v.val (-1)=0:=by
 have h:=v.times _ _ (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
 rw[neg_mul_neg,one_mul,v.one] at h
 linarith
theorem abn.neg(v:abn Φ)(x:Φ):v.val (-x)=v.val x:=by
 by_cases hx:x=0
 · simp[hx]
 simpa only[neg_one_mul,v.aM1,zero_add] using
  v.times _ _ (neg_ne_zero.mpr one_ne_zero) hx
theorem abn.aMW(hv:v.val x<v.val y):v.val x+1≤v.val y:=by
 obtain⟨a,ha⟩:=v.integral x
 obtain⟨b,hb⟩:=v.integral y
 rw[ha,hb] at hv ⊢
 exact_mod_cast Int.add_one_le_iff.mpr (show a<b by exact_mod_cast hv)
def aMy(v:abn Φ)(x:Φ)(r:ℚ):=x≠0→ r≤v.val x
namespace aMy
theorem zero(v:abn Φ)(q:ℚ):aMy v 0 q:=fun h=>(h rfl).elim
theorem one(v:abn Φ):aMy v 1 0:=fun _=>v.one.ge
theorem self(v:abn Φ)(x:Φ):aMy v x (v.val x):=fun _=>le_rfl
theorem mono(h:aMy v x α)(he:β≤α):aMy v x β:=fun hx=>he.trans (h hx)
theorem neg(h:aMy v x α):aMy v (-x) α:=by
 intro hx
 rw[v.neg]
 exact h (neg_ne_zero.mp hx)
theorem add(ha:aMy v x α)(hb:aMy v y α):aMy v (x+y) α:=by
 by_cases hx:x=0
 · simpa[hx] using hb
 by_cases hy:y=0
 · simpa[hy] using ha
 exact fun he=>(le_min (ha hx) (hb hy)).trans (v.plus x y hx hy he)
theorem sub(ha:aMy v x α)(hb:aMy v y α):aMy v (x-y) α:=by
 rw[sub_eq_add_neg]
 exact ha.add hb.neg
theorem mul(ha:aMy v x α)(hb:aMy v y β):aMy v (x*y) (α+β):=by
 intro he
 have hx:=left_ne_zero_of_mul he
 have hy:=right_ne_zero_of_mul he
 rw[v.times _ _ hx hy]
 exact add_le_add (ha hx) (hb hy)
theorem pow(ha:aMy v x α)(n:ℕ):aMy v (x^n) (n*α):=by
 induction n with
 | zero=>simpa using one v
 | succ n ih=>
  rw[pow_succ,Nat.cast_succ,add_mul,one_mul]
  exact ih.mul ha
theorem nat(v:abn Φ)(n:ℕ):aMy v (n:Φ) 0:=by
 induction n with
 | zero=>rw[Nat.cast_zero];exact zero _ _
 | succ n ih=>rw[Nat.cast_succ];exact ih.add (one _)
theorem int(v:abn Φ)(n:ℤ):aMy v (n:Φ) 0:=by
 cases n with
 | ofNat i=>simpa using nat v i
 | negSucc i=>simpa using (nat v (i+1)).neg
end aMy
end aaa.Gauge
end
end
section
/-! Finite sums and products for ordinary and strict valuation inequalities. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
variable{ι:Type}{I:Finset ι}{b₀:ι→Φ}{b₁:ι→ℚ}
theorem aMy.sum(hx:∀i∈I,aMy v (b₀ i) α):aMy v (∑i∈I,b₀ i) α:=by
 induction I using Finset.induction_on with
 | empty=>rw[sum_empty];exact zero _ _
 | @insert i I hi ih=>
  rw[sum_insert hi]
  exact(hx _ (mem_insert_self ..)).add (ih fun j hj=>hx j (mem_insert_of_mem hj))
theorem aMy.prod(hx:∀i∈I,aMy v (b₀ i) (b₁ i)):
  aMy v (∏i∈I,b₀ i) (∑i∈I,b₁ i):=by
 induction I using Finset.induction_on with
 | empty=>rw[sum_empty,prod_empty];exact one _
 | @insert i I hi ih=>
  rw[prod_insert hi,sum_insert hi]
  exact(hx _ (mem_insert_self ..)).mul (ih fun j hj=>hx j (mem_insert_of_mem hj))
def aMx(v:abn Φ)(x:Φ)(r:ℚ):=x≠0→ r<v.val x
theorem aMx.add(ha:aMx v x α)(hb:aMx v y α):aMx v (x+y) α:=by
 by_cases hx:x=0
 · simpa[hx] using hb
 by_cases hy:y=0
 · simpa[hy] using ha
 exact fun he=>(lt_min (ha hx) (hb hy)).trans_le (v.plus x y hx hy he)
theorem aMx.sub(ha:aMx v x α)(hb:aMx v y α):aMx v (x-y) α:=by
 rw[sub_eq_add_neg]
 exact ha.add (fun hn=>by rw[v.neg];exact hb (neg_ne_zero.mp hn))
theorem aMx.sum(hx:∀i∈I,aMx v (b₀ i) α):aMx v (∑i∈I,b₀ i) α:=by
 induction I using Finset.induction_on with
 | empty=>rw[sum_empty];exact fun h=>(h rfl).elim
 | @insert i I hi ih=>
  rw[sum_insert hi]
  exact(hx _ (mem_insert_self ..)).add (ih fun j hj=>hx j (mem_insert_of_mem hj))
theorem aMx.single{i:ι}(hi:i∈I)(hx:aMx v (∑j∈I,b₀ j) α)
  (hy:∀j∈I,j≠i→aMx v (b₀ j) α):aMx v (b₀ i) α:=by
 rw[←sum_erase_add _ _ hi] at hx
 have hh:=hx.sub (aMx.sum (I:=I.erase i) (b₀:=b₀)
  (fun j hj=>hy _ (mem_erase.mp hj).2 (mem_erase.mp hj).1))
 rwa[add_sub_cancel_left] at hh
end aaa.Gauge
end
end
section
/-! Weighted Gauss order and its first minimizing coefficient. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
def cost(v:abn Φ)(μ:ℚ)(f:Polynomial Φ)(i:ℕ):=v.val (f.coeff i)+μ*i
def score(v:abn Φ)(μ:ℚ)(f:Polynomial Φ):=
 if h:f.support.Nonempty then f.support.inf' h (cost v μ f) else 0
theorem abn.aMY(v:abn Φ)(μ:ℚ)(hi:f.coeff i≠0):
  score v μ f≤v.val (f.coeff i)+μ*i:=by
 have hm:=mem_support_iff.mpr hi
 rw[score,dite_eq_left (show f.support.Nonempty from ⟨_,hm⟩)]
 exact Finset.inf'_le _ hm
theorem abn.coeff(v:abn Φ)(μ:ℚ)(f:Polynomial Φ)(i:ℕ):
  aMy v (f.coeff i) (score v μ f-μ*i):=by
 exact fun hi=>sub_le_iff_le_add.mpr (v.aMY μ hi)
theorem abn.first(v:abn Φ)(μ:ℚ)(hf:f≠0):
  ∃i,f.coeff i≠0∧v.val (f.coeff i)+μ*i=score v μ f ∧
   ∀j,f.coeff j≠0→v.val (f.coeff j)+μ*j=score v μ f→i≤j:=by
 have he:f.support.Nonempty:=support_nonempty.mpr hf
 obtain⟨i,hi,hi'⟩:=Finset.exists_mem_eq_inf' he (cost v μ f)
 let J:=f.support.filter fun j=>cost v μ f j=score v μ f
 have hj:J.Nonempty:=⟨i,mem_filter.mpr ⟨hi,by rw[score,dite_eq_left he,hi']⟩⟩
 obtain⟨hu,hv⟩:=mem_filter.mp (J.min'_mem hj)
 exact⟨_,mem_support_iff.mp hu,hv,fun j h h'=>
  Finset.min'_le J j (mem_filter.mpr ⟨mem_support_iff.mpr h,h'⟩)⟩
theorem aMZ(hf:f≠0)(h:∀i,aMy v (f.coeff i) (α-μ*i)):α≤score v μ f:=by
 obtain⟨i,hi,he,_⟩:=v.first μ hf
 rw[←he]
 exact sub_le_iff_le_add.mp (h i hi)
theorem abn.plain(v:abn Φ)(f:Polynomial Φ)(i:ℕ):
  aMy v (f.coeff i) (score v 0 f):=by simpa using v.coeff 0 f i
theorem abn.low(v:abn Φ)(hm:0≤μ)(hf:f≠0):score v 0 f≤score v μ f:=
 aMZ hf fun i=>(v.plain _ _).mono (sub_le_self _ (by positivity))
theorem abn.high(v:abn Φ)(hm:0≤μ)(hf:f≠0):
  score v μ f≤score v 0 f+μ*f.natDegree:=by
 obtain⟨i,hi,he,_⟩:=v.first 0 hf
 simp only[zero_mul,add_zero] at he
 have h:=v.aMY μ hi
 rw[he] at h
 exact h.trans (by gcongr;exact le_natDegree_of_ne_zero hi)
end aaa.Gauge
end
end
section
/-! Multiplicativity of the weighted Gauss order, breaking ties by the smallest label index. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem abn.product(v:abn Φ)(μ:ℚ)(hf:f≠0)(hg:g≠0):
  score v μ (f*g)=score v μ f+score v μ g:=by
 apply le_antisymm
 · by_contra! he
   obtain⟨i,hi,hi',hi₀⟩:=v.first μ hf
   obtain⟨j,hj,hj',hj₀⟩:=v.first μ hg
   have h:aMx v ((f*g).coeff (i+j)) (score v μ f+score v μ g-μ*((i+j:ℕ):ℚ)):=
    fun ht=>(sub_lt_sub_right he _).trans_le (v.coeff _ _ _ ht)
   rw[coeff_mul] at h
   have hh:(i,j)∈antidiagonal (i+j):=mem_antidiagonal.mpr rfl
   suffices aMx v (f.coeff i*g.coeff j) (score v μ f+score v μ g-μ*((i+j:ℕ):ℚ)) by
    have h₁:=this (mul_ne_zero hi hj)
    rw[v.times _ _ hi hj,Nat.cast_add] at h₁
    linarith
   refine aMx.single (b₀:=fun p:ℕ×ℕ=>f.coeff p.1*g.coeff p.2) hh h ?_
   rintro ⟨r,s⟩ hrs hne hv
   have h₁:=left_ne_zero_of_mul hv
   have h₂:=right_ne_zero_of_mul hv
   have h₃:r+s=i+j:=mem_antidiagonal.mp hrs
   have h₄:=v.aMY μ h₁
   have h₅:=v.aMY μ h₂
   rw[v.times _ _ h₁ h₂,←h₃,Nat.cast_add]
   by_contra! h₆
   have h₇:=hi₀ r h₁ (by linarith)
   have h₈:=hj₀ s h₂ (by linarith)
   exact hne (Prod.ext (by change r=i;omega) (by change s=j;omega))
 refine aMZ (mul_ne_zero hf hg) fun i=> ?_
 rw[coeff_mul]
 refine aMy.sum fun p hp=> ?_
 apply((v.coeff μ f p.1).mul (v.coeff μ g p.2)).mono
 rw[←mem_antidiagonal.mp hp,Nat.cast_add]
 linarith
end aaa.Gauge
end
end
end
