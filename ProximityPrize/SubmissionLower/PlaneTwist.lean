import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.UniqueFactorization
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Quad.Dense
open MvPolynomial Finset IsLocalRing
open scoped Classical
variable{k L Φ:Type} [Field k][Field L][Field Φ]
set_option maxHeartbeats 1400000
abbrev Tri(K:Type) [CommSemiring K]:=MvPolynomial (Fin 3) K

def injects{ι:Type}(Λ:Finset ι)(Y T Z:ι→ L):Prop:=
 ∀A:Tri L,degreeOf 0 A≤810→degreeOf 1 A≤17→degreeOf 2 A≤289 →
  (∀z∈Λ,eval ![Y z,T z,Z z] A=0)→ A=0

private theorem normalize(R:ValuationSubring Φ){P:Tri Φ}(hp:P≠0):
  ∃(U:Tri R) (q:Φ),q≠0 ∧
   MvPolynomial.map R.subtype U=C q⁻¹*P∧MvPolynomial.map (residue R) U≠0 ∧
   ∀i,degreeOf i (MvPolynomial.map (residue R) U)≤degreeOf i P:=by
 obtain⟨j,hj,hj'⟩:=P.support.exists_max_image (fun i=>R.valuation (P.coeff i))
  (support_nonempty.mpr hp)
 let q:=P.coeff j
 have hq:q≠0:=mem_support_iff.mp hj
 have hcoeff (i:Fin 3 →₀ ℕ) (h:i∈P.support):
   ∃a:R,R.subtype a=q⁻¹*P.coeff i:=by
  obtain⟨a,ha⟩:=(R.valuation_le_iff (P.coeff i) q).mp (hj' i h)
  refine⟨a,?_⟩
  change (a:Φ)=_
  rw[←ha,mul_comm (a:Φ),←mul_assoc,inv_mul_cancel₀ hq,one_mul]
 choose! f hf using hcoeff
 let U:Tri R:= ∑i∈P.support,monomial i (f i)
 have hu:MvPolynomial.map R.subtype U=C q⁻¹*P:=by
  conv_rhs=>rw[P.as_sum,Finset.mul_sum]
  unfold U
  rw[map_sum]
  refine sum_congr rfl fun i hi=> ?_
  rw[map_monomial,hf i hi,C_mul_monomial]
 refine⟨U,q,hq,hu,?_,?_⟩
 · have hjU:U.coeff j=1:=by
    apply(show Function.Injective R.subtype from Subtype.val_injective)
    rw[←coeff_map,hu,coeff_C_mul,map_one]
    exact inv_mul_cancel₀ hq
   intro he
   have:=congrArg (fun p:Tri (ResidueField R)=>p.coeff j) he
   simp[coeff_map,hjU] at this
 intro i
 have hle:degreeOf i (MvPolynomial.map (residue R) U)≤degreeOf i U:=by
  simp only[degreeOf_eq_sup]
  exact Finset.sup_mono (support_map_subset ..)
 have hdeg:degreeOf i (MvPolynomial.map R.subtype U)=degreeOf i U:=by
  simp only[degreeOf_eq_sup,support_map_of_injective _
   (show Function.Injective R.subtype from Subtype.val_injective)]
 refine hle.trans (hdeg.symm.trans_le ?_)
 rw[hu]
 exact degreeOf_C_mul_le ..

theorem lift(R:ValuationSubring Φ){ι:Type}{Λ:Finset ι}{Y T Z:ι→R}
  (h:injects Λ (residue R ∘ Y) (residue R ∘ T) (residue R ∘ Z)):
  injects Λ (R.subtype ∘ Y) (R.subtype ∘ T) (R.subtype ∘ Z):=by
 intro A h₀ h₁ h₂ he
 by_contra ha
 obtain⟨U,q,hq,hu,hne,hd⟩:=normalize R ha
 apply hne
 refine h _ ((hd 0).trans h₀) ((hd 1).trans h₁) ((hd 2).trans h₂) ?_
 intro z hz
 have H (K:Type) [Field K] (ι:R →+* K):
   eval ![(ι ∘ Y) z,(ι ∘ T) z,(ι ∘ Z) z] (MvPolynomial.map ι U) =
    ι (eval ![Y z,T z,Z z] U):=by
  have hf:(![ (ι ∘ Y) z,(ι ∘ T) z,(ι ∘ Z) z]:Fin 3→K) =
    ι ∘ (![Y z,T z,Z z]:Fin 3→R):=by
   funext i
   fin_cases i<;>rfl
  rw[hf,eval_map,eval₂_comp]
 have hx:=H Φ R.subtype
 rw[hu,map_mul,he z hz,mul_zero] at hx
 have hx':eval ![Y z,T z,Z z] U=0:=
  (show Function.Injective R.subtype from Subtype.val_injective) (hx.symm.trans (map_zero _).symm)
 rw[H,hx',map_zero]

def Triples(Λ:Finset k)(g:k→ Polynomial k):Prop:=
 ∀P:MvPolynomial (Fin 3) (Polynomial k),P.degreeOf 0≤72→ P.degreeOf 1≤16 →
  P.degreeOf 2≤8→(∀z∈Λ,MvPolynomial.eval
   ![g z,(g z).derivative,(g z).derivative.derivative] P=0)→ P=0

end Aster71.Plane.Quad.Dense
end
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000
noncomputable section
namespace Aster71.Plane.Quad.Dense
open MvPolynomial
open scoped Classical
abbrev Roof(E:Type) [CommSemiring E]:=MvPolynomial (Fin 4) E

namespace Quadratic
variable{E:Type} [CommRing E][IsDomain E]
def quadraticEquiv:MvPolynomial (Fin 4) E ≃ₐ[E] Polynomial (Tri E):=
 (MvPolynomial.renameEquiv E (finRotate 4)).trans (MvPolynomial.finSuccEquiv E 3)

private lemma rotate_last:finRotate 4 (3:Fin 4)=0:=finRotate_last

private lemma rotate_castSucc(i:Fin 3):finRotate 4 i.castSucc=i.succ:=
 finRotate_of_lt i.isLt

@[simp] theorem quadraticEquiv_C (a:E):
  quadraticEquiv (MvPolynomial.C a)=Polynomial.C (MvPolynomial.C a):=by
 simp[quadraticEquiv,MvPolynomial.finSuccEquiv_apply]

@[simp] theorem quadraticEquiv_X_last:
  quadraticEquiv (MvPolynomial.X (R:=E) (3:Fin 4))=Polynomial.X:=by
 simp[quadraticEquiv,rotate_last,MvPolynomial.finSuccEquiv_X_zero]

@[simp] theorem quadraticEquiv_X_lower (i:Fin 3):
  quadraticEquiv (MvPolynomial.X (R:=E) i.castSucc)=Polynomial.C (MvPolynomial.X i):=by
 simp[quadraticEquiv,rotate_castSucc,MvPolynomial.finSuccEquiv_X_succ]

theorem quadraticEquiv_natDegree(F:MvPolynomial (Fin 4) E):
  (quadraticEquiv F).natDegree=F.degreeOf 3:=by
 rw[quadraticEquiv,AlgEquiv.trans_apply,MvPolynomial.natDegree_finSuccEquiv,
  MvPolynomial.renameEquiv_apply, ←rotate_last,MvPolynomial.degreeOf_rename_of_injective]
 exact(finRotate 4).injective

def exponent(m:Fin 3 →₀ ℕ)(j:ℕ):Fin 4 →₀ ℕ:=
 Finsupp.mapDomain (finRotate 4).symm (m.cons j)

@[simp] theorem exponent_lower (m:Fin 3 →₀ ℕ) (j:ℕ) (i:Fin 3):
  exponent m j i.castSucc=m i:=by
 simp only[exponent,Finsupp.mapDomain_equiv_apply,Equiv.symm_symm,rotate_castSucc,
  Finsupp.cons_succ]

@[simp] theorem exponent_last (m:Fin 3 →₀ ℕ) (j:ℕ):
  exponent m j 3=j:=by
 simp only[exponent,Finsupp.mapDomain_equiv_apply,Equiv.symm_symm,rotate_last,
  Finsupp.cons_zero]

theorem coeff_quadraticEquiv(F:MvPolynomial (Fin 4) E)(j:ℕ)(m:Fin 3 →₀ ℕ):
  ((quadraticEquiv F).coeff j).coeff m=F.coeff (exponent m j):=by
 rw[quadraticEquiv,AlgEquiv.trans_apply,MvPolynomial.finSuccEquiv_coeff_coeff,
  MvPolynomial.renameEquiv_apply]
 have he:Finsupp.mapDomain (finRotate 4) (exponent m j)=m.cons j:=by
  ext i
  simp only[exponent,Finsupp.mapDomain_equiv_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
 rw[←he,MvPolynomial.coeff_rename_mapDomain _ (finRotate 4).injective]


theorem read_point(u:Fin 3→E)(x:E)(F:Roof E):
  (quadraticEquiv F).eval₂ (MvPolynomial.eval u) x =
   MvPolynomial.eval ![u 0,u 1,u 2,x] F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp
 | add F G hF hG=>simp[hF,hG]
 | mul_X F i hF=>
  refine Fin.lastCases ?_ (fun j=> ?_) i
  · rw[show Fin.last 3=(3:Fin 4) by decide,map_mul,map_mul,
     quadraticEquiv_X_last,Polynomial.eval₂_mul,Polynomial.eval₂_X,hF,eval_X]
    rfl
  · rw[map_mul,map_mul,quadraticEquiv_X_lower,Polynomial.eval₂_mul,Polynomial.eval₂_C,
     hF,eval_X,eval_X]
    fin_cases j<;>rfl

def part(H:Roof E)(i:ℕ):=(quadraticEquiv H).coeff i

theorem display(H:Roof E)(hH:H.degreeOf 3=2):
  quadraticEquiv H=Polynomial.C (part H 2)*Polynomial.X^2 +
   Polynomial.C (part H 1)*Polynomial.X+Polynomial.C (part H 0):=by
 have hd:=(quadraticEquiv_natDegree H).trans hH
 have he:=Polynomial.as_sum_range_C_mul_X_pow' (quadraticEquiv H) (n:=3) (by omega)
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_one,pow_zero,mul_one] at he
 unfold part
 linear_combination he

theorem support{H:Roof E}(hy:H.degreeOf 0≤18)
  (hw:∀i∈H.support,i 1+2*i 2+3*i 3≤7)(j:ℕ)(hj:j≤2):
  degreeOf 0 (part H j)≤18∧degreeOf 1 (part H j)+3*j≤7 ∧
   2*degreeOf 2 (part H j)+3*j≤7:=by
 have h (i:Fin 3 →₀ ℕ) (hi:i∈(part H j).support):
   i 0≤18∧i 1+3*j≤7∧2*i 2+3*j≤7:=by
  have hq:exponent i j∈H.support:=by
   rw[mem_support_iff, ←coeff_quadraticEquiv]
   exact mem_support_iff.mp hi
  have he:=hw _ hq
  have hh:=(le_degreeOf_of_mem_support 0 hq).trans hy
  have h₀:exponent i j 0=i 0:=exponent_lower i j 0
  have h₁:exponent i j 1=i 1:=exponent_lower i j 1
  have h₂:exponent i j 2=i 2:=exponent_lower i j 2
  rw[h₀] at hh
  rw[h₁,h₂,exponent_last] at he
  omega
 have hx (i:Fin 3) (n:ℕ) (ht:∀r∈(part H j).support,r i≤n):
   degreeOf i (part H j)≤n:=by
  rw[degreeOf_eq_sup]
  exact Finset.sup_le ht
 have h₁:=hx 1 (7-3*j) (fun i hi=>by have:=h i hi;omega)
 have h₂:=hx 2 ((7-3*j)/2) (fun i hi=>by have:=h i hi;omega)
 exact⟨hx 0 18 (fun i hi=>(h i hi).1),by omega,by omega⟩

def coeff_minor(F G:Roof E)(i j:ℕ):Tri E:=
 part F i*part G j-part F j*part G i

def eliminant(H G:Roof E):=coeff_minor H G 2 0^2 -
 coeff_minor H G 2 1*coeff_minor H G 1 0




theorem value_zero{H:Roof E}{u:Fin 3→E}{x:E}(hH:degreeOf 3 H=2)
  (he:eval ![u 0,u 1,u 2,x] H=0):
  eval u (part H 2)*x^2+eval u (part H 1)*x+eval u (part H 0)=0:=by
 rw[←read_point u x,display H hH] at he
 simpa only[Polynomial.eval₂_mul,Polynomial.eval₂_add,Polynomial.eval₂_pow,
  Polynomial.eval₂_C,Polynomial.eval₂_X] using he


theorem eliminate{H G:Roof E}(u:Fin 3→E)(x:E)
  (hH:degreeOf 3 H=2)(hG:degreeOf 3 G=2)
  (he:eval ![u 0,u 1,u 2,x] H=0)(ge:eval ![u 0,u 1,u 2,x] G=0):
  eval u (eliminant H G)=0:=by
 have hh:=value_zero (u:=u) hH he
 have hg:=value_zero (u:=u) hG ge
 have h₁:eval u (coeff_minor H G 2 0)= -eval u (coeff_minor H G 2 1)*x:=by
  simp only[coeff_minor,map_mul,map_sub]
  linear_combination eval u (part H 2)*hg-eval u (part G 2)*hh
 have h₂:eval u (coeff_minor H G 1 0)=eval u (coeff_minor H G 2 1)*x^2:=by
  simp only[coeff_minor,map_mul,map_sub]
  linear_combination eval u (part H 1)*hg-eval u (part G 1)*hh
 rw[eliminant,map_sub,map_pow,map_mul,h₁,h₂]
 ring


open Polynomial in
private theorem reduced{R:Type} [CommRing R][IsDomain R]
  {p:Polynomial R}(hp:Prime p)(hd:p.natDegree=2)
  (a b c u v w:R)(ha:a≠0)
  (h:p=Polynomial.C a*Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c)(h₁:a*w-b*v+c*u=0)(h₂:v^2-u*w=0):
  u=0∧v=0:=by
 have hsmall (r s:R) (hs:p∣(Polynomial.C r*Polynomial.X+Polynomial.C s)):r=0:=by
  have he:Polynomial.C r*Polynomial.X+Polynomial.C s=0:=by
   by_contra hn
   have hu:(Polynomial.C r*Polynomial.X+Polynomial.C s).natDegree≤1:=
    (natDegree_add_le ..).trans (max_le ((natDegree_mul_le ..).trans (by simp)) (by simp))
   exact(show ¬p.natDegree≤1 from by omega) ((natDegree_le_of_dvd hs hn).trans hu)
  simpa using congrArg (fun q:Polynomial R=>q.coeff 1) he
 have hc:p∣(Polynomial.C u*Polynomial.X+Polynomial.C v)*(Polynomial.C (a*u)*Polynomial.X+Polynomial.C (b*u-a*v)):=by
  refine⟨Polynomial.C (u^2),?_⟩
  rw[h]
  have hm:=congrArg (Polynomial.C (R:=R)) h₁
  have hn:=congrArg (Polynomial.C (R:=R)) h₂
  simp only[map_mul,map_add,map_zero,map_sub,map_pow] at hm hn ⊢
  linear_combination -(Polynomial.C u)*hm-(Polynomial.C a)*hn
 have hu:u=0:=by
  rcases hp.dvd_or_dvd hc with hl|hr
  · exact hsmall _ _ hl
  · exact(mul_eq_zero.mp (hsmall _ _ hr)).resolve_left ha
 exact⟨hu,by simpa[hu] using h₂⟩


theorem associated{H G:Roof E}(hH:degreeOf 3 H=2)(hG:degreeOf 3 G=2)
  (hh:Prime H)(hg:Prime G)(he:eliminant H G=0):Associated H G:=by
 let p:=quadraticEquiv H
 let q:=quadraticEquiv G
 have hp:Prime p:=(MulEquiv.prime_iff quadraticEquiv).mpr hh
 have hd:p.natDegree=2:=(quadraticEquiv_natDegree H).trans hH
 have ha:part H 2≠0:=by
  change p.coeff 2≠0
  rw[←hd,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
 have h₁:part H 2*coeff_minor H G 1 0-part H 1*coeff_minor H G 2 0 +
   part H 0*coeff_minor H G 2 1=0:=by
  unfold coeff_minor
  ring
 obtain⟨h₂,h₃⟩:=reduced hp hd _ _ _ _ _ _ ha (display H hH) h₁ he
 have hq:p∣Polynomial.C (part H 2)*q:=by
  refine⟨Polynomial.C (part G 2),?_⟩
  unfold p q
  rw[display H hH,display G hG]
  have hu:=congrArg Polynomial.C h₂
  have hv:=congrArg Polynomial.C h₃
  simp only[coeff_minor,map_mul,map_sub,map_zero] at hu hv
  linear_combination Polynomial.X*hu+hv
 have hdiv:p∣q:=(hp.dvd_or_dvd hq).resolve_left (fun hs=>by
  have he:=Polynomial.natDegree_le_of_dvd hs (Polynomial.C_ne_zero.mpr ha)
  rw[hd,Polynomial.natDegree_C] at he
  omega)
 refine hh.irreducible.associated_of_dvd hg.irreducible ?_
 simpa[p,q] using map_dvd quadraticEquiv.symm hdiv

end Quadratic


variable{k:Type} [Field k]{Λ:Finset k}{g:k→ Polynomial k}
variable{H G:Roof (Polynomial k)}

def equations(Λ:Finset k)(g:k→ Polynomial k)(H:Roof (Polynomial k)):Prop:=
 ∀z∈Λ,eval ![g z,(g z).derivative,(g z).derivative.derivative,
    (g z).derivative.derivative.derivative] H=0




end Aster71.Plane.Quad.Dense
end
