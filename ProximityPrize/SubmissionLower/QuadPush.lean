import ProximityPrize.SubmissionLower.QuadFiberCount
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Rank
section
set_option linter.all false
open MvPolynomial
variable{k:Type} [Field k]
abbrev Six(k:Type) [Field k]:=MvPolynomial (Fin 6) k

def axes(P:Form k):Six k:=rename (fun i:Fin 4=>(i.castSucc).castSucc) P

def D(F:Six k):Six k:=
 pderiv 0 F+X 2*pderiv 1 F+X 4*pderiv 2 F+X 5*pderiv 4 F

def baseRow(P Q:Form k):Six k:=axes Q*X 4-axes P

def see(β y v z a b:k):Six k →+* k:=eval ![β,y,v,z,a,b]

def rowMinor(F G:Six k):Six k:=
 pderiv 3 F*pderiv 3 (pderiv 3 G)-pderiv 3 G*pderiv 3 (pderiv 3 F)

def Good(P Q:Form k)(β y v z:k):Prop:=
 let F:=baseRow P Q
 (∀a b:k,let ε:=see β y v z a b
   ε F=0∧ε (D F)=0∧ε (D (D F))=0∧ε (axes Q)=0∧ε (D (axes Q))=0) ∧
 ∃u u₂ u₁ u₀ w w₂ w₁ w₀:k,u≠0∧u₂≠0∧w≠0∧w₂≠0 ∧
  ∀a b:k,see β y v z a b (D (D (D F))*rowMinor F (D F)) =
   (u*b+u₂*a^2+u₁*a+u₀)*(w*b+w₂*a^2+w₁*a+w₀)

def Regular(P Q:Form k)(β:k):Prop:=
 ∀A:MvPolynomial (Fin 2) k,A≠0 →
  ∃y v z:k,eval ![y,v] A≠0∧Good P Q β y v z

end
section
open MvPolynomial
variable{k:Type} [Field k]
def push:MvPolynomial (Fin 4) (Polynomial k) →+* Six k:=
 eval₂Hom (Polynomial.eval₂RingHom C (MvPolynomial.X 0)) ![MvPolynomial.X 1,MvPolynomial.X 2,MvPolynomial.X 4,MvPolynomial.X 5]
end
end Aster71.Plane.QuadTaylor.Rank
end
