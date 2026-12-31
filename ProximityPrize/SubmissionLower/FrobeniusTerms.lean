import Mathlib.RingTheory.MvPolynomial.MonomialOrder
set_option Elab.async false

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Layers.Frob
open MvPolynomial Finset
open scoped Classical
def block{E:Type} [Field E](q:ℕ)(r:Fin 4→ℕ)
  (H:MvPolynomial (Fin 4) E):=
 ∑e∈H.support.filter (fun e=> ∀i,e i%q=r i),monomial e (H.coeff e)

def remCode(q:ℕ)(e:Fin 4 →₀ ℕ):=
 MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm (fun i=>e i%q))

end Aster71.Layers.Frob
end
