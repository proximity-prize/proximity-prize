import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option Elab.async false
namespace Koala6971.TrimBank.Window2421
noncomputable section
variable {R : Type} [CommRing R]

def localJets (C : ℕ) (t Z A D E : R) : Set R :=
  {f | ∃ i l a b c : ℕ, l ≤ C ∧ a+b+c ≤ 6789 ∧ b+2*c ≤ 2258 ∧
      a+b+c+2*(b+c) ≤ 10480 ∧
      f = t^i * Z^l * (Z+t*A)^a * (A+t*D)^b * (D+t*E)^c}

end
end Koala6971.TrimBank.Window2421
