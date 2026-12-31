import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Field.Subfield.Basic
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.Quad
open Polynomial
/-- Monic factors over the larger field have coefficients algebraic over the
smaller field, even when the original polynomial is not monic. -/
theorem coeff_algebraic{Φ:Type} [Field Φ]{F:Subfield Φ}{p f:Polynomial Φ}
  (hp:p≠0)(hd:f∣p)(hm:f.Monic)
  (hc:∀j,p.coeff j∈F)(i:ℕ):IsAlgebraic F (f.coeff i):=by
 have hl:p∈Polynomial.lifts (algebraMap F Φ):=by
  refine(lifts_iff_coeff_lifts p).mpr fun j=> ?_
  exact⟨⟨p.coeff j,hc j⟩,rfl⟩
 obtain⟨q,hq⟩:=(lifts_iff_set_range p).mp hl
 have hn:q≠0:=by intro he;rw[he,Polynomial.map_zero] at hq;exact hp hq.symm
 apply IsIntegral.isAlgebraic
 apply isIntegral_coeff_of_dvd _ f (monic_mul_leadingCoeff_inv hn) hm
 rw[Polynomial.map_mul,hq]
 exact dvd_mul_of_dvd_left hd _

end Aster71.Plane.Quad
end
