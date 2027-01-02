import ProximityPrize.SubmissionLower.Arc029
import Mathlib.RingTheory.Polynomial.IsIntegral
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace aaa.Plane.bcB
open Polynomial
theorem bcZ{K Φ:Type} [Field K][Field Φ][Algebra K Φ]
  {f:Polynomial Φ}{i:ℕ}(hm:f.Monic)
  (hi:Transcendental K (f.coeff i)):
  Transcendental K (AdjoinRoot.root f):=by
 intro ha
 obtain⟨p,hp,hv⟩:=ha.isIntegral
 change Polynomial.aeval (AdjoinRoot.root f) p=0 at hv
 rw[AdjoinRoot.aeval_eq_of_algebra,AdjoinRoot.mk_eq_zero] at hv
 exact hi (Polynomial.isIntegral_coeff_of_dvd p f hp hm hv i).isAlgebraic
abbrev bcD(E:Type) {Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  (f:Polynomial Φ)[Fact (Irreducible f)]:=
 IntermediateField.adjoin E ({AdjoinRoot.root f}:Set (AdjoinRoot f))
end aaa.Plane.bcB
end
