import ProximityPrize.SubmissionBinaryLower.QuarticPencil6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
import ProximityPrize.SubmissionBinaryLower.B6401Table4Common
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

open Polynomial B6407ExteriorHasse
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

/-- Only the supplied high sites are needed to force the global Hasse equation. -/
theorem operator_zero_on {I : Type*} (x : I↪K) (y : I→ K) (high : Finset I)
    (a c M κ : K[X]) (hκ : hasseDeriv 2 M=κ*M.derivative) (kd : κ.natDegree≤0)
    (cube : ∀ i∈high,(X-C (x i))^3∣a*(C (y i))^4+c)
    (dom : ∀ i∈high,M.eval (x i)=0)
    (degree : 2*a.natDegree+M.natDegree+c.natDegree<4*high.card) :
    op a κ (M*c)=0 := by
  let x' : ↥high ↪ K := ⟨fun i => x i.val, x.injective.comp Subtype.val_injective⟩
  apply operator_zero x' (fun i => y i.val) a c M κ hκ kd
    (fun i => cube i.val i.property) (fun i => dom i.val i.property)
  simpa only [Fintype.card_coe] using degree

/-- A common factor of the numerator and denominator scales the operator
cubically. No derivative assumption on the common factor is needed. -/
theorem op_common_factor (g a κ J : K[X]) :
    op (g*a) κ (g*J)=g^3*op a κ J := by
  unfold op
  simp only [hasse2_mul,derivative_mul]
  have two : (2:K[X])=0 := CharP.cast_eq_zero _ 2
  linear_combination two*(g^2*a^2*g.derivative*J.derivative+
    (g^2*a^2*hasseDeriv 2 g+g*a^2*g.derivative^2+
      2*g^2*a*a.derivative*g.derivative+κ*g^2*a^2*g.derivative)*J)





end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle
