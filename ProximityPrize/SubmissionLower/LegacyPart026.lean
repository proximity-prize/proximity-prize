-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart025

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped Polynomial
variable {F : Type*} [Field F] {d g a r H B W : ℕ}
def fee (d g a r : ℕ) : JetVariable d → ℕ
  | none => g
  | some j => a + r * j.val
theorem fee_eval (u : InExp d) :
    Finsupp.weight (fee d 0 a r) u =
      a * totalJetDegree u + r * fullDerivativeJetWeight u := by
  rw [Finsupp.weight_eq_sum,Fintype.sum_option,← degree_in,← weight_in,deg,wt,
    Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  simp only [fee,smul_eq_mul,mul_zero,zero_add]
  apply sum_congr rfl
  intro j _
  simp only [inJet]
  ring
structure Limits {A : Type*} [CommRing A] (H B W : ℕ) (p : MvPolynomial (JetVariable d) A) : Prop where
  label : WeightCap (fee d 1 0 0) H p
  jets : WeightCap (fee d 0 1 0) B p
  index : WeightCap (fee d 0 0 1) W p
variable {ι : Type*} {D m L : ℕ} {x : ι ↪ F} {w : ι → (Polynomial F)}
theorem Limits.mapped {A E : Type*} [CommRing A] [CommRing E] {p : MvPolynomial (JetVariable d) A}
    (h : Limits H B W p) (φ : A →+* E) : Limits H B W (MvPolynomial.map φ p) :=
  ⟨h.label.mapped φ,h.jets.mapped φ,h.index.mapped φ⟩
end Koala73.Geometry
end
end
