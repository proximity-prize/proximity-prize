import ProximityPrize.SubmissionLower.QuadFineSafe
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 620000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
section
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)

local notation "F₀" => RatFunc k
local notation "ι" => (RatFunc.C : k →+* F₀)
local notation "ιp" => (algebraMap (Polynomial k) F₀)
local notation "Ξ" => (RatFunc.X : F₀)


def HW (H : Frm) (g : k[X]) : k[X] :=
  MvPolynomial.eval ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative]
    (pderiv 3 H)


theorem pack_eval (g : k[X]) (s t : k) (A : Form k) :
    ((pack 2 A).map (run g s t)).eval g.derivative=sample s g A ∧
    ((pack 3 A).map (run g s t)).eval g.derivative=sample t g A := by
  obtain ⟨ha,hb⟩ := map_pack g s t A
  constructor
  · apply RatFunc.algebraMap_injective k
    rw [←eval_map_apply,Polynomial.map_map,ha]
    exact (by simpa only [sub_zero] using at_sample g 0 s A)
  · apply RatFunc.algebraMap_injective k
    rw [←eval_map_apply,Polynomial.map_map,hb]
    exact (by simpa only [sub_zero] using at_sample g 0 t A)


end Fine
end
section
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)

local notation "F₀" => RatFunc k
local notation "ι" => (RatFunc.C : k →+* F₀)
local notation "ιp" => (algebraMap (Polynomial k) F₀)
local notation "Ξ" => (RatFunc.X : F₀)


theorem divided (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H ≤ 7)
    (hQ : degreeOf 2 Q=0) (hq : Q ≠ 0) :
    part H 0 2 * (pulse P Q)^2 +
     (part H 2 1*P^2 + part H 1 1*P*Q + part H 0 1*Q^2) * pulse P Q +
     (part H 3 0*P^3 + part H 2 0*P^2*Q + part H 1 0*P*Q^2 + part H 0 0*Q^3)*Q = 0 := by
  have e := (h.scaled hw (RingHom.id _)).1
  simp only [RingHom.id_apply, pulse_eq P hQ] at e
  refine mul_left_cancel₀ (pow_ne_zero 2 hq) ?_
  rw [mul_zero]
  exact (by ring : _ = part H 0 2 * (Q * pulse P Q)^2 +
     (part H 2 1*P^2 + part H 1 1*P*Q + part H 0 1*Q^2) * Q * (Q * pulse P Q) +
     (part H 3 0*P^3 + part H 2 0*P^2*Q + part H 1 0*P*Q^2 + part H 0 0*Q^3)*Q^3).trans e

theorem face {S : Type} [CommRing S] [IsDomain S]
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H ≤ 7)
    (hQ : degreeOf 2 Q=0) (hq : Q ≠ 0)
    (φ : Form k →+* S) (hφ : φ Q = 0) :
    φ P = 0 ∨ φ (pderiv 2 P) = φ (Rank.side Q) ∨
    φ (part H 0 2) * (φ (pderiv 2 P)-φ (Rank.side Q)) +
    φ (part H 2 1) * φ P = 0 := by
  have he := congrArg φ (divided h hw hQ hq)
  simp only [pulse, map_add, map_sub, map_mul, map_pow, hφ, map_zero,
    zero_mul, mul_zero, add_zero, zero_add, zero_pow (by decide : 2 ≠ 0)] at he
  have hp : φ P ^ 2 * ((φ (pderiv 2 P)-φ (Rank.side Q)) *
      (φ (part H 0 2) * (φ (pderiv 2 P)-φ (Rank.side Q)) +
      φ (part H 2 1) * φ P)) = 0 := by
    linear_combination he
  rw [mul_eq_zero, mul_eq_zero, sub_eq_zero] at hp
  exact hp.imp_left (fun ha => eq_zero_of_pow_eq_zero ha)

end Fine

end
end Aster71.Plane.QuadTaylor.Singular
end
