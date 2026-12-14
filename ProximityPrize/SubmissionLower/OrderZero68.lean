import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.JetTotal68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/OrderZeroPresentation.lean
noncomputable section

namespace PolynomialDifferential

open Polynomial MvPolynomial

universe u

variable {F : Type u} [CommSemiring F]

/-- For an order-zero differential polynomial, total jet degree is its degree in `Y₀`. -/
theorem jetTotalDegree_eq_jetDegree_zero (Q : DifferentialPolynomial F 0) :
    jetTotalDegree Q = jetDegree Q 0 := by
  classical
  rw [jetTotalDegree, jetDegree,
    ← MvPolynomial.weightedTotalDegree_piSingle (some (0 : Fin 1))]
  congr 1
  funext i
  cases i with
  | none => simp [jetDegreeWeight]
  | some j =>
    fin_cases j
    simp [jetDegreeWeight]

/-- Reindex the order-zero variables so `Y₀` is the outer variable and `X` is its coefficient.
-/
def orderZeroVariableEquiv : JetVariable 0 ≃ Fin 2 :=
  (_root_.finSuccEquiv 1).symm.trans (Equiv.swap 0 1)

/-- Regard an order-zero differential equation as a polynomial in `Y₀` over `(Polynomial F)`. -/
def orderZeroAsPolynomial (Q : DifferentialPolynomial F 0) : (Polynomial (Polynomial F)) :=
  Polynomial.map (MvPolynomial.uniqueAlgEquiv F (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv F 1 (MvPolynomial.rename orderZeroVariableEquiv Q))

/-- Convert a polynomial in `Y₀` over `(Polynomial F)` to an order-zero differential equation. -/
def orderZeroOfPolynomial (R : (Polynomial (Polynomial F))) : DifferentialPolynomial F 0 :=
  (MvPolynomial.renameEquiv F orderZeroVariableEquiv).symm
    ((MvPolynomial.finSuccEquiv F 1).symm
      ((Polynomial.mapEquiv
        (MvPolynomial.uniqueAlgEquiv F (Fin 1)).toRingEquiv).symm R))

/-- Converting a polynomial to an order-zero equation and back returns that polynomial. -/
@[simp]
theorem orderZeroAsPolynomial_orderZeroOfPolynomial (R : (Polynomial (Polynomial F))) :
    orderZeroAsPolynomial (orderZeroOfPolynomial R) = R := by
  unfold orderZeroAsPolynomial orderZeroOfPolynomial
  rw [← MvPolynomial.renameEquiv_apply, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]
  change (Polynomial.mapEquiv
    (MvPolynomial.uniqueAlgEquiv F (Fin 1)).toRingEquiv)
      ((Polynomial.mapEquiv
        (MvPolynomial.uniqueAlgEquiv F (Fin 1)).toRingEquiv).symm R) = R
  exact RingEquiv.apply_symm_apply _ R

/-- The total jet degree of an order-zero equation is the degree of its outer polynomial. -/
theorem orderZeroOfPolynomial_jetTotalDegree (R : (Polynomial (Polynomial F))) :
    jetTotalDegree (orderZeroOfPolynomial R) = R.natDegree := by
  rw [jetTotalDegree_eq_jetDegree_zero, jetDegree]
  have hdegree : degreeOf (0 : Fin 2)
      (MvPolynomial.rename orderZeroVariableEquiv (orderZeroOfPolynomial R)) =
        degreeOf (some (0 : Fin 1)) (orderZeroOfPolynomial R) := by
    have hrename := MvPolynomial.degreeOf_rename_of_injective
      orderZeroVariableEquiv.injective (some (0 : Fin 1))
        (p := orderZeroOfPolynomial R)
    rw [show orderZeroVariableEquiv (some (0 : Fin 1)) = (0 : Fin 2) by decide] at hrename
    exact hrename
  rw [← hdegree, ← MvPolynomial.natDegree_finSuccEquiv]
  have hmapdeg := Polynomial.natDegree_map_eq_of_injective
    (f := (MvPolynomial.uniqueAlgEquiv F (Fin 1)).toRingHom)
    (MvPolynomial.uniqueAlgEquiv F (Fin 1)).injective
    (MvPolynomial.finSuccEquiv F 1
      (MvPolynomial.rename orderZeroVariableEquiv (orderZeroOfPolynomial R)))
  rw [← hmapdeg]
  change (orderZeroAsPolynomial (orderZeroOfPolynomial R)).natDegree = R.natDegree
  exact congrArg Polynomial.natDegree (orderZeroAsPolynomial_orderZeroOfPolynomial R)

end PolynomialDifferential
