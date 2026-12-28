import ProximityPrize.SubmissionLower.LegacyPart179
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.FieldTheory.Minpoly.Field
import ArkLib.ToMathlib.RingTheory.MvPolynomial.CoefficientEvaluation

set_option linter.all false
set_option Elab.async false

-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Koala7000.StaticSurface
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (sectionIdeal)
open K1_13_6_2_4_1 (positiveDiagonal positiveDiagonal_apply)
open Low48BentCycle (diagonalExponents mixedDegree)
open Koala6971.Order2 (Source2 hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (toGeo5 ext5 ext5_colon ext5_sup_span LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7000.StaticDiff
open scoped Polynomial BigOperators
noncomputable section
def embedL4 : MvPolynomial (Fin 4) L →+* Poly4 :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L BaseField))
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
      MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)]
lemma isZFree_embedL4 (R0 : MvPolynomial (Fin 4) L) : IsZFree (embedL4 R0) := by
  induction R0 using MvPolynomial.induction_on with
  | C c => simpa [embedL4] using isZFree_C (algebraMap L BaseField c)
  | add p q hp hq => rw [map_add]; exact isZFree_add hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine isZFree_mul hp ?_
    fin_cases i
    · intro m hm; rw [embedL4, MvPolynomial.eval₂Hom_X'] at hm
      change m ∈ (MvPolynomial.X 0 : Poly4).support at hm
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
    · intro m hm; rw [embedL4, MvPolynomial.eval₂Hom_X'] at hm
      change m ∈ (MvPolynomial.X 1 : Poly4).support at hm
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
    · intro m hm; rw [embedL4, MvPolynomial.eval₂Hom_X'] at hm
      change m ∈ (MvPolynomial.X 2 : Poly4).support at hm
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
    · rw [embedL4, MvPolynomial.eval₂Hom_X']; exact isZFree_C _
def zvCoeff4 (P : Source2) (i j : ℕ) : MvPolynomial (Fin 4) L :=
  ∑ e ∈ P.support,
    ∑ a ∈ (P.coeff e).support,
      MvPolynomial.monomial
        (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2) + Finsupp.single 3 a)
        (((P.coeff e).coeff a).coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j))
end
end Koala7000.StaticSurface
end
