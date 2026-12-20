import ProximityPrize.SubmissionLower.Bezout4Cap7014
import ProximityPrize.SubmissionLower.SeedCharge7044

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Five

open Polynomial MvPolynomial Finset
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE OfDim sectionIdeal pointIdeal dim_le_after_section)
open K1_13_6_2_4_1 (Grade positiveDiagonal positiveDiagonal_apply unitGrade squarefree
  forms_of_counts)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal
  gradedIdeal_homogeneous mixedDegree_eq properCut mixedDegree_nonneg diagonal_hilbert
  gradedIdeal_degree_le)
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc
  emb45Exp_apply_last emb45Exp_zero emb45Exp_add emb45Exp_single toGeo5 proj54 ext5
  proj54_toGeo5 proj54_X_last proj54_rename ker_proj54 mem_ext5_iff
  lastSlotSet lastSlotSet_finite instFiniteLastSlotSet lastSlotSet_nsmul_finite
  zero_mem_nsmul_lastSlotSet DimLE4 OfDim4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Seed
open scoped BigOperators Pointwise ENat
noncomputable section

abbrev Poly5 := Polynomial Poly4
abbrev Jets5 := MvPolynomial (Fin 5) BaseField
abbrev Geo4 := MvPolynomial (Fin 4) GeoField

def pack (K : Type*) [Field K] :
    Polynomial (MvPolynomial (Fin 4) K) ≃ₐ[K] MvPolynomial (Fin 5) K :=
  let j : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 5) K := MvPolynomial.rename Fin.castSucc
  AlgEquiv.ofAlgHom
    (Polynomial.eval₂AlgHom j (MvPolynomial.X 4) (fun _ => Commute.all _ _))
    (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
      Polynomial.C (MvPolynomial.X 2), Polynomial.C (MvPolynomial.X 3), Polynomial.X])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [j])
    (by
      apply Polynomial.algHom_ext'
      · apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [j]
      · simp)

lemma pack_C {K : Type*} [Field K] (p : MvPolynomial (Fin 4) K) :
    pack K (Polynomial.C p) = MvPolynomial.rename Fin.castSucc p := by simp [pack]

lemma pack_X {K : Type*} [Field K] :
    pack K Polynomial.X = MvPolynomial.X 4 := by simp [pack]

def send : Jets5 →+* GeoJets5 := MvPolynomial.map (algebraMap BaseField GeoField)

def up : Poly5 →+* GeoJets5 := send.comp (pack BaseField).toAlgHom.toRingHom

def geo (I : Ideal Poly5) : Ideal GeoJets5 := I.map up

lemma up_C (p : Poly4) : up (Polynomial.C p) = toGeo5 p := by
  change send (pack _ _) = _
  rw [pack_C]
  simp [send,toGeo5,MvPolynomial.map_rename]

lemma up_X : up Polynomial.X = MvPolynomial.X 4 := by
  change send (pack _ _) = _
  rw [pack_X]
  simp [send]

lemma geo_eq (I : Ideal Poly5) :
    geo I = (I.map (pack BaseField)).map send := (Ideal.map_map _ _).symm

lemma geo_cylinder (S : Ideal Poly4) : geo (S.map Polynomial.C) = S.map toGeo5 := by
  unfold geo
  rw [Ideal.map_map,show up.comp Polynomial.C = toGeo5 from RingHom.ext up_C]


end
end Koala7044.Five
