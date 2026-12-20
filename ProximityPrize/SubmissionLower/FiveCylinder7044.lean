import ProximityPrize.SubmissionLower.FiveExtend7044
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.Quotient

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

def ground (S : Ideal Poly4) : Ideal Geo4 := S.map (MvPolynomial.map (algebraMap BaseField GeoField))

lemma ground_pack (S : Ideal Poly4) :
    ((ground S).map Polynomial.C).map (pack GeoField) = geo (S.map Polynomial.C) := by
  rw [geo_cylinder]
  change Ideal.map (pack GeoField).toRingEquiv.toRingHom ((ground S).map Polynomial.C) = _
  rw [ground,Ideal.map_map,Ideal.map_map]
  apply congrArg (fun f : Poly4 →+* GeoJets5 => S.map f)
  apply RingHom.ext
  intro p
  exact pack_C (MvPolynomial.map (algebraMap BaseField GeoField) p)

def baseQuot (S : Ideal Poly4) : (GeoJets5 ⧸ ext5 S) ≃+* (Geo4 ⧸ ground S) := by
  let φ := (Ideal.Quotient.mk (ground S)).comp proj54.toRingHom
  have he : ext5 S = RingHom.ker φ := by
    ext g
    rw [Koala7000.Bezout3Cap.mem_ext5_iff,RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨MvPolynomial.rename Fin.castSucc q,?_⟩
    change Ideal.Quotient.mk _ (proj54 _) = _
    rw [proj54_rename]
  exact (Ideal.quotEquivOfEq he).trans (RingHom.quotientKerEquivOfSurjective hs)

def cylinderQuot (S : Ideal Poly4) :
    Polynomial (Geo4 ⧸ ground S) ≃+* (GeoJets5 ⧸ geo (S.map Polynomial.C)) :=
  (ground S).polynomialQuotientEquivQuotientPolynomial.trans
    (Ideal.quotientEquiv _ _ (pack GeoField).toRingEquiv (ground_pack S).symm)

lemma cylinder_bound {S : Ideal Poly4} (h : DimLE4 S 2) :
    Bound (S.map Polynomial.C) 3 := by
  unfold Bound DimLE
  rw [← ringKrullDim_eq_of_ringEquiv (R := Polynomial (Geo4 ⧸ ground S)) (cylinderQuot S),Polynomial.ringKrullDim_of_isNoetherianRing,
    ← ringKrullDim_eq_of_ringEquiv (baseQuot S)]
  exact (add_le_add_left (show ringKrullDim (GeoJets5 ⧸ ext5 S) ≤ ((2 : ℕ∞) : WithBot ℕ∞)
    from h) 1).trans_eq (by norm_num)

lemma cylinder_prime {S : Ideal Poly4} (h : S.IsPrime) :
    (S.map Polynomial.C).IsPrime := by
  have := Ideal.isDomain_map_C_quotient h
  exact (Ideal.Quotient.isDomain_iff_prime _).mp this


end
end Koala7044.Five
