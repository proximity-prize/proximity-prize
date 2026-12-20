import ProximityPrize.SubmissionLower.GraphField7044
import ProximityPrize.SubmissionLower.WeightedBezout7024

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Graph

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (OfDim sectionIdeal)
open K1_13_6_2_4_1 (positiveDiagonal positiveDiagonal_apply)
open Low48BentCycle (diagonalExponents mixedDegree)
open Koala6971.Order2 (Source2 hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7000.Bezout3Cap (toGeo5 ext5 ext5_colon ext5_sup_span LengthAt4 DimLE4 OfDim4
  dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7000.StaticDiff
open Koala7000.StaticSurface
open scoped Polynomial BigOperators Pointwise

noncomputable section

open Koala7014.CascadePair (minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)

def lower : Poly4 →ₐ[BaseField] Poly4 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]

lemma lower_G : lower G = 0 := by simp [lower,G]

lemma free_X {i : Fin 4} (h : i ≠ 3) :
    IsZFree (MvPolynomial.X i) := by
  intro m hm
  rw [MvPolynomial.support_X,Finset.mem_singleton] at hm
  subst m
  exact Finsupp.single_eq_of_ne (Ne.symm h)

lemma lower_fixed {f : Poly4} (hf : IsZFree f) : lower f = f := by
  conv_rhs => rw [← f.support_sum_monomial_coeff]
  conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm3 : m 3 = 0 := hf m hm
  rw [lower, MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_four, hm3, pow_zero, mul_one]
  simp

lemma forget_G (f : Poly4) : IsZFree (lower f) ∧ G ∣ f - lower f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [lower_fixed (isZFree_C c), sub_self]
    exact ⟨isZFree_C c,dvd_zero _⟩
  | add a b ha hb =>
    rw [map_add, add_sub_add_comm]
    exact ⟨isZFree_add ha.1 hb.1, dvd_add ha.2 hb.2⟩
  | mul_X q i hq =>
    rw [map_mul]
    by_cases hi : i = 3
    · subst i
      rw [show lower (MvPolynomial.X 3) = 0 from lower_G, mul_zero, sub_zero]
      exact ⟨fun m hm => by simp at hm,dvd_mul_left _ _⟩
    · rw [lower_fixed (free_X hi), ← sub_mul]
      exact ⟨isZFree_mul hq.1 (free_X hi),dvd_mul_of_dvd_left hq.2 _⟩

lemma zpart {R f : Poly4} (hR : IsZFree R) (hf : IsZFree f) :
    f ∈ staticSurfaceIdeal R ↔ R ∣ f := by
  rw [staticSurfaceIdeal,Ideal.mem_span_pair]
  constructor
  · rintro ⟨a,b,he⟩
    have h := congrArg lower he
    rw [map_add,map_mul,map_mul,lower_fixed hf,lower_fixed hR,
      show lower (MvPolynomial.X 3) = 0 from lower_G,mul_zero,add_zero] at h
    exact ⟨lower a, by rw [mul_comm]; exact h.symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,0,by ring⟩

abbrev entry (R : Poly4) := Ideal.span ({R,rel R} : Set Poly4)
def active (R : Poly4) := satBy (entry R) (S R)

lemma contains_R (R : Poly4) : R ∈ entry R := Ideal.subset_span (Set.mem_insert _ _)
lemma contains_rel (R : Poly4) : rel R ∈ entry R :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
lemma inside (R : Poly4) : entry R ≤ active R := le_satBy _ _

lemma proper_rel {R : Poly4} (hR : IsZFree R) (hs : S R ∉ staticSurfaceIdeal R) :
    ¬ R ∣ rel R := by
  rintro ⟨q,hq⟩
  have h := congrArg (MvPolynomial.pderiv 3) hq
  have hb : IsZFree (B R) := isZFree_numH 2 hR 1
  rw [rel,map_sub,Derivation.leibniz, Derivation.leibniz,
      pd3_zero hR,pd3_zero hb,pd3_zero (isZFree_sepH 2 hR)] at h
  simp only [G,MvPolynomial.pderiv_X_self,smul_eq_mul,mul_one,mul_zero,add_zero,sub_zero] at h
  exact hs ((zpart hR (isZFree_sepH 2 hR)).mpr ⟨_, h⟩)

lemma clear_G {R : Poly4} (hR : IsZFree R) (f : Poly4) :
    ∃ (d : ℕ) (q : Poly4), IsZFree q ∧ rel R ∣ S R^d * f - q := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0,_,isZFree_C c,by simp⟩
  | add f g hf hg =>
    obtain ⟨i,a,ha,hf⟩ := hf
    obtain ⟨j,b,hb,hg⟩ := hg
    have hs := isZFree_sepH 2 hR
    refine ⟨i+j, S R^j*a + S R^i*b, isZFree_add
      (isZFree_mul (isZFree_pow hs _) ha) (isZFree_mul (isZFree_pow hs _) hb),?_⟩
    convert dvd_add (dvd_mul_of_dvd_right hf (S R^j)) (dvd_mul_of_dvd_right hg (S R^i)) using 1
    rw [pow_add]; ring
  | mul_X f i hf =>
    obtain ⟨d,q,hq,hf⟩ := hf
    by_cases hi : i = 3
    · subst i
      have hb : IsZFree (B R) := isZFree_numH 2 hR 1
      refine ⟨d+1,q*B R,isZFree_mul hq hb,?_⟩
      convert dvd_add (dvd_mul_of_dvd_right hf (S R * G)) (dvd_mul_left (rel R) q) using 1
      rw [pow_succ]; unfold rel G; ring
    · refine ⟨d,_,isZFree_mul hq (free_X hi),?_⟩
      rw [← mul_assoc,← sub_mul]
      exact dvd_mul_of_dvd_left hf _

end
end Koala7044.Graph
