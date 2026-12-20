import ProximityPrize.SubmissionLower.StaticSurface7000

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

/-- An extra coordinate records the third derivative. -/
abbrev G : Poly4 := MvPolynomial.X 3
abbrev S (R : Poly4) := sepH 2 R
abbrev B (R : Poly4) := B1H 2 R
def rel (R : Poly4) := S R * G - B R

def drift (f : Poly4) := D2 f + G * sepH 2 f
def W (R f : Poly4) :=
  S R * drift f + (drift (B R) - G * drift (S R)) * MvPolynomial.pderiv 3 f

/-- After j differentiations the denominator for the lifted numerator is S ^ j. -/
def raised (R : Poly4) : ℕ → Poly4
  | 0 => G
  | j + 1 => W R (raised R j) -
    MvPolynomial.C (j : BaseField) * drift (S R) * raised R j

lemma W_add (R f g : Poly4) : W R (f + g) = W R f + W R g := by
  unfold W drift
  rw [D2_add, sepH_add, map_add]
  ring

lemma W_mul (R f g : Poly4) : W R (f * g) = f * W R g + g * W R f := by
  unfold W drift
  rw [D2_mul, sepH_mul, Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

lemma W_zero (R : Poly4) : W R 0 = 0 := by
  simpa using (W_add R 0 0).symm

lemma W_sub (R f g : Poly4) : W R (f-g) = W R f - W R g := by
  rw [eq_sub_iff_add_eq, ← W_add, sub_add_cancel]

lemma W_pow (R f : Poly4) (j : ℕ) :
    W R (f^(j+1)) = MvPolynomial.C ((j+1 : ℕ):BaseField) * f^j * W R f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ f (j+1), W_mul, ih, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

lemma pd3_zero {f : Poly4} (hf : IsZFree f) : MvPolynomial.pderiv 3 f = 0 := by
  apply pderiv_eq_zero_of_degreeOf_eq_zero
  rw [degreeOf_eq_sup]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun i hi => (hf i hi).le)

lemma W_free (R : Poly4) {f : Poly4} (hf : IsZFree f) :
    W R f = S R * drift f := by
  rw [W, pd3_zero hf, mul_zero, add_zero]

lemma W_old (R : Poly4) {f : Poly4} (hf : IsZFree f) :
    W R f = flowH 2 R f + rel R * sepH 2 f := by
  rw [W_free R hf]
  simp only [drift, flowH, Dh, show (2:ℕ) ≠ 1 by decide, ↓reduceIte, rel, S, B]
  ring

lemma W_G (R : Poly4) : W R G = drift (B R) - G * drift (S R) := by
  have h : drift G = 0 := by
    simp [drift, D2, G, sepH, pderivX_X]
  rw [W, h, mul_zero, zero_add]
  simp [G]

lemma W_rel {R : Poly4} (hR : IsZFree R) : W R (rel R) = 0 := by
  have hS : IsZFree (S R) := isZFree_sepH 2 hR
  have hB : IsZFree (B R) := by
    unfold B B1H
    exact isZFree_neg (isZFree_Dh 2 hR)
  rw [rel, W_sub, W_mul, W_G, W_free R hS, W_free R hB]
  ring

lemma W_preserve {R f : Poly4} (hR : IsZFree R) (h : rel R ∣ f) :
    rel R ∣ W R f := by
  obtain ⟨q,rfl⟩ := h
  rw [W_mul, W_rel hR, mul_zero, add_zero]
  exact dvd_mul_right _ _

lemma lift_eq {R : Poly4} (hR : IsZFree R) (j : ℕ) :
    rel R ∣ numH 2 R (j+1) - S R^(j+1) * raised R j := by
  induction j with
  | zero =>
      rw [raised, pow_one]
      change rel R ∣ B R - S R * G
      exact ⟨-1, by unfold rel; ring⟩
  | succ j ih =>
    let I := Ideal.span ({rel R} : Set Poly4)
    let π := Ideal.Quotient.mk I
    have he : ∀ f g : Poly4, π f = π g ↔ rel R ∣ f-g := by
      intro f g
      exact (Ideal.Quotient.eq (I := I)).trans Ideal.mem_span_singleton
    have er : π (rel R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hflow : ∀ f : Poly4, IsZFree f → π (flowH 2 R f) = π (W R f) := by
      intro f hf
      rw [W_old R hf, map_add, map_mul, er, zero_mul, add_zero]
    have hnum := (he _ _).mpr ih
    have hw := W_preserve hR ih
    rw [W_sub] at hw
    have hw' := (he _ _).mpr hw
    have hs : IsZFree (S R) := isZFree_sepH 2 hR
    rw [W_mul, W_pow, W_free R hs] at hw'
    refine (he _ _).mp ?_
    change π (numH 2 R (j+2)) = π (S R^(j+1+1) * raised R (j+1))
    rw [numH, raised]
    simp only [map_mul, map_sub]
    rw [hflow _ (isZFree_numH 2 hR (j+1)), hflow _ hs, W_free R hs, hw', hnum]
    have hm : 2*(j+1)-1 = (j+1)+j := by omega
    rw [hm]
    simp only [map_add, map_mul, map_sub, map_pow, Nat.cast_add, Nat.cast_one, map_one, pow_succ, S]
    ring

lemma lift_mod {R : Poly4} (hR : IsZFree R) {C : Ideal Poly4} (hc : rel R ∈ C)
    (j : ℕ) : numH 2 R (j+1) - S R^(j+1)*raised R j ∈ C :=
  Ideal.mem_of_dvd C (lift_eq hR j) hc

lemma W_base {R : Poly4} (hR : IsZFree R) : W R R = S R * rel R := by
  rw [W_old R hR, flowH_self, zero_add, mul_comm]

lemma W_raised (R : Poly4) (j : ℕ) :
    W R (raised R j) = raised R (j+1) + MvPolynomial.C (j:BaseField) * drift (S R) * raised R j := by
  rw [raised, sub_add_cancel]

end
end Koala7044.Graph
