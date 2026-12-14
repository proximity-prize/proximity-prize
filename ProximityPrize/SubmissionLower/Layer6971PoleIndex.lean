import ProximityPrize.SubmissionLower.Fast050

set_option Elab.async false
namespace Koala6971.PoleIndex
open K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open scoped Polynomial Pointwise
noncomputable section
set_option maxHeartbeats 2000000
private def scale {R : Type*} [CommRing R] (t : R) (n : ℕ) : K1_13_4_2_3_1.Jets R →+* K1_13_4_2_3_1.Jets R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.C (t ^ (n - i.val)) * MvPolynomial.X i)
private theorem scale_coeff {R : Type*} [CommRing R] (t : R) (n : ℕ) (G : K1_13_4_2_3_1.Jets R)
    (e : Exp) :
    (scale t n G).coeff e = t ^ ((n - 0) * e 0 + (n - 1) * e 1 + (n - 2) * e 2) * G.coeff e := by
  classical
  let k (d : Exp) := (n - 0) * d 0 + (n - 1) * d 1 + (n - 2) * d 2
  change (scale t n G).coeff e = t ^ k e * G.coeff e
  induction G using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ, mul_add]
  | monomial d r =>
      have hmono : (∏ i : Fin 3, MvPolynomial.X i ^ d i) = (MvPolynomial.monomial d 1 : K1_13_4_2_3_1.Jets R) := by
        rw [← Finsupp.prod_fintype d _ (by simp)]
        exact (MvPolynomial.monic_monomial_eq d).symm
      rw [scale, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype d _ (by simp)]
      simp_rw [mul_pow, ← map_pow, ← pow_mul]
      rw [Finset.prod_mul_distrib, hmono, ← map_prod, Finset.prod_pow_eq_pow_sum,
        Fin.sum_univ_three, ← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul]
      simp only [MvPolynomial.coeff_monomial]
      split
      · rename_i hd
        subst d
        simp [k, mul_comm]
      · simp
private theorem scale_canonical {R : Type*} [CommRing R] (t : R) (G : K1_13_4_2_3_1.Jets R) :
    scale t 2 (canonical t G) = canonical 1 (scale t 3 G) := by
  have h : (scale t 2).comp (canonical t) = (canonical 1).comp (scale t 3) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [scale]
    · intro i
      fin_cases i <;> simp [canonicalJet, scale, pow_succ] <;> ring
  exact DFunLike.congr_fun h G
private theorem canonical_one_dvd_iff {R : Type*} [CommRing R] (r : R) (G : K1_13_4_2_3_1.Jets R) :
    MvPolynomial.C r ∣ canonical 1 G ↔ MvPolynomial.C r ∣ G := by
  let inv : K1_13_4_2_3_1.Jets R →+* K1_13_4_2_3_1.Jets R := MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.X 0,
      MvPolynomial.X 2 - MvPolynomial.X 1 + MvPolynomial.X 0]
  have hi : inv.comp (canonical 1) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [inv]
    · intro i
      fin_cases i <;> simp [canonicalJet, inv]
  constructor
  · intro h
    have hh := map_dvd inv h
    have hleft : inv (canonical 1 G) = G := DFunLike.congr_fun hi G
    have hC : inv (MvPolynomial.C r) = MvPolynomial.C r := MvPolynomial.eval₂Hom_C _ _ _
    rwa [hleft, hC] at hh
  · intro h
    simpa only [canonical_C] using map_dvd (canonical (1 : R)) h

/-- A homogeneous input needs only the raw low coefficients at each actual
exponent and those transformed high coefficients below the required order. -/
theorem weighted_probes {R : Type*} [CommRing R] (q T : ℕ) (G : Jets (Polynomial R))
    (hg : ∀ e ∈ G.support, grade e = q)
    (hp : ∀ e i, i < max (weight e) (T-q) → probe q e i G = 0) :
    MvPolynomial.C ((Polynomial.X : Polynomial R)^T) ∣ canonical Polynomial.X G := by
  let A := canonical (Polynomial.X : Polynomial R) G
  have hA : ∀ e ∈ A.support, grade e = q := by
    intro e he
    obtain ⟨d,hd,hgd,_⟩ := canonical_support _ _ he
    exact hgd.trans (hg d hd)
  let Low := ∀ e i, i < weight e → (G.coeff e).coeff i = 0
  have scale_low (n m : ℕ) (P : K1_13_4_2_3_1.Jets (Polynomial R)) (hP : ∀ e ∈ P.support, grade e = q) (hn : 2 ≤ n) :
      MvPolynomial.C ((Polynomial.X : (Polynomial R)) ^ (n * q + m)) ∣ scale Polynomial.X n P ↔
        ∀ e i, i < m + weight e → (P.coeff e).coeff i = 0 := by
    simp only [MvPolynomial.C_dvd_iff_dvd_coeff, Polynomial.X_pow_dvd_iff, scale_coeff,
      Polynomial.coeff_X_pow_mul']
    have hshift (e : Exp) (he : e ∈ P.support) :
        (n - 0) * e 0 + (n - 1) * e 1 + (n - 2) * e 2 + weight e = n * q := by
      rw [← hP e he]
      simp only [grade, weight, Nat.sub_zero]
      have h₁ : n - 1 + 1 = n := by omega
      have h₂ : n - 2 + 2 = n := by omega
      have hm₁ := congrArg (fun x => x * e 1) h₁
      have hm₂ := congrArg (fun x => x * e 2) h₂
      simp only [Nat.add_mul, Nat.one_mul] at hm₁ hm₂
      simp only [Nat.mul_add]
      omega
    constructor
    · intro h e i hi
      by_cases he : e ∈ P.support
      · let s := (n - 0) * e 0 + (n - 1) * e 1 + (n - 2) * e 2
        have hs : s + weight e = n * q := hshift e he
        have hz := h e (s + i) (by omega)
        change (if s ≤ s + i then (P.coeff e).coeff (s + i - s) else 0) = 0 at hz
        simpa only [ite_eq_left (by omega : s ≤ s + i), show s + i - s = i by omega] using hz
      · simp [MvPolynomial.notMem_support_iff.mp he]
    · intro h e i hi
      by_cases he : e ∈ P.support
      · split
        · exact h e _ (by have := hshift e he; omega)
        · rfl
      · simp [MvPolynomial.notMem_support_iff.mp he]
  have hl : (∀ e i, i < q + weight e → (A.coeff e).coeff i = 0) ↔ Low := by
    have hs : MvPolynomial.C ((Polynomial.X : (Polynomial R)) ^ (3 * q + 0)) ∣ scale Polynomial.X 3 G
        ↔ Low := by
      simpa [Low] using scale_low 3 0 G hg (by decide)
    rw [← scale_low 2 q A hA (by decide), ← hs]
    rw [show 2 * q + q = 3 * q + 0 by omega]
    change MvPolynomial.C ((Polynomial.X : (Polynomial R)) ^ (3 * q + 0)) ∣
      scale Polynomial.X 2 (canonical Polynomial.X G) ↔ _
    rw [scale_canonical, canonical_one_dvd_iff]

  have hlow : Low := by
    intro e i hi
    simpa only [probe,ite_eq_left hi] using hp e i (hi.trans_le (le_max_left _ _))
  rw [MvPolynomial.C_dvd_iff_dvd_coeff]
  simp only [Polynomial.X_pow_dvd_iff]
  intro e i hi
  change (A.coeff e).coeff i = 0
  by_cases hw : i < q + weight e
  · exact hl.mpr hlow e i hw
  · have hj : weight e ≤ i-q := by omega
    have heq : q+(i-q) = i := by omega
    have h := hp e (i-q) (lt_of_lt_of_le (by omega : i-q < T-q) (le_max_right _ _))
    simpa only [probe,ite_eq_right (not_lt.mpr hj),heq,A] using h
end
end Koala6971.PoleIndex
#print axioms Koala6971.PoleIndex.weighted_probes
