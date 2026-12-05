import ProximityPrize.SubmissionLower.Fast050

set_option Elab.async false
namespace Koala6971.PoleLayer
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

private theorem scaled_div {R : Type*} [CommRing R] (n q K : ℕ)
    (P : Jets (Polynomial R)) (hg : ∀ e ∈ P.support, grade e = q) (hn : 2 ≤ n) :
    MvPolynomial.C ((Polynomial.X : Polynomial R)^K) ∣ scale Polynomial.X n P ↔
      ∀ e i, i < K+weight e-n*q → (P.coeff e).coeff i = 0 := by
  simp only [MvPolynomial.C_dvd_iff_dvd_coeff, Polynomial.X_pow_dvd_iff, scale_coeff,
    Polynomial.coeff_X_pow_mul']
  have hshift (e : Exp) (he : e ∈ P.support) :
      (n - 0) * e 0 + (n - 1) * e 1 + (n - 2) * e 2 + weight e = n * q := by
    rw [← hg e he]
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

/-- Separate input and output coefficients at a weighted-degree cut. -/
theorem split_at {R : Type*} [CommRing R] (q T c : ℕ) (hc : c ≤ q) (G : Jets (Polynomial R))
    (hg : ∀ e ∈ G.support, grade e = q)
    (raw : ∀ e i, i < weight e-c → (G.coeff e).coeff i = 0)
    (transformed : ∀ e i, q+weight e-c ≤ i → i < T →
      ((canonical Polynomial.X G).coeff e).coeff i = 0) :
    MvPolynomial.C ((Polynomial.X : Polynomial R)^T) ∣ canonical Polynomial.X G := by
  let A := canonical (Polynomial.X : Polynomial R) G
  have ha : ∀ e ∈ A.support, grade e = q := by
    intro e he
    obtain ⟨d,hd,hgd,_⟩ := canonical_support _ _ he
    exact hgd.trans (hg d hd)
  have hi := (scaled_div 3 q (3*q-c) G hg (by decide)).2 (by
    intro e i h
    exact raw e i (by omega))
  have hm := map_dvd (canonical (1 : Polynomial R)) hi
  rw [canonical_C, ← scale_canonical] at hm
  have ht := (scaled_div 2 q (3*q-c) A ha (by decide)).1 hm
  rw [MvPolynomial.C_dvd_iff_dvd_coeff]
  simp only [Polynomial.X_pow_dvd_iff]
  intro e i h
  by_cases hh : i < q+weight e-c
  · exact ht e i (by omega)
  · exact transformed e i (by omega) h

end
end Koala6971.PoleLayer
#print axioms Koala6971.PoleLayer.split_at
