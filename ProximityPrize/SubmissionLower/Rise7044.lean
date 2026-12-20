import ProximityPrize.SubmissionLower.Spin7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators
noncomputable section

variable {R : Poly4}

lemma unit_index {n : ℕ} (h : 1 ≤ n) (h' : n < p7000) : IsUnit (↑n : Poly4) := by
  have ht := Koala7000.StaticDiff.natCast_ne_zero_baseField h h'
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr ht).map (MvPolynomial.C : BaseField →+* Poly4)

lemma active_seed (hR : Irreducible R) (h0 : 1 ≤ R.degreeOf 0) (h1 : R.degreeOf 0 < p7000) :
    ¬R ∣ pderiv 0 R := by
  have he : (reflectSeed R).degreeOf 3 = R.degreeOf 0 := by
    change (box (reflectSeed R)).a = (box R).b
    rw [box_reflect];rfl
  have hn := prime_not_dvd_hasse (reflect_irr hR) (by rw [he];exact h0) (by rw [he];exact h1)
  intro hd
  apply hn
  have he' : pderiv 3 (reflectSeed R) = hasseZ4 1 (reflectSeed R) := by
    ext m
    rw [coeff_pderiv,coeff_hasseZ4,Nat.choose_one_right]
    simp [mul_comm]
  rw [← he']
  have h := map_dvd (rename (R:=BaseField) swapSeed) hd
  change rename swapSeed R ∣ pderiv (swapSeed 0) (rename swapSeed R)
  rw [pderiv_rename swapSeed.injective]
  exact h

lemma climb {P : Poly4} {j : ℕ} (hR : Irreducible R)
    (hn : ¬R ∣ pderiv 0 R) (hj : j+1 < p7000)
    (h : R^(j+1) ∣ P) (h' : R^(j+1) ∣ pderiv 0 P) : R^(j+2) ∣ P := by
  obtain ⟨Q,rfl⟩ := h
  rw [pderiv_mul,pderiv_pow,Nat.add_sub_cancel] at h'
  have h1 := (dvd_add_left (dvd_mul_right _ (pderiv 0 Q))).mp h'
  have h2 : R^j*R ∣ R^j*((↑(j+1 : ℕ) : Poly4)*pderiv 0 R*Q) := by
    rw [← pow_succ]
    convert h1 using 1
    ring
  have h3 := (mul_dvd_mul_iff_left (pow_ne_zero j hR.ne_zero)).mp h2
  have h4 : R ∣ Q := (hR.prime.dvd_or_dvd h3).resolve_left (fun hh => by
    have hz := (hR.prime.dvd_or_dvd hh).resolve_right hn
    exact hR.not_isUnit (isUnit_of_dvd_unit hz (unit_index (by omega) hj)))
  rw [pow_succ _ (j+1)]
  exact mul_dvd_mul_left _ h4

theorem accumulate_seed (hR : Irreducible R) (hn : ¬R ∣ pderiv 0 R)
    {m g : ℕ} (hmg : m+g < p7000) (Q : ℕ → Poly4)
    (hstep : ∀ i, pderiv 0 (Q i) = (↑(i+1 : ℕ) : Poly4)*Q (i+1))
    (hdiv : ∀ i ≤ m, R^(g+1) ∣ Q i) : R^(m+g+1) ∣ Q 0 := by
  have strong (k : ℕ) : ∀ i, k+i ≤ m → R^(k+g+1) ∣ Q i := by
    induction k with
    | zero => simpa only [Nat.zero_add] using hdiv
    | succ k ih =>
      intro i hi
      rw [show k+1+g+1=k+g+2 by omega]
      apply climb hR hn (by omega) (ih i (by omega))
      rw [hstep]
      exact dvd_mul_of_dvd_right (ih _ (by omega)) _
  exact strong m 0 (by omega)

end
end Koala7039.Projection
