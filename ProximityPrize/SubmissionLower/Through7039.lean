import ProximityPrize.SubmissionLower.Tangent7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 440000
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


variable {p R : Poly4} {d a u D t w A n B : ℕ}

/-- Assemble the projection of a polynomial given by its coefficients in the second seed. -/
def bundle (p : Poly4) (u B : ℕ) (Q : ℕ → Poly4) :=
  assemble B (fun i => rename turn (clearE p u (Q i)))

def obstruction (p : Poly4) (u : ℕ) :=
  rename turn (leadE p ^ u * clearE p 1 (pderiv 3 p))

lemma WidePole.obstruction_free (h : WidePole p d a) (ha : 1 ≤ p.degreeOf 3)
    (hab : p.degreeOf 3 < p7000) (hb : 1 ≤ R.degreeOf 3) :
    ¬R ∣ obstruction p u := by
  have hnp : ¬p ∣ pderiv 3 p := by
    have he : pderiv 3 p = hasseZ4 1 p := by
      simpa only [hasseZ4_zero,Nat.zero_add,Nat.cast_one,one_mul] using zstep 0 p
    rw [he]; exact prime_not_dvd_hasse h.irr ha hab
  have hn := h.clear_ne ((z_drop p 2).trans h.deg.le) hnp
  have hL : leadE p ≠ 0 := fun h0 => h.free (by rw [h0];exact dvd_zero _)
  have hz := mul_ne_zero (pow_ne_zero u hL) hn
  have hv : obstruction p u ≠ 0 := fun h0 =>
    hz (rename_injective _ turn.injective (h0.trans (map_zero _).symm))
  have hflat := e_mul (e_pow (show (leadE p).degreeOf 2 ≤ 0 from e_clean _) u)
    (h.clear_flat (pderiv 3 p) 1)
  intro hd
  apply (Nat.not_lt_of_le ((degree_le_div _ hv hd).trans ?_)) hb
  unfold obstruction
  change (rename turn _).degreeOf (turn 2) ≤ 0
  rw [degreeOf_rename_of_injective turn.injective]
  exact hflat

lemma WidePole.through (h : WidePole p d a) {Q G : ℕ → Poly4}
    (hq : ∀ i, (Q i).degreeOf 2 ≤ u) (hg : ∀ i, (G i).degreeOf 2 ≤ u)
    (he : ∀ i, (pderiv 2 (Q i)).degreeOf 2 ≤ u)
    (hnext : ∀ i, pderiv 3 (Q i) = (↑n : Poly4) * G i) :
    obstruction p u * bundle p u B (fun j => pderiv 2 (Q j)) =
      rename turn (leadE p ^ 2) *
      (rename turn (pderiv 3 (leadE p ^ u)) * bundle p u B Q +
        rename turn (leadE p ^ u) * ((↑n : Poly4) * bundle p u B G) -
        rename turn (leadE p ^ u) * pderiv 0 (bundle p u B Q)) := by
  unfold bundle assemble obstruction
  simp only [map_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : pderiv 0 ((MvPolynomial.X 3 : Poly4)^i) = 0 := by
    rw [pderiv_pow,pderiv_X_of_ne (by decide : (3:Fin 4) ≠ 0),mul_zero]
  have hi := congrArg (rename turn) (h.tangent_identity (hq i) (hg i) (he i) (hnext i))
  simp only [map_sub,map_mul,map_add,map_natCast] at hi
  rw [map_mul,pderiv_mul,h0,show (0:Fin 4) = turn 3 from rfl,pderiv_rename turn.injective]
  linear_combination ((MvPolynomial.X 3 : Poly4) ^ i) * hi

lemma deriv_dvd {s : ℕ} {Q : Poly4} (hR : R^(s+1) ∣ Q) :
    R^s ∣ pderiv 0 Q := by
  obtain ⟨q,rfl⟩ := hR
  rw [pderiv_mul,pderiv_pow,Nat.add_sub_cancel]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ s)) _)

theorem WidePole.lower (h : WidePole p d a) (ha : 1 ≤ p.degreeOf 3) (hab : p.degreeOf 3 < p7000)
    (hR : Irreducible R) (hb : 1 ≤ R.degreeOf 3) {s : ℕ} {Q G : ℕ → Poly4}
    (hq : ∀ i, (Q i).degreeOf 2 ≤ u) (hg : ∀ i, (G i).degreeOf 2 ≤ u)
    (he : ∀ i, (pderiv 2 (Q i)).degreeOf 2 ≤ u)
    (hnext : ∀ i, pderiv 3 (Q i) = (↑n : Poly4) * G i)
    (h1 : R^(s+1) ∣ bundle p u B Q) (h2 : R^(s+1) ∣ bundle p u B G) :
    R^s ∣ bundle p u B (fun j => pderiv 2 (Q j)) := by
  refine hR.prime.pow_dvd_of_dvd_mul_left s (h.obstruction_free (u:=u) ha hab hb) ?_
  rw [h.through (B:=B) hq hg he hnext]
  have hle := pow_dvd_pow R (Nat.le_succ s)
  refine dvd_mul_of_dvd_right (dvd_sub (dvd_add ?_ ?_) ?_) _
  · exact dvd_mul_of_dvd_right (hle.trans h1) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hle.trans h2) _) _
  · exact dvd_mul_of_dvd_right (deriv_dvd h1) _


end
end Koala7039.Projection
