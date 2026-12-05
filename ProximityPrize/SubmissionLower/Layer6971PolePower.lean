import ProximityPrize.SubmissionLower.Fast050

set_option Elab.async false

namespace Koala6971.PolePower
noncomputable section
open K1_13_4_2_3 (canonical)
open K1_13_4_2_3_1 (grade weight Jets Exp probe grade_probe_iff canonical_C)
open scoped BigOperators
set_option maxHeartbeats 2000000

def gradeLength (B J u q : ℕ) := B + J - min u (B-q)

/-- For the bank restricted to multiples of X^u, each homogeneous jet grade
admits fewer scalar tests.  The high grades keep their min(B-q,u) reduction. -/
theorem bank_divides {R : Type*} [CommRing R] (B J u : ℕ) (hu : u ≤ B+J)
    (G : Fin (B+1) → Jets (Polynomial R))
    (hg : ∀ q e, e ∈ (G q).support → grade e = q.val ∧ weight e ≤ J)
    (htests : ∀ q e i, i < gradeLength B J u q.val - q.val →
      probe q.val e i (G q) = 0) :
    (MvPolynomial.C ((Polynomial.X : Polynomial R) ^ (B+J)) : Jets (Polynomial R)) ∣
    canonical Polynomial.X
      (MvPolynomial.C ((Polynomial.X : Polynomial R)^u) * ∑ q, G q) := by
  let x : Polynomial R := Polynomial.X
  let C : Polynomial R →+* Jets (Polynomial R) := MvPolynomial.C
  have each (q : Fin (B+1)) :
      C (x^(B+J-u)) ∣ canonical x (G q) := by
    have hq := q.isLt
    have lowering : min u (B-q.val) ≤ B-q.val := min_le_right _ _
    have small : min u (B-q.val) ≤ u := min_le_left _ _
    have hs : ∀ e ∈ (G q).support, grade e = q.val ∧
        q.val + weight e ≤ gradeLength B J u q.val := by
      intro e he
      obtain ⟨gr,wt⟩ := hg q e he
      exact ⟨gr, by unfold gradeLength; omega⟩
    have hG := (grade_probe_iff q.val (gradeLength B J u q.val) (G q) hs
      (by unfold gradeLength; omega)).2 (htests q)
    exact (map_dvd C (pow_dvd_pow x
      (show B+J-u ≤ gradeLength B J u q.val by unfold gradeLength; omega))).trans hG
  have hsum : C (x^(B+J-u)) ∣ ∑ q, canonical x (G q) :=
    Finset.dvd_sum (fun q _ => each q)
  have heq : C (x^(B+J)) = C (x^u)*C (x^(B+J-u)) := by
    rw [← map_mul, ← pow_add, show u+(B+J-u)=B+J by omega]
  change C (x^(B+J)) ∣ canonical x (C (x^u) * ∑ q, G q)
  rw [map_mul, map_sum, show canonical x (C (x^u)) = C (x^u) from canonical_C _ _, heq]
  exact mul_dvd_mul_left _ hsum

end
end Koala6971.PolePower
#print axioms Koala6971.PolePower.bank_divides
