import ProximityPrize.SubmissionLower.Avoid6990
import ProximityPrize.SubmissionLower.R6966ProofNativeWitnessBank
/- Scalar interval reduction. Axis sum proof adapted from PacketS2 of
   gunjoh001 8991a39f (Apache-2.0). -/
namespace Research6966.ScalarAxis6990
open K1_14 (Equation Jet)
open PadeNativeQuotient (axis)
open KoalaRect (axisDegree)
set_option maxHeartbeats 2000000
theorem seedDegree_le_sum_axisDegree (f : Equation) :
    K1_14_4.seedDegree f ≤ KoalaRect.axisDegree f 0 + KoalaRect.axisDegree f 1 := by
  rw [K1_14_4.seedDegree_le_iff]
  intro i
  apply Finset.sup_le
  intro d hd
  change d.sum (fun _ k => k) ≤ _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have h0 : d 0 ≤ (f.coeff i).degreeOf 0 := (MvPolynomial.degreeOf_le_iff.mp le_rfl) d hd
  have h1 : d 1 ≤ (f.coeff i).degreeOf 1 := (MvPolynomial.degreeOf_le_iff.mp le_rfl) d hd
  have ha0 : (f.coeff i).degreeOf 0 ≤ KoalaRect.axisDegree f 0 :=
    (KoalaRect.axisDegree_le_iff f 0 _).mp le_rfl i
  have ha1 : (f.coeff i).degreeOf 1 ≤ KoalaRect.axisDegree f 1 :=
    (KoalaRect.axisDegree_le_iff f 1 _).mp le_rfl i
  omega

def Valid (P : Jet) (H : Equation) (d e x q : ℕ) : Prop :=
  ∀ z : Fin 2, d ≤ axis P z → e ≤ axis P (1-z) →
    q * axisDegree H z ≤ x + 900 * axis P z

def Cover (P : Jet) (H : Equation) (l u start v : ℕ) : Prop :=
  ∀ i, start ≤ i → i ≤ u → ∃ d e x q, Valid P H d e x q ∧
    d ≤ i ∧ e ≤ l-i ∧ x+900*i < q*(v+1)

theorem axis_cap {P : Jet} {H : Equation} {l u start v : ℕ}
    (lower : l ≤ K1_14_2_2_2_1.seedDegree P)
    (cert : Cover P H l u start v) (z : Fin 2)
    (lo : start ≤ axis P z) (hi : axis P z ≤ u) :
    axisDegree H z ≤ v := by
  have sum : l ≤ axis P z + axis P (1-z) := by
    have h := lower.trans (Gate6990.seedDegree_le_axis_sum P)
    fin_cases z
    · exact h
    · exact h.trans_eq (Nat.add_comm _ _)
  obtain ⟨d,e,x,q,h,hd,he,fee⟩ := cert _ lo hi
  have lt := (h z hd (he.trans (by omega))).trans_lt fee
  by_contra! big
  exact (not_le_of_gt lt) (Nat.mul_le_mul_left q big)

theorem surface_cap {P : Jet} {H : Equation} {l u A B : ℕ}
    (lower : l ≤ K1_14_2_2_2_1.seedDegree P) (upper : ∀ z, axis P z ≤ u)
    (wide : Cover P H l u 0 A) (thin : Cover P H l u ((l+1)/2) B) :
    K1_14_4.seedDegree H ≤ A+B := by
  have sum := lower.trans (Gate6990.seedDegree_le_axis_sum P)
  apply (seedDegree_le_sum_axisDegree H).trans
  by_cases t : (l+1)/2 ≤ axis P 1
  · exact Nat.add_le_add (axis_cap lower wide 0 (Nat.zero_le _) (upper 0))
      (axis_cap lower thin 1 t (upper 1))
  rw [Nat.add_comm A B]
  exact Nat.add_le_add (axis_cap lower thin 0 (by omega) (upper 0))
    (axis_cap lower wide 1 (Nat.zero_le _) (upper 1))

theorem fifth {P : Jet} {H J : Equation}
    (grade : 64 ≤ H.natDegree + J.natDegree) (off : J.natDegree ≤ 3)
    (cut : ∀ z, 66 ≤ axis P z → 125 * H.natDegree ≤ 4010+4*900) :
    ∀ z, axis P z ≤ 65 := by
  intro z
  by_contra! big
  have := cut z big
  omega
#print axioms surface_cap
end Research6966.ScalarAxis6990
